"""Verify the fixed D05 export bundle and replay on a sandboxed Linux host."""

import argparse
import hashlib
import json
from pathlib import Path
import shutil
import stat
import subprocess
import sys
import tempfile
from zipfile import ZipFile


ROOT = Path(__file__).resolve().parents[1]
PIN = ROOT / "docs" / "verification" / "exports-v2.json"


def sha256(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def verify_inputs(bundle, receipt):
    if receipt["schema"] != "d05-fixed-comparator-exports-v2":
        raise ValueError("Unexpected Comparator receipt schema")
    if (ROOT / "lean-toolchain").read_text().strip() != receipt["toolchain"]:
        raise ValueError("Toolchain pin differs from the checked exports")
    for name in ("Challenge.lean", "Solution.lean", "comparator.json"):
        if sha256(ROOT / name) != receipt["inputs_sha256"][name]:
            raise ValueError(f"Comparator input changed: {name}")
    spec = receipt["bundle"]
    if bundle.stat().st_size != spec["bytes"] or sha256(bundle) != spec["sha256"]:
        raise ValueError("Pinned export bundle hash or size mismatch")


def unpack(bundle, receipt, output):
    pins = {item["name"]: item for item in receipt["exports"]}
    if set(pins) != {"challenge.ndjson", "solution.ndjson"} or len(receipt["exports"]) != 2:
        raise ValueError("Expected exactly two export pins")
    with ZipFile(bundle) as archive:
        names = archive.namelist()
        if len(names) != 3 or set(names) != {*pins, "exports.json"}:
            raise ValueError("Unexpected or duplicate export ZIP member")
        manifest_entry = archive.getinfo("exports.json")
        if manifest_entry.file_size > 8192:
            raise ValueError("Export manifest has unexpected size")
        manifest = json.loads(archive.read(manifest_entry))
        if (manifest["schema"] != "d05-lean-export-manifest-v1"
                or manifest["exports"] != receipt["exports"]
                or manifest["comparator_config_sha256"] != receipt["inputs_sha256"]["comparator.json"]):
            raise ValueError("Embedded export manifest differs from the pins")
        for name, spec in pins.items():
            item = archive.getinfo(name)
            mode = (item.external_attr >> 16) & 0xFFFF
            if item.is_dir() or stat.S_IFMT(mode) not in (0, stat.S_IFREG) or item.file_size != spec["bytes"]:
                raise ValueError(f"Unexpected export type or size: {name}")
            target = output / name
            with archive.open(item) as source, target.open("xb") as dest:
                shutil.copyfileobj(source, dest, length=1024 * 1024)
            if sha256(target) != spec["sha256"]:
                raise ValueError(f"Export digest mismatch: {name}")
            print(f"PASS: {name}, {spec['bytes']} bytes, SHA-256 {spec['sha256']}", flush=True)


def replay(bundle, verify_only):
    receipt = json.loads(PIN.read_bytes())
    verify_inputs(bundle, receipt)
    if not verify_only and (sys.platform != "linux" or not shutil.which("bwrap")):
        raise ValueError("Sandboxed Comparator requires Linux and bubblewrap. For hashes use --verify-only.")
    with tempfile.TemporaryDirectory(prefix="d05-comparator-") as temp:
        output = Path(temp)
        unpack(bundle, receipt, output)
        if verify_only:
            print("Verified export bytes only; no proof verdict was requested.")
            return
        challenge = output / "challenge.ndjson"
        solution = output / "solution.ndjson"
        subprocess.run(["lake", "comparator", "--config", "comparator.json", "--paranoid",
                        "--challenge-from-export", challenge, "--solution-from-export", solution],
                       cwd=ROOT, check=True)
        prefix = subprocess.check_output(["lean", "--print-prefix"], cwd=ROOT, text=True).strip()
        lib = Path(prefix) / "lib" / "lean" / "libLake_shared.so"
        subprocess.run(["lean", "--load-dynlib", lib, "--run", "tools/CompareProofExports.lean",
                        challenge, solution], cwd=ROOT, check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bundle", type=Path)
    parser.add_argument("--verify-only", action="store_true", help="Check the export bytes, not the proof")
    args = parser.parse_args()
    replay(args.bundle.resolve(), args.verify_only)


if __name__ == "__main__":
    main()
