"""Replay freshly generated, trusted solution exports with the shipped kernels.

This is not a sandbox for third-party Lean code or a hosted Comparator result.
"""

import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import subprocess
import time


def sha256(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def run_one(bin_dir, command, report_dir):
    exe = bin_dir / (command[0] + (".exe" if os.name == "nt" else ""))
    with (report_dir / f"{command[0]}.log").open("xb") as log:
        started = time.monotonic()
        run = subprocess.run([exe, *command[1:]], stdout=log, stderr=subprocess.STDOUT,
                             env=dict(os.environ, LEAN_ABORT_ON_PANIC="1"))
    return {"checker": command[0], "executable_sha256": sha256(exe),
            "exit_code": run.returncode, "seconds": round(time.monotonic() - started, 3)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("exports", type=Path)
    parser.add_argument("report", type=Path)
    parser.add_argument("--jobs", type=int, default=3)
    args = parser.parse_args()
    report, exports = args.report.resolve(), args.exports.resolve()
    solution = exports / "solution.ndjson"
    config = Path("comparator.json").read_bytes()
    manifest = json.loads((exports / "exports.json").read_bytes())
    spec, = (entry for entry in manifest["exports"] if entry["name"] == solution.name)
    if (hashlib.sha256(config).hexdigest() != manifest["comparator_config_sha256"]
            or solution.stat().st_size != spec["bytes"] or sha256(solution) != spec["sha256"]):
        raise ValueError("Config or proof export differs from the export manifest")
    report.mkdir(parents=True, exist_ok=False)
    prefix = subprocess.check_output(["lean", "--print-prefix"], text=True).strip()
    bin_dir = Path(prefix) / "bin"
    axiom_config = report / "nanoda.json"
    options = {
        "use_stdin": False, "export_file_path": str(solution),
        "permitted_axioms": json.loads(config)["permitted_axioms"],
        "unpermitted_axiom_hard_error": True, "num_threads": 4,
        "nat_extension": True, "string_extension": True,
    }
    with axiom_config.open("x", encoding="utf-8") as stream:
        json.dump(options, stream)
    commands = [
        ("leanchecker", "--silent", "--from-export", solution),
        ("leanchecker-paranoid", "--silent", "--from-export", solution),
        ("lean4lean", "--import", solution), ("nanoda_bin", axiom_config),
        ("con-ron", solution), ("con-leche", solution),
    ]
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        results = list(pool.map(lambda command: run_one(bin_dir, command, report), commands))
    payload = {
        "schema": "d05-local-kernel-replay-v1", "solution": spec, "results": results,
        "comparator_config_sha256": manifest["comparator_config_sha256"],
        "scope": "Independent local replay of trusted export bytes; not a sandboxed Comparator verdict.",
    }
    raw = json.dumps(payload, indent=2, sort_keys=True) + "\n"
    with (report / "replay.json").open("x", encoding="utf-8", newline="\n") as stream:
        stream.write(raw)
    print(raw, end="")
    if any(entry["exit_code"] for entry in results):
        raise SystemExit(1)


if __name__ == "__main__":
    main()
