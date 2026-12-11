"""Package and verify a source-only D05 snapshot, excluding local state and caches."""

import argparse
import hashlib
import json
from pathlib import Path, PurePosixPath
import re
import stat
import subprocess
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo


ROOT = Path(__file__).resolve().parents[1]
INDEX = "SOURCE_MANIFEST.json"
SCHEMA = "d05-source-snapshot-v1"
ROOT_FILES = {".gitattributes", ".gitignore", "Challenge.lean", "D05Sturm.lean", "LICENSE",
              "README.md", "Solution.lean", "comparator.json", "lake-manifest.json",
              "lakefile.toml", "lean-toolchain"}
DIRS = {".github", "D05Sturm", "docs", "examples", "tests", "tools"}


def sha256(data):
    return hashlib.sha256(data).hexdigest()


def allowed(name):
    parts = PurePosixPath(name).parts
    return (re.fullmatch(r"[A-Za-z0-9._/-]+", name) is not None
            and name == "/".join(parts) and bool(parts)
            and not any(part in ("", ".", "..", "__pycache__") for part in parts)
            and (name in ROOT_FILES or len(parts) > 1 and parts[0] in DIRS))


def tracked_names():
    raw = subprocess.check_output(["git", "ls-files", "--cached", "-z"], cwd=ROOT)
    names = sorted(part.decode("ascii") for part in raw.split(b"\0") if part)
    if not names or len(set(names)) != len(names) or not all(allowed(name) for name in names):
        raise ValueError("Invalid, duplicate or out-of-scope tracked source path")
    return names


def source_bytes(name):
    path = ROOT / name
    if not path.is_file() or path.is_symlink() or path.resolve() != path:
        raise ValueError(f"Not a regular source file under the checkout: {name}")
    return path.read_bytes()


def add(archive, name, data):
    item = ZipInfo(name, date_time=(1980, 1, 1, 0, 0, 0))
    item.create_system = 3
    item.external_attr = (stat.S_IFREG | 0o644) << 16
    archive.writestr(item, data, compress_type=ZIP_DEFLATED, compresslevel=9)


def pack(path):
    entries = []
    names = tracked_names()
    with ZipFile(path, "x") as archive:
        for name in names:
            data = source_bytes(name)
            entries.append({"path": name, "bytes": len(data), "sha256": sha256(data)})
            add(archive, name, data)
        index = {"schema": SCHEMA, "files": entries}
        add(archive, INDEX, (json.dumps(index, indent=2, sort_keys=True) + "\n").encode("utf-8"))
    print(f"Packed {len(names)} tracked source files into {path.name}.")


def verify(path, checkout):
    with ZipFile(path) as archive:
        manifest_entry = archive.getinfo(INDEX)
        if manifest_entry.file_size > 64000:
            raise ValueError("Source manifest has unexpected size")
        manifest = json.loads(archive.read(manifest_entry))
        if manifest["schema"] != SCHEMA:
            raise ValueError("Unexpected source manifest schema")
        names = [entry["path"] for entry in manifest["files"]]
        if (len(set(names)) != len(names) or not all(allowed(name) for name in names)
                or sorted(archive.namelist()) != sorted([*names, INDEX])):
            raise ValueError("Invalid or unexpected source archive members")
        if checkout and sorted(names) != tracked_names():
            raise ValueError("Archived paths differ from the checkout")
        for entry in manifest["files"]:
            name, size = entry["path"], entry["bytes"]
            member = archive.getinfo(name)
            if member.file_size != size or stat.S_IFMT(member.external_attr >> 16) != stat.S_IFREG:
                raise ValueError(f"Source member size or type mismatch: {name}")
            data = archive.read(member)
            if entry["sha256"] != sha256(data) or checkout and data != source_bytes(name):
                raise ValueError(f"Source byte mismatch: {name}")
    print(f"PASS: {len(names)} source files; archive SHA-256 {sha256(path.read_bytes())}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=("pack", "verify"))
    parser.add_argument("bundle", type=Path)
    parser.add_argument("--against-checkout", action="store_true", help="Compare with this exact Git checkout")
    args = parser.parse_args()
    if args.mode == "pack":
        pack(args.bundle.resolve())
    else:
        verify(args.bundle.resolve(), args.against_checkout)


if __name__ == "__main__":
    main()
