"""Verify all pinned companion assets, or a named subset, without extracting them."""

import argparse
import hashlib
import json
from pathlib import Path
import re


PIN = Path(__file__).resolve().parents[1] / "docs" / "verification" / "asset-pins.json"


def load_pins():
    raw = json.loads(PIN.read_bytes())
    if raw["schema"] != "d05-lean-asset-pins-v1":
        raise ValueError("Unsupported asset manifest schema")
    result = {}
    for spec in raw["assets"]:
        name, digest = spec["name"], spec["sha256"]
        if (not re.fullmatch(r"[a-zA-Z0-9][a-zA-Z0-9_.-]*", name)
                or not re.fullmatch(r"[a-f0-9]{64}", digest)
                or name in result or type(spec["bytes"]) is not int or spec["bytes"] <= 0):
            raise ValueError(f"Invalid or duplicate asset pin: {name}")
        result[name] = spec
    return result


def verify(directory, requested):
    pins = load_pins()
    names = requested or list(pins)
    if len(set(names)) != len(names):
        raise ValueError("Duplicate requested asset")
    total = 0
    for name in names:
        spec = pins.get(name)
        if spec is None:
            raise ValueError(f"Unpinned asset: {name}")
        path = directory / name
        size = path.stat().st_size
        if not path.is_file() or size != spec["bytes"]:
            raise ValueError(f"Size or file type mismatch: {name}")
        with path.open("rb") as stream:
            digest = hashlib.file_digest(stream, "sha256").hexdigest()
        if digest != spec["sha256"]:
            raise ValueError(f"SHA-256 mismatch: {name}")
        total += size
        print(f"PASS: {name}: {size} bytes, SHA-256 {digest}", flush=True)
    print(f"Verified {len(names)} pinned files: {total} bytes. No proof was run.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("asset_directory", type=Path)
    parser.add_argument("--asset", action="append", default=[], help="Verify only this pinned file; repeatable")
    args = parser.parse_args()
    verify(args.asset_directory.resolve(), args.asset)


if __name__ == "__main__":
    main()
