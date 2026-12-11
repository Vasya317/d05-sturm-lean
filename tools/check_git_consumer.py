"""Build a separate Lake consumer at an exact public D05 Git commit."""

import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess


ROOT = Path(__file__).resolve().parents[1]
GIT_URL = "https://github.com/Vasya317/d05-sturm-lean.git"


def required_mathlib_modules(source):
    libraries = set()
    for path in (source / "D05Sturm").glob("*.lean"):
        for line in path.read_text(encoding="utf-8").splitlines():
            match = re.fullmatch(r"(?:public )?import (Mathlib\.[A-Za-z0-9_.]+)", line)
            if match:
                libraries.add(match.group(1))
    # Dependencies of the external Sturm theorem which are not directly imported by D05.
    libraries.update(("Mathlib.Algebra.Polynomial.Sturm.Sequence", "Mathlib.Algebra.Polynomial.RuleOfSigns"))
    return sorted(libraries)


def revisions(manifest):
    return {entry["name"]: entry.get("rev") for entry in json.loads(manifest.read_bytes())["packages"]}


def consumer(directory, revision, use_cache):
    if not re.fullmatch(r"[0-9a-f]{40}", revision):
        raise ValueError("An exact 40-character lower-case Git commit is required")
    directory.mkdir(parents=True, exist_ok=False)
    shutil.copyfile(ROOT / "lean-toolchain", directory / "lean-toolchain")
    shutil.copyfile(ROOT / "examples" / "Consumer.lean", directory / "Consumer.lean")
    with (directory / "lakefile.toml").open("x", encoding="utf-8", newline="\n") as stream:
        stream.write(f'''name = "d05_consumer"
defaultTargets = ["Consumer"]
[leanOptions]
warningAsError = true
[[require]]
name = "d05_sturm"
git = "{GIT_URL}"
rev = "{revision}"
[[lean_lib]]
name = "Consumer"
''')
    env = dict(os.environ, MATHLIB_NO_CACHE_ON_UPDATE="1", GIT_TERMINAL_PROMPT="0")
    subprocess.run(["lake", "--keep-toolchain", "update"], cwd=directory, env=env, check=True)
    materialized = directory / ".lake" / "packages" / "d05_sturm"
    got = subprocess.check_output(["git", "-C", materialized, "rev-parse", "HEAD"], text=True).strip()
    if got != revision:
        raise ValueError("The consumer did not materialize the requested Git commit")
    lock = revisions(directory / "lake-manifest.json")
    expected = revisions(materialized / "lake-manifest.json")
    if lock != dict(expected, d05_sturm=revision):
        raise ValueError("Consumer dependencies differ from the tagged companion lock")
    if use_cache:
        subprocess.run(["lake", "exe", "cache", "get", *required_mathlib_modules(materialized)],
                       cwd=directory, env=env, check=True)
    subprocess.run(["lake", "build", "Consumer"], cwd=directory, env=env, check=True)
    print(f"PASS: a new Lake consumer applied theorems from {revision}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path, help="New separate Lake project directory")
    parser.add_argument("--revision", required=True)
    parser.add_argument("--cache", action="store_true", help="Download Mathlib compilation cache before building")
    args = parser.parse_args()
    consumer(args.directory.resolve(), args.revision, args.cache)


if __name__ == "__main__":
    main()
