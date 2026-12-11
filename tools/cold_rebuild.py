"""Rebuild D05 on Windows from pinned release assets, without a build cache."""

import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import time

from offline_dependencies import restore
from verify_assets import verify


ROOT = Path(__file__).resolve().parents[1]
LEAN_ZIP = "lean-4.36.0-windows.zip"
LEAN_DIR = "lean-4.36.0-windows"


def copy_source(project):
    # Copy only the build inputs, not .lake, .git, or this checkout's restored artifacts.
    project.mkdir()
    for name in ("lean-toolchain", "lakefile.toml", "lake-manifest.json", "D05Sturm.lean", "Challenge.lean", "Solution.lean"):
        shutil.copyfile(ROOT / name, project / name)
    shutil.copytree(ROOT / "D05Sturm", project / "D05Sturm")
    (project / "examples").mkdir()
    shutil.copyfile(ROOT / "examples" / "Consumer.lean", project / "examples" / "Consumer.lean")


def rebuild(assets, work):
    if sys.platform != "win32":
        raise ValueError("This replay expects the pinned Windows toolchain; see docs for Linux Comparator")
    if work.exists():
        raise FileExistsError("Cold rebuild requires a fresh work directory")
    verify(assets, ["dependency-git-snapshots.tar.gz", "dependencies.json", LEAN_ZIP])
    work.mkdir(parents=True, exist_ok=False)
    project = work / "project"
    toolchains = work / "toolchain"
    toolchains.mkdir()
    copy_source(project)
    restore(project, assets)
    # This archive's exact vendor digest was checked above, before extraction.
    subprocess.run(["tar.exe", "-xf", assets / LEAN_ZIP, "-C", toolchains], check=True)
    bin_dir = toolchains / LEAN_DIR / "bin"
    lake = bin_dir / "lake.exe"
    lean = bin_dir / "lean.exe"
    if not lake.is_file() or not lean.is_file():
        raise ValueError("The pinned archive did not supply the expected Windows binaries")
    env = {key: value for key, value in os.environ.items()
           if key.upper() not in {"LEAN_PATH", "LEAN_SRC_PATH", "LAKE_HOME", "LEAN_SYSROOT", "LAKE_PACKAGES_DIR",
                                   "LEAN_PATH_OVERRIDE", "HTTP_PROXY", "HTTPS_PROXY", "ALL_PROXY", "NO_PROXY"}}
    env.update(PATH=str(bin_dir) + os.pathsep + os.environ.get("PATH", ""),
               GIT_ALLOW_PROTOCOL="file", GIT_NO_LAZY_FETCH="1", GIT_TERMINAL_PROMPT="0",
               MATHLIB_NO_CACHE_ON_UPDATE="1", HTTP_PROXY="http://127.0.0.1:9",
               HTTPS_PROXY="http://127.0.0.1:9", ALL_PROXY="http://127.0.0.1:9", NO_PROXY="")
    start = time.monotonic()
    version = subprocess.check_output([lean, "--version"], env=env, cwd=project, text=True).strip()
    commands = [(lake, "--no-cache", "build", "D05Sturm", "+Challenge", "+Solution"),
                (lake, "env", lean, "-DwarningAsError=true", "examples/Consumer.lean")]
    for command in commands:
        subprocess.run(command, env=env, cwd=project, check=True)
    report = {
        "schema": "d05-windows-cold-source-replay-v1",
        "lean": version,
        "targets": ["D05Sturm", "Challenge", "Solution", "examples/Consumer.lean"],
        "build_and_example_seconds": round(time.monotonic() - start, 3),
        "work_tree_bytes_after_build": sum(p.stat().st_size for p in work.rglob("*") if p.is_file()),
        "scope": "Fresh checkout, exact dependencies, pinned toolchain and no Lake cache. Git file-only and blocked HTTP proxies, not an OS network isolation guarantee.",
    }
    with (work / "cold-source-replay.json").open("x", encoding="utf-8", newline="\n") as stream:
        json.dump(report, stream, indent=2)
        stream.write("\n")
    print(json.dumps(report, indent=2))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("asset_directory", type=Path)
    parser.add_argument("fresh_work_directory", type=Path)
    args = parser.parse_args()
    rebuild(args.asset_directory.resolve(), args.fresh_work_directory.resolve())


if __name__ == "__main__":
    main()
