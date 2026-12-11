"""Preserve and restore the exact Git commits from a Lake lock file."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import gzip
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import subprocess
import tarfile
import tempfile


def sha256(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def read_lock(root):
    raw = (root / "lake-manifest.json").read_bytes()
    lock = json.loads(raw)
    if lock["packagesDir"] != ".lake/packages":
        raise ValueError("Unexpected Lake packages directory")
    pins = {}
    for package in lock["packages"]:
        name, rev = package["name"], package["rev"]
        if (package["type"] != "git" or package.get("subDir") is not None
                or not re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9_-]*", name)
                or not re.fullmatch(r"[0-9a-f]{40}", rev) or name in pins):
            raise ValueError(f"Unsupported dependency entry: {name}")
        pins[name] = {"commit": rev, "upstream": package["url"]}
    return hashlib.sha256(raw).hexdigest(), pins


def git(*args):
    env = dict(os.environ, GIT_ALLOW_PROTOCOL="file", GIT_NO_LAZY_FETCH="1",
               GIT_TERMINAL_PROMPT="0", GIT_OPTIONAL_LOCKS="0", GIT_CONFIG_NOSYSTEM="1",
               GIT_CONFIG_GLOBAL=os.devnull)
    return subprocess.check_output(
        ["git", "-c", "core.autocrlf=false", "-c", "core.hooksPath=" + os.devnull,
         *map(str, args)], env=env, text=True, encoding="utf-8",
    ).strip()


def verify_checkout(repo, pin, *, fsck=False):
    got = git("-C", repo, "rev-parse", "HEAD^{commit}")
    if got != pin["commit"]:
        raise ValueError(f"{repo.name}: got {got}, expected {pin['commit']}")
    if fsck:
        git("-C", repo, "fsck", "--full", "--no-reflogs")


def snapshot(root, destination, name, pin):
    checkout = root / ".lake" / "packages" / name
    verify_checkout(checkout, pin)
    repository = destination / (name + ".git")
    git("-c", "pack.threads=2", "clone", "--quiet", "--bare", "--no-tags", "--depth=1",
        "--no-local", checkout.resolve().as_uri(), repository)
    verify_checkout(repository, pin, fsck=True)
    # A bare snapshot has no reason to retain a path to the producing machine.
    git("-C", repository, "config", "--remove-section", "remote.origin")
    accepted = {"HEAD", "config", "shallow", "objects", "refs", "packed-refs"}
    return sorted(item for item in repository.iterdir() if item.name in accepted)


def canonical_tar_entry(info):
    if not (info.isfile() or info.isdir()):
        raise ValueError(f"Non-regular archive entry: {info.name}")
    info.uid = info.gid = info.mtime = 0
    info.uname = info.gname = ""
    info.mode = 0o755 if info.isdir() else 0o644
    return info


def pack(root, output):
    lock_sha, pins = read_lock(root)
    output.mkdir(parents=True, exist_ok=False)
    archive_path = output / "dependency-git-snapshots.tar.gz"
    with tempfile.TemporaryDirectory(prefix="d05-dep-stage-", dir=output) as temp:
        stage = Path(temp)
        with ThreadPoolExecutor(max_workers=3) as pool:
            jobs = [pool.submit(snapshot, root, stage, name, pin) for name, pin in pins.items()]
            members = sorted(item for job in jobs for item in job.result())
        with archive_path.open("xb") as raw, gzip.GzipFile(
            fileobj=raw, filename="", mode="wb", mtime=0, compresslevel=6
        ) as compressed, tarfile.open(fileobj=compressed, mode="w|") as archive:
            for item in members:
                archive.add(item, arcname=item.relative_to(stage).as_posix(), filter=canonical_tar_entry)
    manifest = {
        "schema": "d05-locked-dependency-git-snapshots-v1",
        "lake_manifest_sha256": lock_sha,
        "artifact": {"name": archive_path.name, "bytes": archive_path.stat().st_size,
                     "sha256": sha256(archive_path)},
        "dependencies": pins,
    }
    with (output / "dependencies.json").open("x", encoding="utf-8", newline="\n") as stream:
        json.dump(manifest, stream, indent=2, sort_keys=True)
        stream.write("\n")
    print(f"Packed {len(pins)} exact Git snapshots: {manifest['artifact']['bytes']} bytes", flush=True)


def restore(root, directory):
    lock_sha, pins = read_lock(root)
    manifest = json.loads((directory / "dependencies.json").read_bytes())
    if (manifest["schema"] != "d05-locked-dependency-git-snapshots-v1"
            or manifest["lake_manifest_sha256"] != lock_sha or manifest["dependencies"] != pins):
        raise ValueError("Snapshot manifest is not bound to this Lake lock file")
    spec = manifest["artifact"]
    archive_path = directory / "dependency-git-snapshots.tar.gz"
    if (spec["name"] != archive_path.name or archive_path.stat().st_size != spec["bytes"]
            or sha256(archive_path) != spec["sha256"]):
        raise ValueError("Dependency snapshot archive hash or size mismatch")
    lake = root / ".lake"
    if lake.exists():
        raise FileExistsError("Restore requires a project checkout with no .lake directory")
    with tempfile.TemporaryDirectory(prefix="d05-dep-restore-", dir=root) as temp:
        stage = Path(temp)
        allowed_roots = {name + ".git" for name in pins}
        with tarfile.open(archive_path, "r:gz") as archive:
            seen = set()
            for member in archive:
                parts = PurePosixPath(member.name).parts
                key = member.name.casefold()
                if (not parts or parts[0] not in allowed_roots or ".." in parts
                        or "\\" in member.name or ":" in member.name or key in seen
                        or not (member.isfile() or member.isdir())):
                    raise ValueError(f"Unsafe or duplicate dependency archive member: {member.name}")
                seen.add(key)
                archive.extract(member, stage, filter="data")
        packages = stage / "packages"
        packages.mkdir()
        for name, pin in pins.items():
            source = stage / (name + ".git")
            verify_checkout(source, pin, fsck=True)
            target = packages / name
            git("clone", "--quiet", "--no-tags", "--depth=1", "--no-local",
                source.resolve().as_uri(), target)
            git("-C", target, "remote", "set-url", "origin", pin["upstream"])
            verify_checkout(target, pin, fsck=True)
        lake.mkdir()
        packages.rename(lake / "packages")
    print(f"Restored {len(pins)} exact commits (Git network transports disabled)", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=("pack", "restore"))
    parser.add_argument("project", type=Path)
    parser.add_argument("bundle_directory", type=Path)
    args = parser.parse_args()
    operation = pack if args.mode == "pack" else restore
    operation(args.project.resolve(), args.bundle_directory.resolve())


if __name__ == "__main__":
    main()
