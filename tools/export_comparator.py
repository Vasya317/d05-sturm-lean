"""Produce both exact Lean exports and record the bytes supplied to Comparator."""

import argparse
import hashlib
import json
from pathlib import Path
import subprocess


# Lean 4.36 Lake.Check.builtinTargets and primitiveTargets, as used for H1053.
BUILTINS = (
    "Nat.add", "Nat.sub", "Nat.mul", "Nat.pow", "Nat.gcd", "Nat.mod", "Nat.beq",
    "Nat.ble", "Nat.land", "Nat.lor", "Nat.xor", "Nat.shiftLeft", "Nat.shiftRight",
    "String.ofList", "Char.ofNat", "List", "eagerReduce", "Nat", "String",
    "String.mk", "Char", "optParam", "autoParam", "semiOutParam", "outParam",
)


def export(kind: str, config: dict, directory: Path) -> dict:
    axioms = config["permitted_axioms"]
    quotient = ("Quot", "Quot.mk", "Quot.lift", "Quot.ind") if "Quot.sound" in axioms else ()
    targets = (*quotient, *config["theorem_names"], *axioms, *BUILTINS, *config["definition_names"])
    output = directory / f"{kind}.ndjson"
    command = ["lake", "env", "leanexport", config[f"{kind}_module"], "--", *targets]
    with output.open("xb") as stream:
        subprocess.run(command, stdout=stream, check=True)
    with output.open("rb") as stream:
        digest = hashlib.file_digest(stream, "sha256").hexdigest()
    size = output.stat().st_size
    if not size:
        raise ValueError(f"Empty Lean export: {output}")
    return {"name": output.name, "bytes": size, "sha256": digest}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path, help="New output directory")
    args = parser.parse_args()
    config_bytes = Path("comparator.json").read_bytes()
    config = json.loads(config_bytes)
    args.output.mkdir(parents=True, exist_ok=False)
    exports = [export(kind, config, args.output) for kind in ("challenge", "solution")]
    manifest = {
        "schema": "d05-lean-export-manifest-v1",
        "comparator_config_sha256": hashlib.sha256(config_bytes).hexdigest(),
        "exports": exports,
        "evidence_boundary": "Lean exports produced; no Comparator verdict is implied.",
    }
    payload = json.dumps(manifest, indent=2, sort_keys=True) + "\n"
    with (args.output / "exports.json").open("x", encoding="utf-8", newline="\n") as stream:
        stream.write(payload)
    print(payload, end="")


if __name__ == "__main__":
    main()
