"""Small offline tests of the release validators; no real release downloads."""

import hashlib
import json
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch
from zipfile import ZipFile

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))

from proof_graph import load_graph
from replay_bundle import unpack
from verify_assets import verify


def pin(name, payload):
    return {"name": name, "bytes": len(payload), "sha256": hashlib.sha256(payload).hexdigest()}


class ReleaseValidators(unittest.TestCase):
    def test_asset_byte_tamper(self):
        with tempfile.TemporaryDirectory() as temp:
            path = Path(temp)
            spec = pin("sample.zip", b"verified")
            asset = path / spec["name"]
            asset.write_bytes(b"verified")
            with patch("verify_assets.load_pins", return_value={spec["name"]: spec}):
                verify(path, [])
                asset.write_bytes(b"tampered")
                with self.assertRaisesRegex(ValueError, "SHA-256 mismatch"):
                    verify(path, [])

    def test_replay_bundle_exact_manifest_and_exports(self):
        with tempfile.TemporaryDirectory() as temp:
            path = Path(temp)
            records = {"challenge.ndjson": b"challenge", "solution.ndjson": b"solution"}
            pins = [pin(name, payload) for name, payload in records.items()]
            config = "f" * 64
            manifest = {"schema": "d05-lean-export-manifest-v1", "exports": pins,
                        "comparator_config_sha256": config}
            receipt = {"exports": pins, "inputs_sha256": {"comparator.json": config}}
            for case in ("verified", "altered"):
                archive_path = path / f"{case}.zip"
                output = path / case
                output.mkdir()
                with ZipFile(archive_path, "w") as archive:
                    archive.writestr("exports.json", json.dumps(manifest))
                    archive.writestr("challenge.ndjson", records["challenge.ndjson"])
                    archive.writestr("solution.ndjson", b"xolution" if case == "altered" else records["solution.ndjson"])
                if case == "verified":
                    unpack(archive_path, receipt, output)
                    self.assertEqual((output / "solution.ndjson").read_bytes(), records["solution.ndjson"])
                else:
                    with self.assertRaisesRegex(ValueError, "Export digest mismatch"):
                        unpack(archive_path, receipt, output)

    def test_graph_closure_and_axiom_allowlist(self):
        graph = {"schema": "d05-lean-proof-dependencies-v1", "roots": ["main"],
                 "node_count": 2, "edge_count": 1,
                 "nodes": [{"name": "main", "dependencies": ["propext"], "axiom": False},
                           {"name": "propext", "dependencies": [], "axiom": True}]}
        with tempfile.TemporaryDirectory() as temp:
            path = Path(temp) / "graph.json"
            path.write_text(json.dumps(graph), encoding="utf-8")
            self.assertEqual(load_graph(path, {"propext"})[2], {"propext"})
            with self.assertRaisesRegex(ValueError, "Unexpected axioms"):
                load_graph(path, set())
            graph["nodes"][0]["dependencies"] = ["missing"]
            path.write_text(json.dumps(graph), encoding="utf-8")
            with self.assertRaisesRegex(ValueError, "Dangling graph declaration"):
                load_graph(path, {"propext"})


if __name__ == "__main__":
    unittest.main()
