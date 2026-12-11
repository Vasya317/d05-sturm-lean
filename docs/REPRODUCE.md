# Reproduce the D05 checks

Run the commands from the same tagged source tree as the release assets. Before checking, verify each asset against the release manifest. The graph and exports below are generated artifacts; the public library does not depend on them to build or import.

| Goal | Minimum starting point |
| --- | --- |
| Apply a theorem | [Lean/Lake and Git](#source-build-and-consumer-example); no release assets, though Lake fetches dependencies |
| Inspect dependencies | [Graph archive](#dependency-graph), 5.03 MB; 49,596 declarations and 1,133,385 edges |
| Recheck the article's arithmetic | [Original Zenodo archive](#paper-certificate), about 126 KB, plus Python |
| Replay the retained Lean proof | [Tagged scripts and the fixed export ZIP](#statement-comparison-and-kernel-replay), 63.16 MB compressed, about 385 MB extracted; Linux with Bubblewrap for replay |
| Do a cold rebuild | [Tagged source, Git snapshots and pinned Windows Lean](#source-restoration-without-dependency-downloads), about 930 MB for the restore inputs; 8.08 GB final tree observed, not peak disk |

```sh
python tools/verify_assets.py downloaded-release-assets
```

The [asset pins](verification/asset-pins.json) identify the exact graph, retained exports, dependency sources, binary toolchain and unmodified paper archive. A successful hash check is not a build or proof verdict.

`d05-companion-source-v0.1.0.zip` is a separately uploaded source snapshot, not GitHub's generated source download. Its `SOURCE_MANIFEST.json` covers every contained source file. Verify its contents, or compare the archive with the checked-out release tag:

```sh
python tools/source_bundle.py verify d05-companion-source-v0.1.0.zip
python tools/source_bundle.py verify d05-companion-source-v0.1.0.zip --against-checkout
```

The immutable release attestation is the outer pin for the ZIP as a whole; the ZIP does not contain its own digest. The other seven files are listed in `asset-pins.json`.

For an immutable GitHub release, also check the tag attestation with `gh release verify <tag>` and each explicitly uploaded file with `gh release verify-asset <tag> <path>`, from the companion repository. This verifies publication provenance, not Lean proof validity.

## Source build and consumer example

```sh
lake build D05Sturm
lake env lean -DwarningAsError=true examples/Consumer.lean
```

The default build resolves the Git commits in `lake-manifest.json`; it may use dependency caches. From a Git checkout with the release tag available, get the exact revision with `git rev-parse 'v0.1.0^{commit}'`. In a downstream `lakefile.toml`, use the resulting full SHA (not the placeholder):

```toml
[[require]]
name = "d05_sturm"
git = "https://github.com/Vasya317/d05-sturm-lean.git"
rev = "<full-release-commit>"
```

Then use `import D05Sturm`. The [consumer example](../examples/Consumer.lean) applies the tail at `1/2`, which is not one of the three exact-count shifts. Running the example inside the companion repository is a local import test, not a test of the public Git route. To test that route from a separate Lake project:

```sh
python tools/check_git_consumer.py new-consumer --revision <full-release-commit> --cache
```

The script checks the fetched commit and dependency lock. `--cache` downloads the relevant Mathlib cache; it is not the offline rebuild option.

## Paper certificate

Use the original [Zenodo ZIP](https://doi.org/10.5281/zenodo.21922629), not a newly generated substitute. Verify its SHA-256 against the [claim map](PAPER_MAP.md), extract it in a new directory, run `python tools/verify_d05_sturm.py` there and compare the result with the original `reproducibility/verification_output.json`. This retests the published arithmetic; it does not check the Lean proof.

## Dependency graph

```sh
lake env lean --run tools/ExportProofGraph.lean proof-dependencies.json
python tools/proof_graph.py proof-dependencies.json
python tools/proof_graph.py proof-dependencies.json --declaration D05Sturm.main
```

`roots` lists the paper-facing entry points. `nodes` contains the name, originating module, axiom flag and direct declaration dependencies of each reachable constant. `node_count` and `edge_count` give the closure size. Follow one node's `dependencies` to inspect its direct references. The graph includes Mathlib and toolchain declarations; it is not an export of proof terms.

## Statement comparison and kernel replay

To replay the exact retained exports, download `d05-comparator-export-v2.zip` from the release for this tag. Verify the source and asset bytes with the [fixed-export receipt](verification/exports-v2.json) and run:

```sh
python tools/replay_bundle.py d05-comparator-export-v2.zip --verify-only
python tools/replay_bundle.py d05-comparator-export-v2.zip
```

The first command works on Windows or Linux and checks bytes only; the second requires Linux with `bubblewrap` and runs the sandboxed checks. The release CI dispatch uses this second route on the tag; it does not regenerate the exports.

For fresh exports, build the intentionally separate modules and write the outputs to a new directory:

```sh
lake build +Challenge +Solution
python tools/export_comparator.py exports
```

The `Challenge` placeholder declares a target and is never imported by the library or `Solution`. The local replay below verifies trusted solution bytes against the export manifest. For direct comparison and isolated kernel replay, use Linux with working `bubblewrap`:

```sh
python tools/local_kernel_replay.py exports replay-results

lake comparator --config comparator.json --paranoid \
  --challenge-from-export exports/challenge.ndjson --solution-from-export exports/solution.ndjson

lean --load-dynlib="$(lean --print-prefix)/lib/lean/libLake_shared.so" \
  --run tools/CompareProofExports.lean exports/challenge.ndjson exports/solution.ndjson
```

On Windows, the last command can load `bin/libLake_shared.dll` from the directory returned by `lean --print-prefix`. A successful local comparison and kernel replay are not a hosted sandbox verdict. The [claim map](PAPER_MAP.md) is the human-readable link to the paper; Comparator does not read the PDF.

## Source restoration without dependency downloads

The restore inputs are a fresh D05 source tree, `dependencies.json` and `dependency-git-snapshots.tar.gz` from the same release, and the original Lean binary distribution for the documented platform. Verify all of them before extraction. Python 3.12 and Git are prerequisites. Set `PATH` to the verified Lean distribution before invoking Lake:

On Windows the same sequence can be started as one command, using an unused work path. It verifies the three restore assets and records elapsed build time and the resulting work tree size:

```powershell
python tools/cold_rebuild.py downloaded-release-assets new-build-directory
```

For a manual run with an already extracted and verified toolchain:

```sh
python tools/offline_dependencies.py restore . dependency-bundle
lake --no-cache build D05Sturm +Challenge +Solution
lake env lean -DwarningAsError=true examples/Consumer.lean
```

Restore requires an absent `.lake` directory, checks the lock and tarball digest, and restores exact Git commit objects with every network transport disabled for Git. `--no-cache` requests compilation from sources rather than downloaded `.olean` files. For an OS-level offline check, disable the runner's network after staging the verified assets. The release receipt must identify the platform, network restriction, elapsed time and measured disk use; do not infer them from the size of the Git checkout.

The recorded [cold Windows build](verification/cold-source-build-v1.json) took about 22 minutes for the Lean compilation and produced an approximately 8.08 GB final work tree, including the unpacked toolchain and regenerated graph. Allow additional room for the staging archives and temporary files. This is measured final size, not peak disk. The graph regenerated on that build with the same SHA-256 as the release graph.
