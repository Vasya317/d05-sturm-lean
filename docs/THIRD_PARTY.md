# Third-party material

The upstream projects and their exact Git commit IDs are listed in `lake-manifest.json`. The offline dependency asset contains the Git objects for those commits, not a modified copy of an upstream implementation. Each of the ten exact snapshots retains the original `LICENSE` file, copyright and attribution notices.

- Apache License 2.0: Mathlib, Carles Marin's `formalizations` (including the Sturm theorem used here), Plausible, LeanSearchClient, importGraph, ProofWidgets, Aesop, Qq and batteries.
- MIT License: Lean CLI package `Cli`.
- The Lean 4 binary distribution is the upstream release asset as distributed. Its `LICENSE` and `LICENSES` files remain inside the archive.

The [paper and original archive](https://doi.org/10.5281/zenodo.21922629) retain their original manuscript and executable-code licenses. The companion does not relicense the paper, its published archive or any third-party source.

The proof-export and comparison tools adapt corresponding scripts from [Vasily Stodolsky's H1053 companion v0.1.0](https://github.com/Vasya317/h1053-lean/tree/v0.1.0/scripts) for D05's eight targets and fixed archive. The adapted H1053 material retains [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/); the default MIT license here covers the new companion code, not that prior material.
