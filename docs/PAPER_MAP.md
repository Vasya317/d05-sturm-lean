# D05 paper-to-Lean map

Reference: [Zenodo v0.1.3](https://doi.org/10.5281/zenodo.21922629). The published PDF SHA-256 is `ae39786e886e17a28b9bb74690ce59334e2da72dbd3f041efd5967b2ab6ee8a7`; the original archive SHA-256 is `872613d8f565900b13981f73e17374e81f16be1d7f2521546c04af00cf55d012`. Section names in this map refer to that version. All Lean names below are in `D05Sturm` unless qualified otherwise.

The zeros of $F$ are $\pm 1/50\pm(7/25)i$ and $\pm 3/5\pm(11/25)i$, with independent signs within each group. The result concerns the average $A_w$ of the two opposite shifts, not the roots of $F$ itself. At `6/25`, `3/10` and `12/25`, the corresponding quartics have `4, 2, 4` positive roots, giving `8, 4, 8` distinct real zeros of the degree-eight averages. The claim that the middle average has four distinct nonreal zeros is proved separately. The map contains 27 entries: 23 checked in Lean, three against published artifacts and one against the cited source.

| Block | Where in the paper | Evidence |
| --- | --- | --- |
| ARTIFACT | Complete version 0.1.3 | PDF and original ZIP hashes above |
| SHIFT-OP | Introduction | `cosineDerivativeEval_eq_shift_average`, `A_eq_cosineDerivativeEval` |
| PRIOR | Introduction; classical real-rooted tail | [Branden and Chasse, Theorem 1.6](https://arxiv.org/abs/1402.2795), with the symmetric average as the special case `xi = 1/2` |
| MODEL | The polynomial and the main result, equations (1) and (2) | `quarticPair`, `F`, `A`, `AllRealZeros`, `omegaSet` |
| SYMM | Proof of the symmetry and strip assertions; certificate opening | `F_neg`, `F_conj`, `A_neg`, `A_conj` |
| STRIP | Proof of the symmetry and strip assertions | `F_zero_in_strip` |
| TAIL | Proof of the tail | `A_ne_zero_of_im_pos`, `tail_mem_omegaSet`, `omegaSet_tail` |
| ROOT-LIST | Proof of the symmetry and strip assertions | `F_zero_iff` |
| GENERAL-QUARTIC | Proof idea; proof of the membership claims | `A_general_quartic`, `generalQuartic_degree` |
| REAL-DEGREE | Abstract; main theorem; exact certificate | `fPoly_eval`, `fPoly_degree`, `shiftedPoly_degree`, `qDegree_of_chain` |
| EXP-L | Exact Sturm certificate, shift `6/25` | `A_left`, `shiftedPoly_left_eval` |
| EXP-M | Exact Sturm certificate, shift `3/10` | `A_middle`, `shiftedPoly_middle_eval` |
| EXP-R | Exact Sturm certificate, shift `12/25` | `A_right`, `shiftedPoly_right_eval` |
| CHAIN-L | Exact Sturm certificate, left chain | `qChain`, `qLeft_chain_degrees`, `qLeft_last_unit`, `asReal_squarefree` |
| CHAIN-M | Exact Sturm certificate, middle chain | `qChain`, `qMiddle_chain_degrees`, `qMiddle_last_unit`, `asReal_squarefree` |
| CHAIN-R | Exact Sturm certificate, right chain | `qChain`, `qRight_chain_degrees`, `qRight_last_unit`, `asReal_squarefree` |
| ENDS-L | Sturm table, left row | `qLeft_published_endpoints` |
| ENDS-M | Sturm table, middle row | `qMiddle_published_endpoints` |
| ENDS-R | Sturm table, right row | `qRight_published_endpoints` |
| COUNT-L | Exact Sturm certificate, positive quartic roots and distinct real octic zeros | `qLeft_positiveRootCount`, `shiftedPoly_left_realRootCount` |
| COUNT-M | Exact Sturm certificate, positive quartic roots and distinct real octic zeros | `qMiddle_positiveRootCount`, `shiftedPoly_middle_realRootCount` |
| COUNT-R | Exact Sturm certificate, positive quartic roots and distinct real octic zeros | `qRight_positiveRootCount`, `shiftedPoly_right_realRootCount` |
| PATTERN | Main theorem; membership claims | `left_mem`, `middle_not_mem`, `right_mem` |
| NONREAL | Proof idea and verification route | `shiftedPoly_complex_nodup`, `middle_nonrealRootCount` |
| CONSEQUENCES | Main theorem; consequences and scope | `main`, `omegaSet_not_upper`, `omegaSet_not_interval` |
| REPLAY | Reproducibility, AI use, and provenance | Original `tools/verify_d05_sturm.py` and `reproducibility/verification_output.json` in the published ZIP |
| SCOPE | Front matter; proof idea; consequences; provenance | Original archive and provenance summaries; scope and unchanged mathematical body checked separately, not proved by Lean |

The middle non-membership uses the degree-eight complex polynomial and a proof of distinctness, not a count that silently ignores multiplicities. The tail uses a comparison of the two shifted moduli and conjugation, not an assumed formalization of the external strip-contraction theorem. These are separate inputs to the nonmonotone conclusion.
