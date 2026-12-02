# Source and dependency audit

Repository inspected through the GitHub connector: `VladimirReshetnikov/ProveIt`, branch `main`. The main branch returned SHA `51441bb73539b3948290359e40c1310164d04de3` during the inspection on December 2, 2026. The content blob SHAs below were returned with the individual files; the branch may subsequently move.

## Repository source files actually retrieved

| Path relative to `docs/theorems/` | Git blob SHA | Role |
|---|---|---|
| `README.md` | `e4298dfad69400ce6ed893f48ef73fa7d97d2d56` | Top-level research package inventory; used to avoid duplicating nearby results. |
| `web/README.md` | `985b403abcdc6749a166aefe6a974b19fb85d911` | Web catalog layout and upstream snapshot information. |
| `web/openai/theoretical-computer-science/README.md` | `40b5c60b1e36e1288be84d5cc0bc0a0b2b353067` | Source family index. |
| `web/openai/theoretical-computer-science/107-matrix-multiplication-with-exponent/lean.md` | `220829f364c2ef0ddac333f1f611fa5f50fc1535` | **Primary imported mathematical premise**: exact division-free formal rectangular exponent. |
| `web/openai/theoretical-computer-science/379-euclidean-tensor-geometry-and-its/lean.md` | `c2802f8ff071abfd34153f02e615880af1e6e360` | Cross-reference to the same exact exponent and formalization scope. |
| `web/openai/theoretical-computer-science/379-euclidean-tensor-geometry-and-its/379.6-the-matrix-multiplication-exponent-is.md` | `03bd503e376165221cec01f6d41f6672a0232268` | Context for exact exponent lower bounds. |
| `web/openai/theoretical-computer-science/107-matrix-multiplication-with-exponent/107.1-an-upper-bound-of-9-4-for-the-matrix.md` | `a724fc011f4ff461bb242f47c2955148c99787ce` | Earlier square upper bound; not the full rectangular premise. |
| `packages/theoretical-computer-science/four_cycle_research/paper.tex` | `3af2b587865de880aaa72f2274dd88f65f57319a` | Related but different sparse graph algorithm and uniformity argument. |
| `packages/theoretical-computer-science/proveit_asymptotic_complexity_2026-12-01_2/README.txt` | `0f40d6554c50bda46b61e8084f19037afab850b0` | Related low-rank Gaussian differentiation and thin-product witness results; not the new chain law. |
| `web/anthropic/theoretical-computer-science/fine-grained-algorithms/statements.md` | `d7324932a038d53bf3eb03702dede6b15c693127` | Reviewed as an alternative direction; not needed in the final proof. |
| `web/anthropic/theoretical-computer-science/k-cnf-counting-and-eth/statements.md` | `5c346ed84c9aad974741786ddb47d6bb79bf68f1` | Reviewed as an alternative direction; not needed in the final proof. |

Browser base for the catalog: <https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems>.

Pinned upstream OpenAI scope and comparator:
- <https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/107.md>
- <https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/379.md>
- <https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/MatrixExponent.lean#L121-L131>

## External result used

Omar Graia, *Optimal Deterministic Fully Sparse Matrix Multiplication*, arXiv:2608.18496v1 (August 19, 2026): <https://arxiv.org/html/2608.18496v1>. Read the HTML theorem statements and the nested-recovery proof, especially Algorithm 1, Theorem 3.3, Claim 1, the identity fallback and sketch-size/cost accounting in Section 3, and the application to multiplication in Section 4. The new paper imports this theorem, including its arbitrary-ring deterministic recovery and polylogarithmic sketch column sparsity, rather than reproving it. The single-product result is already implicit in Graia's Corollary 1.2 and the associated lower-bound reduction. The general recovery theorem applies to any unknown sparse matrix whose two-sided sketches can be computed.

H. Bennett, K. Gajulapalli, A. Golovnev, E. Warton, *Output-Sparse Matrix Multiplication Using Compressed Sensing*, APPROX/RANDOM 2026, <https://doi.org/10.4230/LIPIcs.APPROX/RANDOM.2026.40>. Background on recovery and known two-factor padding lower bound.

W. Baur and V. Strassen, *The complexity of partial derivatives*, Theoretical Computer Science 22 (1983), 317–330. Classical reverse differentiation; the needed constant-factor simulation and removal of divisions are explicitly proved in the note.

## Dependency separation

- The exact rectangular exponent is accepted as requested, not independently verified by a Lean replay. Both its upper and lower halves are needed for the closed-form exact exponents.
- The general dense-chain characterization, sparse-chain reduction and lower bound, finite five-profile law, explicit three-factor separation, square-root-internal-dimension phase diagram, and sum-of-independent-chains extension are derived in this note. They are not claimed as independently reviewed or priority-certified.
- The upper bound additionally assumes the correctness of Graia's recovery theorem. The matching lower bound is independent of that recovery theorem. The small-instance tests use separate elementary reference code, not the upstream algorithms.
- Source coverage was selective, not a full read of every theorem package or every web family. The focused search for output-sparse matrix chains did not establish publication priority.
