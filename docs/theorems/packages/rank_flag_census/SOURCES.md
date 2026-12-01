# Source and novelty ledger

Read through the GitHub connector on 2026-12-01. The root catalog `docs/theorems/README.md` describes 129 packages and 899 statements; `docs/theorems/web/README.md` gives 375 OpenAI families, five Anthropic projects, and the AxiomMath project. The vendor indexes were also inspected. These are source inventories, not a claim that the entirety of every proof was re-reviewed.

## Mathematical dependencies

| Source | Git blob SHA at retrieval | Role |
|---|---|---|
| [multiquadratic_rank_patterns/rank_patterns.tex](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/packages/multiquadratic_rank_patterns/rank_patterns.tex) | `ead45ef2f53e34e457b3dc75a87034d59cfbfd51` | Rank pattern Q+ABC, universality with collective linear disjointness and full BSD for the original curve over intermediate fields |
| [OpenAI 006.1 catalog](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/openai/number-theory/006-goldfelds-conjecture-densities-and-mean/006.1-goldfelds-analytic-density-conjecture.md) | `78da6e208bcc6f282eccbf126cb62f5449ce039d` | Goldfeld density and full 2-power Selmer-corank converse, underlying the accepted rank-pattern theorem |
| [OpenAI 002.1 catalog](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/openai/number-theory/002-the-full-bsd-formula-from-low-selmer/002.1-exact-birch-swinnerton-dyer-formula.md) | `54f87dc834d258ebf88f839737f4aa2ab2e3d806` | Full BSD from low full Selmer corank, underlying the accepted rank-pattern theorem |

Upstream OpenAI snapshot: `3344da59991ed94f9ba711217b29c1d760badfa6`. The arithmetic input is accepted as requested; no independently rebuilt Lean certificate is claimed. The marked-quadratic finite geometry theorem has no imported conjectural hypotheses. The paper gives a proof from elementary linear algebra and exact integer counting.

## Comparison

* [Earlier index-two census](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/packages/proveit_rank_and_enclosure_2026-12-01/papers/rank_spectrum.tex), blob `4720cf31db9fd1c7f5fcf081061dc2d5e4171f21`: specifically a polynomial algorithm for all hyperplane ranks, using Walsh moments. The present algorithm counts every dimension and complete or partial flags, also affine cosets.
* [Rank spectra and rank-query reconstruction](https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems/packages/rank_spectra_and_operator_bounds_2026-12-01): total-rank spectra and individual intermediate-field rank evaluation; not enumeration-free all-dimensional histograms or constrained flag counts.
* [Costa and Lozano-Robledo, arXiv:2610.31925](https://arxiv.org/abs/2610.31925): related rank growth for explicit multiquadratic extensions; different hypotheses and goals.
* [Khoruzhii, Gelß, Pokutta, arXiv:2607.02365](https://arxiv.org/abs/2607.02365): orbit-based recursion for global weight enumerators of third-order Reed–Muller codes, not the marked fixed-function flag census here.
* Quadratic forms, Gaussian binomial coefficients, and orbit weighting are classical. The contribution is their bounded-core combination for fixed mark length and the arithmetic realization of an entire flag law. The targeted search is not a priority certification. No global breakthrough claim is made.

Other source areas considered included the Anthropic counting/ETH statements (AF-E01/E02), the AxiomMath ERH catalog, and the OpenAI group-ring and combinatorics indexes. They are not dependencies of the selected theorem.
