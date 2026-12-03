# Source and scope ledger

Retrieved via the GitHub connector on December 2, 2026, from `VladimirReshetnikov/ProveIt`, branch `main`. The following Git blob SHA values identify the versions actually read.

| File relative to `docs/theorems/` | Git blob SHA |
|---|---|
| `README.md` | `566daa5246aaf4f1ff387c0f98e6260feab3d0ea` |
| `web/README.md` | `7c6887e3d6f9ab18c41c51a935a7d66ac425dd01` |
| `web/hexagon_complexity_catalog.tex` | `ae5b0eff3dfa8c66ec0da52249b22a640444242e` |
| `web/anthropic/theoretical-computer-science/arithmetic-circuit-lower-bounds/README.md` | `b08add8bb697c9e12bf392ced39510adf62703bb` |
| `web/anthropic/theoretical-computer-science/arithmetic-circuit-lower-bounds/statements.md` | `9fe17b4108f523032e234f928483f233a8d5b1f3` |
| `web/anthropic/theoretical-computer-science/arithmetic-circuit-lower-bounds/lean.md` | `536b7844bf9a4062db912fc075ccf06ae1874469` |
| `packages/theoretical-computer-science/local_inference_hardness_2026-11-30/README.md` | `a7f9152b14194e870610afcca49cfd669fa13458` |
| `packages/theoretical-computer-science/near_identity_permanent/README.md` | `f179d17ce104f64e2d56bb321a2417322cccfcdc` |
| `packages/theoretical-computer-science/reliability_research/README.md` | `eba4c77ae9a0e5356b0a034e04bbecbef10ef47d` |
| `packages/theoretical-computer-science/robust_border_complexity/README.md` | `d7c4551b85817e868095a69683c4fe2dc090b344` |

Main catalog: https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems

## Sole nonclassical premise

AF-V01 and AF-V02, in the A4 statements file, state the unrestricted exact and Laurent-series border arithmetic circuit lower bounds for the permanent (characteristic different from two), with exponent `m^(c*(log_2 m)^(1/3))`. The precise circuit and border definitions are in the corresponding A4 README. The pinned upstream sources are:

- https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/vp-vnp/Statement.lean
- https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/vp-vnp/Solution.lean

The catalog links `Solution.mainTheorem` and `Solution.mainTheoremApprox`. These premises are accepted under the user's instruction; no fresh independent Lean build or proof review was performed. No stronger source exponent, uniformity claim or characteristic-two permanent lower bound is used. The approximation and Taylor results use no nonclassical premise. The integer counting-hardness result uses Valiant's classical permanent theorem.

## Inspected alternatives and overlap

The main index (320 packages, 143 in theoretical computer science), web index, OpenAI and Anthropic theoretical computer science indices, and Hexagon complexity catalog were screened. The AF-E01 uniform model-counting theorem, exact rectangular multiplication premise in `asymptotic_sum_formula`, and several related counting packages were also inspected. They were not selected as dependencies. The relevant adjacent work in the table treats product-weight random permutations, near-identity permanents, residual-node network reliability, and finite test sets for border hardness. The current observable is instead the maximum matching cardinality of an independent-edge realization.

This was a targeted review, not a proof-by-proof reading of all 320 packages or 375 OpenAI families. A fetch of `complexity_transfers_2026-12-02/README.md` returned 404; its title was visible in the main index. No assertion of complete non-overlap is made.

## External literature checks

- L. G. Valiant, *The complexity of computing the permanent*, Theoretical Computer Science 8 (1979), 189–201. https://doi.org/10.1016/0304-3975(79)90044-6. Classical counting-completeness input.
- Random bipartite matching threshold and Hall obstructions: J. A. V. in *A Course in the Probabilistic Method*, theorem 5.6.3 (search-result excerpt): https://mathweb.ucsd.edu/~jverstra/738.pdf . Used as context only, not a proof dependency.
- Stochastic matching expected-optimum benchmark: https://tetali.math.gatech.edu/PUBLIS/CTT.pdf (search-result excerpt). Probing/commitment is not the problem considered here.
- Expected maximum matching discussion: https://cs.stackexchange.com/questions/162820/expected-maximum-matching-size-in-a-random-bipartite-graphs . Context only, not a proof dependency.

Searches included `expected maximum matching size random bipartite graph independent edge probabilities computation exact`, `stochastic matching expected maximum matching cardinality independent edge failures exact computation`, and `random bipartite graph perfect matching probability isolated vertices asymptotic Hall obstruction`. Classical isolated-vertex and Hall estimates are acknowledged. The proposed new contribution is the higher-order local Möbius algorithm, Taylor gaps, relative rare-tail precision and exact-hardness transfer together. These searches do not establish worldwide priority or breakthrough status.
