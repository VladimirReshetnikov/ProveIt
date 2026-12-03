# Source and assumption ledger

Retrieved through the GitHub connector on December 3, 2026 from `VladimirReshetnikov/ProveIt`, branch `main`. The blob hashes below identify the fetched file contents, not commit IDs. The repository may advance after this retrieval.

## ProveIt catalog and source manuscript

| Path under `docs/theorems/` | Retrieved Git blob SHA | Role |
| --- | --- | --- |
| [README.md](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/README.md) | `e267cb937628c8aeea5787f01951ef03966578b8` | Internal package index and scope; consulted to select a topic. |
| [RESULTS.md](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/RESULTS.md) | `0e7342f268e2676a91a557194da8e40ed52ea3dc` | Theorem catalog, retrieved and screened selectively; not a complete proof audit. |
| [web/README.md](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/README.md) | `7c6887e3d6f9ab18c41c51a935a7d66ac425dd01` | Vendor and result-family catalog structure. |
| [web/openai/README.md](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/openai/README.md) | `e84ae7fcba24a0c52f416bd52dd1fcea0909170d` | Screened alternate result families; no imported premise used. |
| [web/axiommath/number-theory/erh-totally-real/statements.md](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/axiommath/number-theory/erh-totally-real/statements.md) | `d7c4fbb591cdb1854df9816a0811032c7eef871e` | Screened alternate number-theory inputs; not used. |
| [web/anthropic/theoretical-computer-science/arithmetic-circuit-lower-bounds/README.md](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/anthropic/theoretical-computer-science/arithmetic-circuit-lower-bounds/README.md) | `b08add8bb697c9e12bf392ced39510adf62703bb` | Exact circuit and Laurent-series approximation model. |
| [web/anthropic/theoretical-computer-science/arithmetic-circuit-lower-bounds/statements.md](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/anthropic/theoretical-computer-science/arithmetic-circuit-lower-bounds/statements.md) | `9fe17b4108f523032e234f928483f233a8d5b1f3` | **Imported assumptions AF-V01 and AF-V02**; the real permanent instances of the exact and approximate lower bounds. |
| [web/anthropic/theoretical-computer-science/arithmetic-circuit-lower-bounds/lean.md](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/anthropic/theoretical-computer-science/arithmetic-circuit-lower-bounds/lean.md) | `536b7844bf9a4062db912fc075ccf06ae1874469` | Source declaration/proof links; no Lean build was performed. |
| [packages/theoretical-computer-science/exact-and-approximate-counting/determinant_partition_research/paper.tex](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/packages/theoretical-computer-science/exact-and-approximate-counting/determinant_partition_research/paper.tex) | `5fb5c33f89f966377b688889a4a2d2e13fbceed9` | Read first 180 lines; signed determinant compiler and common-base context. Inspiration, not a logical premise. |

The catalog's upstream Anthropic snapshot is `487d55985d80f85f6b749248c513ec43eae38336`. Its [Statement.lean](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/vp-vnp/Statement.lean) and [Solution.lean](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/vp-vnp/Solution.lean) are linked by the catalog. The cited named declarations are `Solution.mainTheorem` and `Solution.mainTheoremApprox`.

### Precise accepted premise

For a positive absolute constant c and all sufficiently large m, the m-by-m permanent over the reals requires more than m^(c (log_2 m)^(1/3)) gates, both exactly and in the formal approximation sense. The approximation model uses division-free circuits over R((epsilon)) producing a polynomial with coefficients in R[[epsilon]] and constant coefficient equal to the desired polynomial. The source counts input and constant gates as well as binary operations; the polynomial-overhead reductions in the manuscript account for these. Subtractions are simulated by adding a product with the constant -1. No claim about numerical error, Boolean circuits, or other computation models is made from this premise.

## Other literature consulted

- L. G. Valiant, *The complexity of computing the permanent*, Theoretical Computer Science 8 (1979), 189–201. DOI: <https://doi.org/10.1016/0304-3975(79)90044-6>. Standard #P-completeness of the zero-one permanent.
- M. Bóna and S. Wagner, *On the intersection of pairs of trees*, arXiv:2501.18570 (initial version, Jan. 30, 2025), <https://arxiv.org/abs/2501.18570>. Uniform overlap distribution, Moon's earlier Poisson law, and forest inclusion formula. Related work, not a premise beyond the elementary formula proved in the manuscript.
- N. Albin, J. Clemens, D. Hoare, P. Poggi-Corradini, B. Sit, and S. Tymochko, *Fairest edge usage and minimum expected overlap for random spanning trees*, Discrete Mathematics 344 (2021), 112282. <https://www.sciencedirect.com/science/article/abs/pii/S0012365X20304684>. Related work on first-moment overlap, not a premise.

## Dependency map

- Two-anchor identity: elementary enumeration, no imported recent theorem.
- One-query bit reduction: identity, balanced-digit extraction, classical matrix-tree and Cayley theorems, Valiant's #P-completeness theorem.
- Exact arithmetic lower bound: identity, local interpolation, explicit division removal, **AF-V01**.
- Border lower bound: identity, affine substitutions/linear interpolation, **AF-V02**.
- Exact upper bound: incidence determinants and exterior-algebra DP.
- Deterministic FPTAS: uniform recurrence and likelihood-ratio bound plus the exact upper bound.
- FPRAS: matrix-tree determinant lemma, Hadamard inequality, bounded-ratio Laplacian estimates, elementary concentration and exact deletion/contraction sampling.

The recent inputs are accepted as requested. The manuscript is an explicit new derivation for the selected problem, with a targeted related-literature search; global priority and breakthrough status are not independently established. The GitHub repository was read, not modified.
