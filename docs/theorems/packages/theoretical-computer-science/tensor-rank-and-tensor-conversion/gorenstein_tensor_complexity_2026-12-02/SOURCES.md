# Source provenance and dependency audit

Repository: https://github.com/VladimirReshetnikov/ProveIt

Read through the GitHub connector, using the `main` ref on 2 December 2026. The listed SHA values identify the retrieved file blobs rather than a claimed immutable commit of the entire repository. The root theorem README reported 307 packages and 2,175 catalogued statements; the web README covered Anthropic, OpenAI, AxiomMath and two separate Hexagon catalogs. The package inventory and selected relevant results were screened, not the full proof of every theorem.

| Source path (under `docs/theorems/`) | Git blob SHA | Use |
|---|---|---|
| `README.md` | `41cf162efb52bcd1da054634aa3538b260762a34` | Package inventory and status |
| `RESULTS.md` | `9e790c9fc6873c7d5533a4d90f9667a2d92dc672` | Theorem statements, comparison with related packages |
| `web/README.md` | `7c6887e3d6f9ab18c41c51a935a7d66ac425dd01` | Vendor and Hexagon catalog coverage |
| `web/hexagon_complexity_catalog.tex` | `ae5b0eff3dfa8c66ec0da52249b22a640444242e` | Entry C20 (Input U), universal rank bounds |
| `packages/theoretical-computer-science/circumradius_law_2026-12-02/paper.tex` | `223aba2f746aef99f0d0ab2d8c41d0b7de795c0b` | Theorem `thm:main`, Corollary `cor:acute` (Input G), generic lower bound |
| `web/openai/theoretical-computer-science/379-euclidean-tensor-geometry-and-its/379.6-the-matrix-multiplication-exponent-is.md` | `03bd503e376165221cec01f6d41f6672a0232268` | Input M: benchmark omega=9/4 |
| `packages/theoretical-computer-science/asymptotic_complexity_research_2026-12-02/papers/local_algebras.tex` | `31f0753f91658faef3ec13e528d4f36271c45e5d` | Closest conceptual precedent (rectangular matrix multiplication and characteristic-two unary complexity) |

## External references

- Alman, Michałek and Vassilevska Williams, *Upper and lower bounds for the universal asymptotic rank exponent*, [Hexagon 2611.01211v1](https://hexagonmath.org/2611.01211v1), November 2026. The primary record could not be fetched via public web lookup; the precise theorem was obtained from ProveIt's C20 entry and corroborated by the [indexed abstract](https://hub.valency.io/works/W_4gv4knua). The paper is not independently audited.
- Kaski and Michałek, *A Universal Sequence of Tensors for the Asymptotic Rank Conjecture*, ITCS 2025, [DOI 10.4230/LIPIcs.ITCS.2025.64](https://doi.org/10.4230/LIPIcs.ITCS.2025.64). The HTML full text was consulted, particularly Definition 7 and Theorems 3 and 6. The manuscript gives a self-contained direct-sum orbit-indicator construction using this idea rather than relying on their main theorems as black boxes.
- Related literature examined during the targeted novelty search included *Hankel and Multiplication Tensor Completions for Cactus Rank*, [arXiv:2606.30600](https://arxiv.org/abs/2606.30600), and *Asymptotic Rank Speedup Theorems, Revisited*, [arXiv:2605.21738](https://arxiv.org/abs/2605.21738). This is not a comprehensive priority search.

## Dependency separation

1. Structural algebra, rank sandwich, explicit 0–1 family, universal exponent identity, nilpotence threshold, ordinary fixed-base circuit exponents, scalar equivalence and inversion/unary statements: proved directly in the manuscript, without the recently catalogued claims.
2. Numerical range 2/sqrt(3) <= alpha_F <= 10161/8503 and its quantitative consequences: Input U.
3. Generic lower bound in the parameterized algebra subfamily: Input G.
4. Comparison with 9/8: Input M and the elementary normalization from side length n to matrix dimension n^2.

All three recent inputs are taken as true under the request. The new result is a proposed research contribution, not an independently peer-reviewed or formalized breakthrough claim.
