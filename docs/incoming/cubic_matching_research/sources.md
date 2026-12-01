# Source provenance and dependency audit

Repository information retrieved with the GitHub connector on December 1, 2026. The assumptions are accepted as requested, rather than independently established. Blob IDs are those returned by the connector for the inspected files (not commit IDs).

| Repository / file | Blob SHA | Use |
|---|---|---|
| [anthropics/formal-math README](https://github.com/anthropics/formal-math/blob/main/README.md) | `3f0629d9ea71b866bfb52913c78a0309cddea0b1` | survey and sparse count bound |
| [vp-vnp/README.md](https://github.com/anthropics/formal-math/blob/main/vp-vnp/README.md) | `20bb96a82948c9e04ebba09a7b3ee46929cbda8b` | I2 scope |
| [vp-vnp/Statement.lean](https://github.com/anthropics/formal-math/blob/main/vp-vnp/Statement.lean) | `e64db90a929defe35d5b76d6eaa9bc0c87843ad3` | exact definitions of Computes, Approximates, Beyond, MainTheoremApprox |
| [vp-vnp/Challenge.lean](https://github.com/anthropics/formal-math/blob/main/vp-vnp/Challenge.lean) | `4bdf5196eb3660e259f858954f2d4e6c89ce1adb` | scope of comparator challenge; challenge is a statement file, not the proof |
| [eth/README.md](https://github.com/anthropics/formal-math/blob/main/eth/README.md) | `0b3dcf4a858ff802b3275fc5999ffb134c74de60` | I4, together with root README clause-count bound |
| [openai/math README](https://github.com/openai/math/blob/main/README.md) | `9dc39b832c0b6d9416c18a9c8d396bcda80ce351` | catalog and research status |
| [openai/math CONTENTS.md](https://github.com/openai/math/blob/main/CONTENTS.md) | not recorded | families 113, 126, 379; exact quantitative manuscript claims |
| [lean/docs/113.md](https://github.com/openai/math/blob/main/lean/docs/113.md) | `1d8966739519f3b75c8aaa44b4570492137999ce` | I3 FPRAS scope, bit-time and exact zero |
| [lean/docs/126.md](https://github.com/openai/math/blob/main/lean/docs/126.md) | `e64c42eb6358254a54f8c3e869f3b2a1995db75c` | I1, distinguishes weaker formal claim from positive-shift exponential paper claim |
| [lean/docs/379.md](https://github.com/openai/math/blob/main/lean/docs/379.md) | not recorded | I2 stronger manuscript, narrower formal scope |
| [AxiomMath/erh-totally-real README](https://github.com/AxiomMath/erh-totally-real/blob/main/README.md) | `45d32957cf2ea12564176713cbfa745dd514d4a5` | surveyed only; no dependency |

The complete-graph rank theorem was verified at the catalog/abstract and scope-note level, not by inspecting or checking every line of the PDF proof. The same applies to the stronger November 24 arithmetic bound. The source manuscripts are linked in the paper bibliography. The exact Anthropic circuit theorem's formal statement was read; the Lean proof was not rebuilt.

## Related ProveIt items

The [incoming directory](https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/incoming) was listed. ZIP central directories were inspected for five related archives; README and opening TeX material were extracted from the first three below. The other two were inspected at filename level only.

- `logarithmic_girth_hardcore_circuits.zip`: independence polynomial on high-girth cubic bipartite graphs; different gadget and completion construction, no matching-polytope odd-cut transfer.
- `checkerboard-permanent.zip`: square-grid matching polynomial with vertex activities; permanent extraction and direct spectrahedral lower bounds, not the shifted matching-polytope slack matrix.
- `geometric_sdp_lower_bounds.zip`: matching and TSP SDP bounds for geometric cost families, not high-girth cubic graphs.
- `pit-from-permanent-hardness.zip`: polynomial identity testing.
- `ai_math_research_extensions_2026-12-01.zip`: quantum and geometry folders.

This comparison is deliberately limited to the retrieved material and does not certify novelty against every archive or all literature.

## Public literature checked

- Rothvoss, [The Matching Polytope has Exponential Extension Complexity](https://doi.org/10.1145/3127497), JACM 2017: complete-graph LP lower bound; not needed for the new PSD transfer.
- [Lemmata extended formulations topic](https://lemmata.iol.berlin/t/extended-formulations): Pokutta's November 27, 2026 listing describes approximate SDP reductions from shifted matching PSD rank. The new construction specializes the host graph, not just the cost vectors.
- [OpenAI family 126 public scope summary](https://mathcommunity.github.io/oai-math-revised/papers/Exponential-PSD-rank-of-positively-shifted-matching-matrices-October-5-2026/): confirms abstract and distinction between paper and Lean strength.

## Dependency map

Structural Theorem 1: elementary graph and matching arguments, no imported breakthroughs.

Theorem 2(a): structural transfer + positive-shift PSD rank theorem I1 + standard finite-dimensional Slater duality. The upper bound at rho=1 needs no I1. The complete-graph LP lower bound already gives an unshifted LP consequence independently.

Theorem 2(b): structural transfer + I2. The stronger quantitative bound is conditional on the paper-level family 379 claim; Anthropic's formal theorem gives a separate fallback. Degree-component transfer uses elementary circuit homogenization.

Theorem 2(c): exact binary-weight gadget + I3, and standard self-reduction and maximum matching for sampling. No assumption of an already-weighted FPRAS is needed.

Theorem 2(d): elementary parsimonious CNF encoding + I4.
