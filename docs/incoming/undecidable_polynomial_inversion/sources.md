# Source provenance (retrieved December 1, 2026)

GitHub connector files inspected:

| Repository file | Git blob SHA |
| --- | --- |
| [Anthropic README](https://github.com/anthropics/formal-math/blob/main/README.md) | `3f0629d9ea71b866bfb52913c78a0309cddea0b1` |
| [OpenAI README](https://github.com/openai/math/blob/main/README.md) | `9dc39b832c0b6d9416c18a9c8d396bcda80ce351` |
| [OpenAI CONTENTS.md](https://github.com/openai/math/blob/main/CONTENTS.md) | `7d4a8770643439016a70f23a4524d0ebacc78900` |
| [AxiomMath README](https://github.com/AxiomMath/erh-totally-real/blob/main/README.md) | `45d32957cf2ea12564176713cbfa745dd514d4a5` |
| [OpenAI family 242 scope](https://github.com/openai/math/blob/main/lean/docs/242.md) | `bd25e975fa489a857799fe63e10890a3de33e9a7` |
| [SingleFold comparator](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/SingleFold.lean) | `1ca4b4e2c4aabdc4a3a8d45d661502273f4bf919` |
| [Single-fold paper README](https://github.com/openai/math/blob/main/preprints/Single-fold-Diophantine-representations-September-24-2026/README.md) | `5e155748ed96748fe1188bc1d6261f01e8a1577e` |

The primary input is the theorem as stated in family 242 and the comparator. The upstream comparator is a challenge statement with a placeholder proof, not a proof receipt. The repository scope note reports a separate formalization. This note neither runs it nor audits its proof. A source-file fetch for `paper.tex` did not succeed; the paper's statement was confirmed through the scope and comparator, and the [HTML transcription of the paper](https://wcook04.github.io/plectis-atlas/papers/Single-fold-Diophantine-representations-September-24-2026.html) was consulted for the caveat about unspecified numerical constants. The primary manuscript PDF is linked from the paper README.

## Limited priority search

Search terms included `injective polynomial natural numbers undecidable range`, `polynomial injection recursive range Matiyasevich`, `birational undecidable integer polynomial map image`, and `polynomial map undecidable image integer points injective`.

Relevant adjacent work:

- Dorothy Bollman and Miguel Laplaza, *Some Decision Problems for Polynomial Mappings*, TCS 6 (1978), 317–325, [DOI](https://doi.org/10.1016/0304-3975(78)90010-5). Studies undecidability of injectivity/surjectivity/bijectivity for variable polynomial input, rather than image membership for one fixed known injection.
- Jason Bell, *An undecidable problem in dynamics*, [arXiv:2610.22123](https://arxiv.org/abs/2610.22123), October 15, 2026. Studies intersections of iterated images of subvarieties, a different decision problem.

The search did not establish priority. The paper is a proposed research contribution rather than a claim of a verified first discovery or a resolution of a distinct named conjecture.
