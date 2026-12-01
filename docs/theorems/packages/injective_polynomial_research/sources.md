# Source provenance and novelty check

Fetched through the GitHub connector, 30 November 2026:

| Source | Blob SHA | Role |
|---|---|---|
| [OpenAI/math README](https://github.com/openai/math/blob/main/README.md) | `9dc39b832c0b6d9416c18a9c8d396bcda80ce351` | Overview and verification caveats |
| [OpenAI/math CONTENTS](https://github.com/openai/math/blob/main/CONTENTS.md) | `7d4a8770643439016a70f23a4524d0ebacc78900` | Family 242 catalogue |
| [Family 242 manuscript directory](https://github.com/openai/math/tree/main/preprints/Single-fold-Diophantine-representations-September-24-2026) | PDF listed as `b9c253ce472a21efbc6aa636730c33d5c541d3e5` | Theorem 1.1, imported as assumed |
| [Family 242 formalization scope](https://github.com/openai/math/blob/main/lean/docs/242.md) | `bd25e975fa489a857799fe63e10890a3de33e9a7` | Claimed scope: unique complete witness |
| [Comparator statement](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/SingleFold.lean) | `1ca4b4e2c4aabdc4a3a8d45d661502273f4bf919` | Exact statement inspected, not rebuilt; challenge file has placeholder proof by design |
| [Anthropic/formal-math README](https://github.com/anthropics/formal-math/blob/main/README.md) | `3f0629d9ea71b866bfb52913c78a0309cddea0b1` | Repository screening only |
| [AxiomMath/erh-totally-real README](https://github.com/AxiomMath/erh-totally-real/blob/main/README.md) | `45d32957cf2ea12564176713cbfa745dd514d4a5` | Repository screening only |

## Literature check

- [Plectis Atlas manuscript transcription](https://wcook04.github.io/plectis-atlas/papers/Single-fold-Diophantine-representations-September-24-2026.html) reproduces Theorem 1.1 and notes existential constants not numerically displayed. Used to cross-check the statement, not to verify its proof.
- [MathOverflow question on decidability of polynomial injectivity and surjectivity (2013)](https://mathoverflow.net/questions/138106/are-surjectivity-and-injectivity-of-polynomial-functions-from-mathbbqn-to): prior residual-masking and polynomial-packing technique for deciding injectivity of variable polynomial inputs over the integers. Our problem concerns range membership for a single polynomial already guaranteed injective.
- Targeted web queries for `injective polynomial undecidable range`, `polynomial injection undecidable image`, and `polynomial noncomputable inverse Diophantine` found related literature but did not establish prior publication of the combined square-trace, sparse-range and eventual inverse-growth results. This search is limited and is not a novelty certification.

No external paper PDFs were analyzed directly; the primary premise was checked from the repository's statement and scope note and the HTML manuscript transcription. The results are conditional on the stipulated correctness of family 242.
