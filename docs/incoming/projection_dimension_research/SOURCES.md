# Sources and provenance

Accessed 1 December 2026. GitHub's connector was used to inspect the supplied repositories; targeted literature searches were used for mathematical context and precedence. No repository was modified.

## Direct mathematical input

- [OpenAI mathematics collection](https://github.com/openai/math), README blob `9dc39b832c0b6d9416c18a9c8d396bcda80ce351`. The manuscript catalogue was sampled, not every manuscript read.
- [Family 148 manuscript directory](https://github.com/openai/math/tree/main/preprints/The-entropy-rate-dimension-formula-for-self-similar-measures-on-the-line-September-24-2026), manuscript `main.pdf`, listed blob `da9661ecb844367fc8ff539ff730f22de1b3962b`.
- [Formalization scope](https://github.com/openai/math/blob/main/lean/docs/148.md), blob `f40e1f2a9ee44fda0b9e2725c5f57703d81471e0`.
- [Lean comparator](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/SelfSimilar.lean), blob `36631fae29445952b191f98801e772aab83dcc64`.

The scope document and comparator statement were read. The comparator's theorem is about the lower Hausdorff dimension of a real self-similar probability in terms of random-walk entropy over distinct composed maps and the Lyapunov exponent. Signed unequal ratios, arbitrary translations, and exact overlaps are included. Logarithm base cancels in the ratio. The proof of the imported theorem is assumed, not re-proved or rebuilt here. The comparator challenge statement is not itself a certificate of a successful independent Lean build.

## Other supplied repositories surveyed

- [Anthropic formal-math](https://github.com/anthropics/formal-math), README blob `3f0629d9ea71b866bfb52913c78a0309cddea0b1`.
- [AxiomMath ERH for totally real fields](https://github.com/AxiomMath/erh-totally-real), README blob `45d32957cf2ea12564176713cbfa745dd514d4a5`.
- [ProveIt incoming](https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/incoming), directory listing and README blob `f60932a589878327dc54d65d3f13d4f8fd199b66`. The incoming archives were surveyed by listing/index; their binary ZIP contents were not exhaustively read or unpacked.

These helped choose a direction. Their theorems are not used as premises in this particular manuscript. No undecidability argument or ERH assumption is needed.

## External mathematical context

- [Kittle and Kogler, The Exact Overlaps Conjecture for Self-Similar Measures on the Real Line](https://arxiv.org/abs/2610.10511), 7 October 2026. Reports the same one-dimensional generalization. No independent proof verification claimed here.
- [Rapaport, Proof of the exact overlaps conjecture for systems with algebraic contractions](https://arxiv.org/abs/2001.01332), Ann. Sci. ENS 55 (2022), 1357–1377. Earlier integer-base cases are therefore not necessarily novel consequences.
- [Feng and Hu, Dimension theory of iterated function systems](https://doi.org/10.1002/cpa.20276), CPAM 62 (2009), 1435–1500. Supplies exact dimensionality, needed to pass from lower measure dimension to full-mass dimension.
- [Brémont, Self-similar measures and the Rajchman property](https://doi.org/10.5802/ahl.94), Ann. Henri Lebesgue 4 (2021), 973–1004. Earlier broad arithmetic rigidity results.
- [Nazarov, Peres and Shmerkin, Convolutions of Cantor measures without resonance](https://www.microsoft.com/en-us/research/publication/convolutions-cantor-measures-without-resonance/), Israel J. Math. 187 (2012), 93–116. Earlier singular full-dimensional examples and convolution dimension results.
- Mattila, Fourier Analysis and Hausdorff Dimension, Cambridge UP, 2015. Standard energy and projection formulas.

Targeted searches do not prove absence of prior work. The general incidence stratification, exact sublevel-set formula and effective synthesis are proposed contributions; historical novelty remains to be checked.
