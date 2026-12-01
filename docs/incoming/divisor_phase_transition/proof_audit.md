# Proof audit and provenance

## Dependency chain

1. OpenAI Math family 012: mixed decorrelation of fixed bin-phase vectors, plus the one-variable limiting means. Finite Fourier inversion gives joint bin-count independence.
2. Classical Billingsley / Donnelly–Grimmett PD(1) marginal theorem. Rounded bin coordinates approximate each finite rank with deterministic error at most 1/J. Exact total mass 1 supplies expected-tail control, upgrading the joint limit to the l1 topology.
3. Subset-sum support is 1-Lipschitz in l1 for Hausdorff distance; the fair-bit measure is 1-Lipschitz for W1. Repeated prime powers are treated separately to recover the actual uniform-on-divisors law: their total log contribution has bounded mean before normalization. Coprimality gives the exact factorization for n(n+1).
4. In a fixed GEM environment, first-differing fair bits have probability 2^(-k). A uniform one-stick transversality bound controls the conditional energy factor in expectation. Markov + Borel–Cantelli bounds these factors subexponentially, while the strong law bounds the residuals. This proves finite s-energy for every s<log 2 without an unjustified annealed energy estimate. The cylinder cover gives the matching upper dimension.
5. Integrate the squared L2 norms of mollified convolutions over the slope. The kernel bound is controlled by the product of the two 1/2-energies. Fatou and weak compactness give L2 for almost every slope. Independent continuous first residual lengths supply a random slope independent of the tail measures, and all four first-bit branches share that slope. This proves almost-sure, not merely averaged, L2 regularity.
6. Full support and the first residual's density give zero single-partition point-hit probability and positive two-partition point-hit probability at every interior target. Conditioning on compact tail sets and the slope proves the absence of distance atoms away from deterministic anchors; this justifies the inner natural-density limits. The diagonal argument explicitly does not give a rate.

## Source records

Retrieved through the GitHub connector on 30 November 2026:

- [OpenAI Math README](https://github.com/openai/math/blob/main/README.md), blob 9dc39b832c0b6d9416c18a9c8d396bcda80ce351.
- [OpenAI Math CONTENTS.md](https://github.com/openai/math/blob/main/CONTENTS.md), blob 7d4a8770643439016a70f23a4524d0ebacc78900.
- [Family 012 source, labels.tex](https://github.com/openai/math/blob/main/preprints/The-joint-Dickman-law-for-consecutive-integers-September-24-2026/build/sections/labels.tex), blob e177dab663abc5e315a74488de49256114dfa7e3. Proposition `prop:mixed` is the exact assumed input.
- [Family 012 source, distribution.tex](https://github.com/openai/math/blob/main/preprints/The-joint-Dickman-law-for-consecutive-integers-September-24-2026/build/sections/distribution.tex), blob 440544a3065e38bad7fa623739b476b785dab5a0. The opening subsection explicitly gives the factorization for all fixed functions of the bin-count vectors.
- [Lean formalization scope](https://github.com/openai/math/blob/main/lean/docs/012.md), blob a92487d8cc5e8fa243fc0af64b8be34a06d165f0. The headline joint Dickman and ordering corollaries are advertised as formalized; this note does not claim the stronger intermediate input was separately checked.
- [Anthropic formal-math README](https://github.com/anthropics/formal-math/blob/main/README.md), blob 3f0629d9ea71b866bfb52913c78a0309cddea0b1, and [AxiomMath ERH README](https://github.com/AxiomMath/erh-totally-real/blob/main/README.md), blob 45d32957cf2ea12564176713cbfa745dd514d4a5. Both surveyed; no mathematical dependency from them is required here.

Related-work screening included the classical prime-factor limit, Ford–Green–Koukoulopoulos on divisor concentration, recent work on random Bernoulli convolutions, and Matsunami's November 28 preprint on a divisor-gap constant. The cited literature search was targeted, not exhaustive; no claim of priority is certified. The proof is an original derivation for this task and a proposed research result under the requested assumption, not a verified resolution of a named open problem.

## Checks

The LaTeX manuscript was compiled twice and the resulting pages rendered for visual review. The Python computation is only a finite check and exploratory diagnostic. No formal proof checker or independent specialist was used for the new arguments.
