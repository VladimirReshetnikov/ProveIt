# Source provenance and proof dependencies

Retrieved on December 1, 2026 via the GitHub connector. These are blob SHA identifiers, not commit hashes. Links point to the public default branch, which may change. The paper's bibliographic links and this file provide the precise inputs.

## Direct mathematical input

Repository: https://github.com/openai/math

Paper directory: https://github.com/openai/math/tree/main/preprints/Exponential-PSD-rank-of-positively-shifted-matching-matrices-October-5-2026

Title: *Exponential PSD rank of positively shifted matching matrices*, OpenAI, October 5, 2026.

Files under `preprints/Exponential-PSD-rank-of-positively-shifted-matching-matrices-October-5-2026/`:

| File | Git blob SHA |
|---|---|
| README.md | `cea68e3b0c432605f0c96cb709be17434ac90052` |
| build/source/main.tex | `e57d150d237fe6c6cc3cd7ad965b32f81177d754` |
| build/source/sections/introduction.tex | `fec5073a33fa19ef8045378ca681c8f80352883d` |
| build/source/sections/matching.tex | `d470559dcc7ced19207e83f32a4d9310ee780b9d` |

Source theorem: Theorem 1.1 (`thm:main`) proves exponential real PSD rank for all sufficiently large even n and each fixed positive shift rho in (0,1), with exponent independent of rho.

Quantitative dependency: in `sections/matching.tex`, proof of `thm:main`, the last error bound is `2n 4^{-t} + n(16 L)^{-t}`, with `t` the largest even integer such that `k t <= n`, `k` an absolute fixed cell size, and `L=2^{99}`. The proof gives the opposite lower bound `1-rho` on the separating-functional error if a PSD factorization of order at most `2^t` exists. The report derives uniformity for `1-rho >= 2^{-t}` for all sufficiently large n, rather than assuming a uniform threshold in the headline theorem. This extraction is what permits growing approximation factors. The fixed-factor and fixed-error statements do not need this quantitative reading.

The source `lean/docs/126.md` (blob `e64c42eb6358254a54f8c3e869f3b2a1995db75c`) explicitly describes a superpolynomial unshifted lower bound and not the exponential positive-shift theorem. Link: https://github.com/openai/math/blob/main/lean/docs/126.md

The input theorem and its internal estimates are assumed correct; the source has not been independently re-proved or formalized here.

## Other repositories surveyed

- https://github.com/anthropics/formal-math — README blob `3f0629d9ea71b866bfb52913c78a0309cddea0b1`; catalogue includes zeta zeros, fine-grained complexity, ETH, VP vs VNP, and lattices. No theorem needed in these transfers.
- https://github.com/AxiomMath/erh-totally-real — README blob `45d32957cf2ea12564176713cbfa745dd514d4a5`; totally real/CM zero-free theorems with specified external axioms. No theorem needed in these transfers.
- https://github.com/openai/math — README blob `9dc39b832c0b6d9416c18a9c8d396bcda80ce351`; contents catalogue family 126 selected.

## Closest prior work identified in targeted web searches

- Sebastian Pokutta, *SDP hardness of approximation via shifted matching reductions*, v1 November 27, 2026: https://lemmata.iol.berlin/sdp-hardness-in-p . Uses the same shifted rank theorem for constant-factor positive-metric matching and V-join (two-star tree metrics) and min odd cut. The present note restricts matching to distinct points of one fixed line point set, derives a uniform growing-factor regime, and gives a separate TSP threshold result. We do not claim the general constant-factor metric implication as new.
- Sebastian Pokutta, *LP hardness of approximation for polynomial-time solvable problems*, https://lemmata.iol.berlin/lp-hardness-in-p/ . Analogous prior LP reductions.
- Alec Kriebel, *Exact semidefinite complexity of the symmetric traveling-salesman polytope*, October 6, 2026: https://aleckriebel.com/research/exact-semidefinite-tsp/ . Transfers exact matching lower bounds to exact TSP including a two-layer contraction. The present construction supplies Euclidean cost realization, positive shifts, and a polynomial endpoint. We do not claim exact TSP lower bounds or the two-layer matching-to-tour construction as new.
- Braun & Pokutta (2015), IEEE TIT 61(10), 5754–5764: https://doi.org/10.1109/TIT.2015.2465864 ; preprint https://arxiv.org/abs/1403.6710 . Nonnegative rank of shifted matching matrices.
- Rothvoss (2017), https://doi.org/10.1145/3127497 . Exponential LP extension complexity of matching and TSP.
- Lee, Raghavendra & Steurer (2015), https://arxiv.org/abs/1411.6317 . General semidefinite extension complexity lower bounds, including TSP.

Search terms included `perfect matching one-dimensional extension complexity approximation`, `matching line semidefinite shifted approximation`, and `Euclidean traveling salesman approximate semidefinite extension complexity`. No identical statement for the fixed line point set, exponential factors, or three-distance one-unit threshold was identified. The search was not exhaustive, and priority remains unverified.
