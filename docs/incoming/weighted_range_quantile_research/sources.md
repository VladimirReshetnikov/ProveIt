# Source provenance and scope

Accessed December 1, 2026 through the GitHub connector, with a targeted public literature search. Blob SHA identifiers below describe the retrieved files, not an independently verified Lean build.

## Imported mathematical premise

- OpenAI, `lean/docs/379.md`, blob `b1a856319056d10c922672e8dda0bb924355aaa4`: https://github.com/openai/math/blob/main/lean/docs/379.md . Family 379 includes the paper *The matrix multiplication exponent is nine fourths*. The premise used is its rectangular exponent upper bound over the rationals.
- OpenAI, `lean/ComparatorChallenges/MatrixExponent.lean`, blob `3dad39587df3a08b3904bf258eae27b863553e4b`: https://github.com/openai/math/blob/main/lean/ComparatorChallenges/MatrixExponent.lean . In particular, the definitions `FormalAdmissibleExponent`, `formalOmega` and the declaration `rectangular_exponent`. This is a comparator challenge statement file, not a proof file; the statements are assumed as instructed by the user. No independent compilation or formal proof audit was performed.
- The manuscript uses the upper bound only. The earlier Uznański upper bound for the symmetric rectangular case yields the same function by homogeneity; see https://arxiv.org/abs/2610.10494 .

## Other repositories surveyed

- https://github.com/openai/math , README blob `9dc39b832c0b6d9416c18a9c8d396bcda80ce351`; repository catalogue and relevant theorem documentation inspected.
- https://github.com/anthropics/formal-math , README blob `3f0629d9ea71b866bfb52913c78a0309cddea0b1`; `eth/MainResults.lean` blob `1c62a550fa1e4cbec65bb7112f92ad67589afddc`; `3sum-apsp/README.md` blob `577dd1bcddc310471920a4c51205a975628cb7be`. The initial alternative route through bounded-width SAT counting was not pursued, since existing related extensions were found.
- https://github.com/AxiomMath/erh-totally-real , README blob `45d32957cf2ea12564176713cbfa745dd514d4a5`; surveyed for possible number-theoretic algorithmic inputs; not used as a premise.
- https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/incoming , directory listing inspected. The binary ZIP archives were not exhaustively read or compared with the resulting paper.

## Related work checked

- Duan and Pettie (2009), https://doi.org/10.1137/1.9781611973068.43 : classical max-min matrix product in O(n^((3+omega)/2)) time. The new work does not claim an improvement for ordinary max-min extrema under the same multiplication bound.
- Vassilevska, Williams and Yuster (2009), https://doi.org/10.4086/toc.2009.v005a009 : earlier truly subcubic bottleneck product algorithms.
- Kopelowitz and Vassilevska Williams (2020), https://doi.org/10.4230/LIPIcs.ICALP.2020.74 : related set-intersection data structure work.
- Uznański (2026), https://arxiv.org/abs/2610.10494 : earlier symmetric rectangular upper bounds extending OpenAI's work. The same needed exponent follows from the bound at aspect ratio 1/x by rescaling.

No exhaustive novelty/priority search, no claim that all four repositories are needed, no claim that the assumed source results were independently verified here. The independent-filter and post-preprocessing quantile tradeoffs are new derivations in this note; whether they are previously unpublished requires further review.
