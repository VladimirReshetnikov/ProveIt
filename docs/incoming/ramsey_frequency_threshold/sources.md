# Source and prior-art record

Read via GitHub connector, 30 November 2026 (blob SHA values as returned):

| Repository/path | Blob SHA |
|---|---|
| [anthropics/formal-math README](https://github.com/anthropics/formal-math/blob/main/README.md) | `3f0629d9ea71b866bfb52913c78a0309cddea0b1` |
| [openai/math README](https://github.com/openai/math/blob/main/README.md) | `9dc39b832c0b6d9416c18a9c8d396bcda80ce351` |
| [openai/math catalogue](https://github.com/openai/math/blob/main/CONTENTS.md) | `7d4a8770643439016a70f23a4524d0ebacc78900` |
| [AxiomMath/erh-totally-real README](https://github.com/AxiomMath/erh-totally-real/blob/main/README.md) | `45d32957cf2ea12564176713cbfa745dd514d4a5` |
| [Family 172 scope](https://github.com/openai/math/blob/main/lean/docs/172.md) | `66a70def5fdc63c39958196e5bfd3902f7f19dd0` |
| [Tensor criterion comparator](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/EuclideanRamsey.lean) | `6268acd3bf3f2537607064aae93b425aed117b4c` |
| [Nine-point example comparator](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/EuclideanRamseyNine.lean) | `b723673ae577d21f103efe850a4295d3137f2d80` |
| [Five-circle-point comparator](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/EuclideanRamseyCircle.lean) | `182603c4e7f4cf64f3c0113d644ccbeab1fe478f` |
| [Quadratic independence comparator](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/EuclideanRamseyQuadratic.lean) | `7d4abb76107da15f8d61efceca01cb0f83bfab8a` |

The comparator files are statement files, intentionally containing `sorry`. The new argument uses their theorem statement as an assumed result rather than treating a statement file as a verified proof. The public scope note and external registry/verification summaries report formalization of the classification. We have not rebuilt it.

The selected source is [OpenAI, A classification of finite Euclidean Ramsey configurations](https://github.com/openai/math/tree/main/preprints/A-classification-of-finite-Euclidean-Ramsey-configurations-September-23-2026), Theorem 1.1. Two attempted GitHub section source paths were unavailable (404); the exact comparator declaration and scope note were available. A public [HTML rendering](https://wcook04.github.io/plectis-atlas/papers/A-classification-of-finite-Euclidean-Ramsey-configurations-September-23-2026.html) and [library review](https://erdosproblems.ai/wiki/library/discrete_geometry/openai_2026_classification_finite_euclidean_ramsey_configurations) provided independent context for the statement and its published consequences. No further theorem from the other two repositories is required.

## Related results, not claimed new

- [Dömötör Pálvölgyi, A cyclic non-Ramsey heptagon](https://arxiv.org/abs/2609.23327), 20 September 2026. [HTML with appendix](https://arxiv.org/html/2609.23327v1): generic seven-point counterexamples and higher-dimensional generic spherical examples, not one-phase harmonic sample thresholds.
- [Carlos Toledo's dated priority review](https://carlostoledo.co/reports/heptagon.html), 7 November 2026, reports that JD Jones and Will Strinz had previously proved every set of six concyclic points Ramsey. Do not claim that threshold as novel.
- [Will Strinz, The radian nine-gon is Euclidean Ramsey iff e^(i theta) is algebraic](https://aixiv.online/abs/2610.01909), 18 October 2026; [problem index](https://aixiv.online/problems/erdos-174) also records the positive eight-consecutive-point case. Our k=1 consecutive result is prior work, whereas arbitrary sampling indices and the multi-frequency threshold are the intended extension.
- [Will Strinz, Algebraic points on a circle plus at most three arbitrary points are Euclidean Ramsey](https://aixiv.online/abs/2610.01871), 16 October 2026, and [Möbius invariance](https://github.com/wstrinz/mobius-ramsey). The latter also credits earlier results on algebraic spherical sets. The separable idempotent proof of the algebraic case here is included for completeness, not priority.

## Search scope

Targeted public-web searches used the phrases: Euclidean Ramsey circle six seven points; radian nine-gon seven eight; radian integer arbitrary indices; Euclidean Ramsey trigonometric moment curve; harmonic moment curve tensor Ramsey; trigonometric moment curve sumset; Euclidean Ramsey harmonics threshold. These found the above results but no matching general formula L(D). These are not exhaustive searches of all preprints, repositories, unpublished work or foreign-language sources. A priority claim requires further review.
