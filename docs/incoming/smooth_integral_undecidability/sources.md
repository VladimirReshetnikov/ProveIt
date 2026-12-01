# Source and verification record

Retrieved through GitHub on November 30, 2026:

* https://github.com/openai/math/blob/main/README.md — blob 9dc39b832c0b6d9416c18a9c8d396bcda80ce351.
* https://github.com/openai/math/blob/main/CONTENTS.md — family 242 summary and other family titles inspected.
* https://github.com/openai/math/tree/main/preprints/Single-fold-Diophantine-representations-September-24-2026 — upstream manuscript directory, referenced in catalogue. Its main theorem is assumed correct as instructed; the manuscript proof was not independently audited here.
* https://github.com/openai/math/blob/main/lean/docs/242.md — blob bd25e975fa489a857799fe63e10890a3de33e9a7. Reports formalization of the main single-fold theorem; at-most-one-solution corollary not separately formalized.
* https://github.com/openai/math/blob/main/lean/ComparatorChallenges/SingleFold.lean — blob 1ca4b4e2c4aabdc4a3a8d45d661502273f4bf919. The challenge file specifies exact existence and uniqueness of the entire natural witness tuple. Its `sorry` is a challenge placeholder, not a proof. No upstream build was executed.
* https://github.com/anthropics/formal-math/blob/main/README.md — blob 3f0629d9ea71b866bfb52913c78a0309cddea0b1.
* https://github.com/AxiomMath/erh-totally-real/blob/main/README.md — blob 45d32957cf2ea12564176713cbfa745dd514d4a5.

Only the single-fold theorem (family 242) is a recent nonclassical mathematical dependency. All other mathematical ingredients in the argument are classical. The last two repositories were examined for candidate results; none of their results is required by the final construction.

## Prior-art search (limited)

Searches for undecidability of integral points on smooth rational affine varieties, local solubility, finite integral-point sets, and single-fold restrictions did not produce a verified identical statement. This is not a systematic priority search. The following related but distinct works appeared:

* Garcia-Fritz, Pasten and Vidaux, *Effectivity for existence of rational points is undecidable*, Journal of Number Theory 276 (2025), 81–97, https://arxiv.org/abs/2311.01958 (rational points with height comparison conditions).
* Alec Kriebel, *Rational-point undecidability for smooth projective varieties over the rational numbers*, October 6, 2026, https://aleckriebel.com/research/rational-point-undecidability/ (rational points on smooth projective geometrically integral varieties; different setting).

The present result is a candidate new transfer theorem combining fixed degree and dimension, smoothness over the integer parameter base, rationality, real contractibility, local integral solubility, finiteness, a known-point switch, and noncomputably bounded cardinality. The exact priority of this combination remains open to literature review.
