# Source provenance

Read on 30 November 2026 using the GitHub connector, with targeted literature searches. These are Git blob identifiers returned for individual files, not commit IDs; URLs point to the named branch and can change over time.

| Source | Git blob SHA | Use |
|---|---|---|
| [OpenAI catalogue](https://github.com/openai/math/blob/main/CONTENTS.md) | `7d4a8770643439016a70f23a4524d0ebacc78900` | Locate families 004 and 242 |
| [OpenAI README](https://github.com/openai/math/blob/main/README.md) | `9dc39b832c0b6d9416c18a9c8d396bcda80ce351` | Verification-status caveats |
| [H10(Q) introduction, Oct 6](https://github.com/openai/math/blob/main/preprints/Hilberts-tenth-problem-over-the-rational-numbers-October-6-2026/build/sections/01-introduction.tex) | `693a8ab0c2c42e664b50992e6cf605177125a7ad` | Main undecidability claim and proof outline |
| [H10(Q) Section 7](https://github.com/openai/math/blob/main/preprints/Hilberts-tenth-problem-over-the-rational-numbers-October-6-2026/build/sections/07-consequences.tex) | `457cbe90ef58f2f324f334a9b7f2906e5eb8938f` | Turing degree 0', quartic normal form; no many-one completeness claim |
| [Single-fold scope](https://github.com/openai/math/blob/main/lean/docs/242.md) | `bd25e975fa489a857799fe63e10890a3de33e9a7` | Scope of reported Lean formalization |
| [SingleFold comparator challenge](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/SingleFold.lean) | `1ca4b4e2c4aabdc4a3a8d45d661502273f4bf919` | Exact statement: entire natural witness tuple unique; challenge itself contains a placeholder by design |
| [Anthropic README](https://github.com/anthropics/formal-math/blob/main/README.md) | `3f0629d9ea71b866bfb52913c78a0309cddea0b1` | Surveyed; no essential dependency for the chosen result |
| [AxiomMath README](https://github.com/AxiomMath/erh-totally-real/blob/main/README.md) | `45d32957cf2ea12564176713cbfa745dd514d4a5` | Surveyed; no essential dependency |
| [AxiomMath main.lean](https://github.com/AxiomMath/erh-totally-real/blob/main/main.lean) | `1c51bd49311f6a23690c9d8a4d2de4bff6c333cc` | Scope of its zero-free statements and literature axioms; not used |

Other sources:

- [Bhargava–Burungale, arXiv:2611.16130v2](https://arxiv.org/abs/2611.16130v2), November 19, 2026. Announcement of a fixed existential polynomial definition of integers inside rationals. Used solely for the optional stronger fixed-dimensional rational result; not independently audited.
- [Poonen, JEMS 2009](https://doi.org/10.4171/JEMS/159). Classical transfer to general smooth projective geometrically integral varieties. The present construction is affine and point preserving, with additional degree/local/topological restrictions.
- [Kriebel, October 6, 2026](https://aleckriebel.com/research/rational-point-undecidability/). Concurrent application to the general smooth projective promise, with separate arithmetic repairs; not relied upon in the proof here.
- Classical inputs: Lagrange's four-square theorem; DPRM; basic algebraic geometry (Jacobian criterion, Nullstellensatz, Gröbner-basis algorithm, Bézout inequality). The rank-zero elliptic point lemma used in the paper has a self-contained elementary descent proof.

The external preprints are not reproduced in the archive. No claim of exhaustive priority search or independent verification of these recent results is made.
