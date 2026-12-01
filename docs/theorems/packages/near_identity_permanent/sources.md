# Provenance and novelty audit

The following source files were accessed via the GitHub connector on 2026-12-01. Blob SHAs identify the retrieved text, not repository commit SHAs.

| Source | Git blob SHA | Use |
|---|---|---|
| [OpenAI main theorem and border model](https://github.com/openai/math/blob/main/preprints/Circuit-lower-bounds-for-Hamiltonian-cycle-and-the-permanent-November-24-2026/build/intro.tex) | `aaa49120b69783ddff944ded9fffe7cd30ec64d2` | Imported theorem (unrestricted degree-component border lower bound). |
| [OpenAI border proof](https://github.com/openai/math/blob/main/preprints/Circuit-lower-bounds-for-Hamiltonian-cycle-and-the-permanent-November-24-2026/build/border.tex) | `d60b19b03e063a38579209281d02186cd0053837` | Confirmed scope, sparse support and characteristics. |
| [Anthropic statement](https://github.com/anthropics/formal-math/blob/main/vp-vnp/Statement.lean) | `e64db90a929defe35d5b76d6eaa9bc0c87843ad3` | Distinct weaker bound, Laurent-series model; alternative input. |
| [Anthropic challenge](https://github.com/anthropics/formal-math/blob/main/vp-vnp/Challenge.lean) | `4bdf5196eb3660e259f858954f2d4e6c89ce1adb` | Compared theorem names. |
| [OpenAI README](https://github.com/openai/math/blob/main/README.md) | `9dc39b832c0b6d9416c18a9c8d396bcda80ce351` | Survey and verification status. |
| [Anthropic README](https://github.com/anthropics/formal-math/blob/main/README.md) | `3f0629d9ea71b866bfb52913c78a0309cddea0b1` | Survey. |
| [AxiomMath README](https://github.com/AxiomMath/erh-totally-real/blob/main/README.md) | `45d32957cf2ea12564176713cbfa745dd514d4a5` | Survey only; not used in proof. |

[ProveIt/docs/incoming](https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/incoming): directory listing was retrieved; central directories of selected ZIPs were inspected, including checkerboard-permanent, pit-from-permanent-hardness, schur_photon_complexity, logarithmic_girth_hardcore_circuits, geometric_sdp_lower_bounds, and recent research collections. The README, prior-art audit, and beginning of the TeX source of `robust_arithmetic_lower_bounds.tex` in [numerical_hardness_and_spin_currents_2026-12-01.zip](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/incoming/numerical_hardness_and_spin_currents_2026-12-01.zip) were decompressed and read. Its result is about arbitrary-precision numerical anti-concentration on full-dimensional cubes, not this constrained slice with explicit precision. Most other ZIP contents were not read in full. The survey is not exhaustive.

Public literature searches included combinations of: permanent, #P-hard, positive definite, symmetric, doubly stochastic, constant/fixed diagonal, diagonally dominant, near identity, circuit complexity. Close precedents include:

- Valiant, *The complexity of computing the permanent* (1979), DOI 10.1016/0304-3975(79)90044-6.
- Barvinok, *Computing permanents of complex diagonally dominant matrices and tensors*, arXiv:1801.04191. Quasipolynomial relative approximation, compatible with this note.
- *Inapproximability of Positive Semidefinite Permanents and Quantum State Tomography*, DOI 10.1007/s00453-023-01169-1. PSD permanent hardness is known; no priority claim for PSD hardness alone.
- Jerrum, Sinclair and Vigoda, *A polynomial-time approximation algorithm for the permanent of a matrix with nonnegative entries* (2004). Compatible with this note.

No exact matching statement of the combined four-vertex balancing construction, fixed-diagonal positive stochastic near-identity promise, degree-component border exponent, and explicit precision reduction was located in this bounded search. This is not evidence sufficient to certify historical novelty, and no named longstanding conjecture is claimed solved. The source lower bound is accepted per the requested premise, not independently rebuilt. The mathematical transfer is supplied in full; the bit-complexity reduction uses the classical #P-completeness of the 0-1 permanent. No Lean checker was run for the new proof.
