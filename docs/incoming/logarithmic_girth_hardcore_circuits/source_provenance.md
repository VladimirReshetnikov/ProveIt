# Source provenance

Repository files inspected through GitHub on November 30, 2026 (default branch main). The SHA values below are **Git blob SHA-1s**, not commit hashes. We take the stated theorems as correct by the requested premise; the new proof does not independently replay their Lean kernels or audit their source proofs.

| Repository / path | Blob SHA | Role |
|---|---|---|
| [anthropics/formal-math README](https://github.com/anthropics/formal-math/blob/main/README.md) | `3f0629d9ea71b866bfb52913c78a0309cddea0b1` | Project catalogue |
| [eth/Challenge.lean](https://github.com/anthropics/formal-math/blob/main/eth/Challenge.lean) | `6297ab1398884550253bdd1475704729d02ce89b` | Stated counting-SAT time bound (challenge statements, not proof bodies) |
| [eth/README.md](https://github.com/anthropics/formal-math/blob/main/eth/README.md) | `0b3dcf4a858ff802b3275fc5999ffb134c74de60` | Verification scope |
| [vp-vnp/Statement.lean](https://github.com/anthropics/formal-math/blob/main/vp-vnp/Statement.lean) | `e64db90a929defe35d5b76d6eaa9bc0c87843ad3` | Precise circuit and formal border definitions; weaker quantitative fallback |
| [vp-vnp/README.md](https://github.com/anthropics/formal-math/blob/main/vp-vnp/README.md) | `20bb96a82948c9e04ebba09a7b3ee46929cbda8b` | Verification scope |
| [openai/math README](https://github.com/openai/math/blob/main/README.md) | `9dc39b832c0b6d9416c18a9c8d396bcda80ce351` | Repository overview |
| [CONTENTS.md](https://github.com/openai/math/blob/main/CONTENTS.md) | `7d4a8770643439016a70f23a4524d0ebacc78900` | Catalogue; family 378 |
| [Hamiltonian-cycle lower bound, intro.tex](https://github.com/openai/math/blob/main/preprints/Circuit-lower-bounds-for-Hamiltonian-cycle-and-the-permanent-November-24-2026/build/intro.tex) | `aaa49120b69783ddff944ded9fffe7cd30ec64d2` | Strong lower bound and degree-component Zariski-closure definition (first 160 lines inspected) |
| [Hamiltonian-cycle lower bound, main.tex](https://github.com/openai/math/blob/main/preprints/Circuit-lower-bounds-for-Hamiltonian-cycle-and-the-permanent-November-24-2026/build/main.tex) | `e5490251a3952297bd10f087e9b2a3cd21b95446` | Abstract and manuscript structure |
| [Hamiltonian-cycle lower bound, README](https://github.com/openai/math/blob/main/preprints/Circuit-lower-bounds-for-Hamiltonian-cycle-and-the-permanent-November-24-2026/README.md) | `a976c1c31cd7835493776fdc91e6a9b9cf07eb32` | Status and citation |
| [lean/docs/378.md](https://github.com/openai/math/blob/main/lean/docs/378.md) | `223bbe187394bffca8a2c7ba1656538bfba26e3b` | Sparse counting time and polynomial-space scope |
| [lean/docs/379.md](https://github.com/openai/math/blob/main/lean/docs/379.md) | `b1a856319056d10c922672e8dda0bb924355aaa4` | Distinguishes claimed sharper manuscript lower bound from formal exact theorem |
| [AxiomMath/erh-totally-real README](https://github.com/AxiomMath/erh-totally-real/blob/main/README.md) | `45d32957cf2ea12564176713cbfa745dd514d4a5` | Inspected; not needed for this theorem |

## Related prior work

- I. Briquel and P. Koiran, *A dichotomy theorem for polynomial evaluation*, MFCS 2009 ([author copy](https://perso.ens-lyon.fr/pascal.koiran/Publis/mfcs09.dichotomy_theorem.pdf)). Weighted graph/constraint counting and algebraic completeness reductions are precedents for signed local gadgets.
- S. P. Vadhan, *The complexity of counting in sparse, regular, and planar graphs*, SIAM J. Comput. 31 (2001), 398–427 ([DOI](https://doi.org/10.1137/S0097539797321602)). Prior restricted counting hardness via interpolation, distinct from the present integral p-projection and algebraic circuit claim.
- D. Weitz, *Counting independent sets up to the tree threshold*, STOC 2006 ([DOI](https://doi.org/10.1145/1132516.1132538)). Prior correlation-decay approximation; the positive-box approximation is not claimed as a new FPTAS result.

Focused public literature searches did not establish a previous instance of the exact joint logarithmic-girth, cubic, bipartite, all-characteristics formal-border lower bound with the same evaluation guarantees. This does not prove priority; the report is a candidate extension and does not claim to resolve an independently named open conjecture.
