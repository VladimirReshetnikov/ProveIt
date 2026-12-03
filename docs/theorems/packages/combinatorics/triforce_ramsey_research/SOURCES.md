# Source and prior-art record

The GitHub connector was used to inspect the ProveIt `main` theorem catalog, its `web` directory and selected natural-language statements and research packages. These are content blob identifiers reported by the connector, not commit identifiers. The coverage was targeted, not an exhaustive audit of all packages or all upstream proofs.

## Catalog inputs

| Path below `docs/theorems/` | Git blob SHA (where recorded) | Role |
|---|---|---|
| [README.md](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/README.md) | `e77f14dca6c525c2247b10dc4cce616b5c4dec78` | Research-package index |
| [web/README.md](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/README.md) | `7c6887e3d6f9ab18c41c51a935a7d66ac425dd01` | Web source scope |
| [web/openai/README.md](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/openai/README.md) | `e84ae7fcba24a0c52f416bd52dd1fcea0909170d` | Family index |
| [web/openai/combinatorics/README.md](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/openai/combinatorics/README.md) | `2d4475fd5e61db943f918a120538dfcc2da480d4` | Ramsey-related inputs |
| [packages/combinatorics/ramsey-multiplicity/paper.tex](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/packages/combinatorics/ramsey-multiplicity/paper.tex) | `5883d567d71d85031f7ba253f20188e8d33f2a73` | Many-color multiplicity exponent, inspiration |
| [packages/combinatorics/ramsey-multiplicity/examples.tex](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/packages/combinatorics/ramsey-multiplicity/examples.tex) | `783b88744125916ade9eb2db07bd78712fae4bf4` | Expanded simplex application, previous divergent correction, covering construction |
| [packages/combinatorics/ramsey-multiplicity/regularity.tex](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/packages/combinatorics/ramsey-multiplicity/regularity.tex) | `41c5396d6d0b4521db54aa7afb6266be5ba8906b` | Existing regularity extension |
| [packages/combinatorics/sparse_szemeredi_research/main.tex](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/packages/combinatorics/sparse_szemeredi_research/main.tex) | not recorded | Local-density supersaturation and Behrend argument |
| [web/openai/combinatorics/159.../159.1...md](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/openai/combinatorics/159-erdoss-reciprocal-sum-conjecture/159.1-quasipolynomial-bounds-for-arithmetic.md) | `8cfb07dd1573df91eaeec90c3467e89af05ad3de` | Imported quantitative progression-free bound |
| [web/openai/combinatorics/159.../lean.md](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/openai/combinatorics/159-erdoss-reciprocal-sum-conjecture/lean.md) | `e59f720b08039aba6fa8ef62b662bb6e3d62d4d5` | Formalized reciprocal-sum consequence only |

The upstream OpenAI source is pinned in the catalog at commit `3344da59991ed94f9ba711217b29c1d760badfa6`, [family 159 manuscript](https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Quasipolynomial-Bounds-for-Arithmetic-Progressions-September-23-2026) and [Lean scope](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/159.md). The quantitative hypothesis is accepted at manuscript level under the user's premise, not represented as Lean-verified. The result families 161 (Sidorenko), 170 (off-diagonal Ramsey), 171 (hypercube Ramsey), 172 (Euclidean Ramsey), 189 (cycle–clique) and the recent Euclidean Ramsey package summaries were also screened when choosing the direction. The web directory's Hexagon catalog was screened for relevant entries.

## External comparison

- Jacob Fox, Ashwin Sah, Mehtaab Sawhney, David Stoner, Yufei Zhao, *Triforce and corners*, Mathematical Proceedings of the Cambridge Philosophical Society 169 (2020), 209–223. [arXiv:1903.04863](https://arxiv.org/abs/1903.04863), [DOI](https://doi.org/10.1017/S0305004119000173). Provides the leading one-color exponent, divergent correction, and diamond-free construction; these are not claimed as new.
- Jacob Fox, Yufei Zhao, *Removal lemmas and approximate homomorphisms*, Combinatorics, Probability and Computing 31 (2022), 721–736. [arXiv:2104.11626](https://arxiv.org/abs/2104.11626), [DOI](https://doi.org/10.1017/S0963548321000572). Section 3 compares the diamond-free and triangle-removal functions. The manuscript's graph comparison adapts this known method, and is included for a self-contained exponent-preserving proof.

Targeted searches for triforce density, many-color Ramsey multiplicity, diamond-free graphs, the quantitative triangle-removal lemma and related extremal functions identified these close antecedents. They did not establish exhaustive priority. The finite extraction scale and its application to many-color corrections are the principal candidate new results. The affine template computation and quantitative barrier are separate restricted-family applications; they do not settle general triangle removal.
