# Source and dependency ledger

Inspected on 2026-12-03 through the GitHub connector. The main repository README stated that it collects results that ProveIt has not yet checked or formalized. The user supplied the premise that the catalogued claims may be assumed correct.

## Repository catalog

Repository: https://github.com/VladimirReshetnikov/ProveIt

| Path relative to repository root | Blob SHA observed |
| --- | --- |
| `docs/theorems/README.md` | `9262836e52c706bd959515b942f8ee5b40c441bd` |
| `docs/theorems/RESULTS.md` (opening portion inspected) | `c062880da6e78d6036a9350419e2f96db8e3dc74` |
| `docs/theorems/web/README.md` | `7c6887e3d6f9ab18c41c51a935a7d66ac425dd01` |
| `docs/theorems/web/hexagon_complexity_catalog.tex` (opening portion inspected) | `ae5b0eff3dfa8c66ec0da52249b22a640444242e` |
| `docs/theorems/web/openai/theoretical-computer-science/379-euclidean-tensor-geometry-and-its/379.2-paths-trees-and-grids-separate-valiants.md` | `2a9892c2a96e19ef6355a1b252d84e1f770716a6` |
| `docs/theorems/web/openai/theoretical-computer-science/379-euclidean-tensor-geometry-and-its/379.3-circuit-lower-bounds-for-hamiltonian.md` | `a96dc83692307ec16a3f01b75e42f55440d3d06b` |
| `docs/theorems/packages/theoretical-computer-science/permanent-hardness-expected-determinants-and-exact-inference/spin_hierarchy_research_2026-12-02/paper.tex` (opening portion and main theorem inspected) | `8ee3adb86f1949552033c6aff93046a3cb8acd16` |
| `docs/theorems/packages/theoretical-computer-science/permanent-hardness-expected-determinants-and-exact-inference/maximal_independence_determinant_2026-12-02/README.md` | `830eeb9a6f013370bdeed6b57894a72769952037` |

The README headings and titles were screened for overlap (tensor, circuits, local inference, independence and related categories). The web subdirectory listing and OpenAI family 379 catalog entries were inspected directly. This was not an exhaustive reading of the 377 packages or all web entries.

## Imported results

**Primary premise (O-PER).** OpenAI, *Circuit lower bounds for Hamiltonian cycle and the permanent*, November 24, 2026, `thm:main` in the pinned source:
https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Circuit-lower-bounds-for-Hamiltonian-cycle-and-the-permanent-November-24-2026/build/intro.tex#L22-L32

The catalog states that in characteristic zero, for all sufficiently large m, the degree-m component border circuit size of the permanent is at least exp(c (log m)^2/(log log m)^2), for absolute c>0. This stronger source is used for the main circuit lower bound. Its proof is not independently validated.

**Alternative premise (O-GRID).** OpenAI, *Paths, trees and grids separate Valiant's hierarchy*, November 24, 2026, `thm:main`:
https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Paths-trees-and-grids-separate-Valiants-hierarchy-November-24-2026/build/intro.tex#L40-L63

The catalog states that the n-by-n grid state sum with n labels on each edge requires degree-component border circuit size n^Omega((log n)^(1/12)). This is used for the independent grid transfer only.

**Classical inputs:** L. G. Valiant, *The complexity of computing the permanent*, Theoretical Computer Science 8 (1979), 189–201, https://doi.org/10.1016/0304-3975(79)90044-6 (binary permanent #P-hardness). L. G. Valiant, *Completeness classes in algebra*, STOC 1979, pp. 249–261 (VNP-completeness of permanent over characteristic zero). Standard polynomial identity and semialgebraic dimension facts are used for open-domain exact arithmetic.

## Related literature and overlap

The targeted web search found classical symmetric edge-coloring/Holant models and orthogonal tensor invariance: *The Converse of the Real Orthogonal Holant Theorem*, ICALP 2025, https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ICALP.2025.136 . The present work is not a claim that homogeneous edge-coloring models or tensor gauge invariance are new. The two ProveIt packages listed above give related hardness transfers: one uses varying spin graphs and fields; the other gives maximally incomplete independent signs by a succinct sampler and encodes a determinant expectation. The new proposed strengthening is the explicit fixed-torus, identical fully symmetric local rule restriction, with exact likelihood rather than a determinant statistic and independent nearest-neighbor labels. Global novelty remains unverified.

## Dependency classification

| Paper result | New proof here | External input |
| --- | --- | --- |
| All proper marginals, sharp TV, full support, sampling | Boundary cancellation and Fourier expansion | None |
| Homogeneous symmetric tagging identity | Isotropic Gaussian-integer vectors; locally bijective self-map | None |
| Permanent-grid identity | Simultaneous row/column prefix increments | None |
| VNP membership and affine completeness | Boolean encoding and affine transfer | Classical Valiant completeness |
| Superpolynomial exact/border size | Affine specialization and degree component | O-PER |
| Alternative grid lower bound | Homogeneous tag specialization with larger alphabet | O-GRID |
| One-query rational hardness | Signed radix encoding and decoding | Classical binary permanent #P-hardness |
| FPTAS | Exact transfer matrix plus exponentially small parity | None |

No source PDF needed to be analyzed: source statements were read from the catalog's text files. The generated paper has been compiled and visually rendered. No changes were made to the GitHub repository.
