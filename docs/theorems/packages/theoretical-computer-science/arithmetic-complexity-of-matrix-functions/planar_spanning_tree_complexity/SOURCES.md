# Source ledger and scope

Retrieved using the GitHub connector, 3 December 2026, from `VladimirReshetnikov/ProveIt`, branch `main`. The following blob hashes identify the exact inspected versions. This is a targeted review, not a read-through of every catalogued proof.

| Path (relative to `docs/theorems/`) | Git blob SHA | Use |
| --- | --- | --- |
| `README.md` | `9262836e52c706bd959515b942f8ee5b40c441bd` | Main package index; nearby-result search |
| `web/README.md` | `7c6887e3d6f9ab18c41c51a935a7d66ac425dd01` | Web catalog structure and snapshot |
| `web/openai/theoretical-computer-science/379-euclidean-tensor-geometry-and-its/379.6-the-matrix-multiplication-exponent-is.md` | `03bd503e376165221cec01f6d41f6672a0232268` | Theorem `thm:square` and Corollary `cor:tight`: square multiplication exponent 9/4 over every field, geometric border rank at least m^(9/4) |
| `packages/theoretical-computer-science/arithmetic-complexity-of-matrix-functions/planar_laplacian_complexity_2026-12-02/README.txt` | `684e46476cf7316e1960c2c8a43f1a4cba3f62a5` | Closest package scope |
| same package, `planar_laplacian_complexity.tex` | `000f7fd59a4c4b8dc26e83f5b068087e15314785` | Shifted-Laplacian theorem, nested dissection, comparison with planar dimers |
| same package, `sections/graph.tex` | `6d41105af6252b4e42af17fb4366b8311aec2904` | Explicit disk and double graph |
| same package, `sections/response_proof.tex` | `fe2d6584f2f059d7a3dfc8ac9658c6daa5b5ec4a` | Classical response differential, signed cancellation and circuit lemmas |

Repository root: <https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems>.

Pinned upstream OpenAI snapshot: `3344da59991ed94f9ba711217b29c1d760badfa6`. [Matrix multiplication manuscript](https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-matrix-multiplication-exponent-is-nine-fourths-November-24-2026).

## Classical inputs

- Curtis–Morrow, *Inverse Problems for Electrical Networks* (2000), §2.5, Theorem 4.6 and Corollary 4.7, as identified in the supplied shifted-Laplacian package; and Curtis–Ingerman–Morrow, *Circular planar graphs and resistor networks*, LAA 283 (1998), 115–150. We use the invertibility of the response differential on the standard disk. This is the same classical premise as the catalog package. The proof does not require a fast nonlinear inverse map. <https://doi.org/10.1016/S0024-3795(98)10087-3>
- Alon–Yuster, *Matrix sparsification and nested dissection over arbitrary fields*, JACM 60(4), Article 25 (2013). The proof uses the positive-definite bounded-degree planar nested-dissection case stated in the catalog's shifted-Laplacian package. <https://doi.org/10.1145/2508028.2505989>
- Demaine–Hajiaghayi, *Linearity of grid minors in treewidth with applications through bidimensionality*, Combinatorica 28 (2008), 19–36. <https://doi.org/10.1007/s00493-008-2140-4>. Only needed for the treewidth corollary; the explicit grid theorem has an elementary coordinate proof.
- Weighted matrix-tree identity, reverse differentiation, and the mixed derivative tensor bound are established directly in the manuscript. Border rank is used via its defining closedness.

## Targeted novelty check

The main index and web index were examined. The nearest package is the December 2 planar shifted-Laplacian result. It proves hardness of identity-shifted determinants, rooted forests and local covariances on its disk double. The present zero-mass cofactor degeneration, minor propagation, explicit square-grid embedding and spanning-tree marginal theorem are different statements. The new finite scalar transfer uses unnormalized reverse differentiation and a mixed cubic determinant coefficient, so the factor is 6s rather than 6s+2.

External web search found [Curticapean and Wang (2026), Planar Perfect Matching Counting is as Hard as Determinants](https://arxiv.org/abs/2606.03975), already proving the analogous planar weighted-dimer exponent, including grids. That result is expressly not claimed as new. Search also found [Monotone Complexity of Spanning Tree Polynomial Re-Visited](https://doi.org/10.4230/LIPIcs.ITCS.2022.39), which concerns monotone arithmetic circuits, not the unrestricted real rational model here. A targeted search for planar spanning-tree arithmetic lower bounds did not establish prior publication of the combined graph-minor theorem. This is not an exhaustive novelty certification or claim of historical priority.
