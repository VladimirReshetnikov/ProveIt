# Source provenance and dependency map

Retrieved 2026-12-01 using GitHub repository access, with targeted public web searches for related work.

## Source collection inspected

- https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems
  - README.md blob `1b56cea5a1dc3c90508f8aa890bcc51d345ece88` (package inventory, filtered for related topics)
  - RESULTS.md blob `eee7a581f30ecf39418e3da67bc2f03f547b738a` (searched for cube/spectral conversion terms)
- https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems/web
  - README.md blob `985b403abcdc6749a166aefe6a974b19fb85d911` (scope and provenance)
  - `web/openai/README.md` blob `e84ae7fcba24a0c52f416bd52dd1fcea0909170d` (filtered index)
  - [Family 379](https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems/web/openai/theoretical-computer-science/379-euclidean-tensor-geometry-and-its): inspected family overview, related statements in 379.1, 379.2, 379.6 and 379.7, and Lean scope notes. The catalog pins its OpenAI snapshot to `3344da59991ed94f9ba711217b29c1d760badfa6`.

## Primary source

[Euclidean geometry in the asymptotic spectrum of tensors, November 24 edition](https://github.com/openai/math/tree/main/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026). Original LaTeX sources were used instead of PDF extraction. Listed blob IDs identify the inspected edition's source files:

| File | Git blob SHA | Role |
| --- | --- | --- |
| build/intro.tex | `badaa033ae1b8c48848922d57a6ac5d4e6aaebac` | Theorem 1.1, Euclidean prices and mean width |
| build/prices.tex | `408773173318cb2dc09b5d288d021c969b7fed76` | Spectrum, wire dimension scaling, metric quotient, compactness, strict comparison (Lemma 2.2), geodesic convexity |
| build/curvature.tex | `9269654e26f361ff7b130ae3adcc8007db719a04` | `thm:geometry`, `eq:cur-quad`, equality case, rectangle/cube filling |
| build/ew.tex | `d01621a9ee40b50e75f67fb29fc972f6affb6eda` | `thm:flatlaw`, whole-flat normalized mean width |

[Lean source](https://github.com/openai/math/blob/main/lean/OAI/LinearAlgebra/SpectralBooks/SpectralFlatLaw.lean#L98-L104): `SpectralPlacementPrices.flatDiagonalLaw_chart` gives the local chart equality used in the rigidity theorem, with the joint geodesic convexity hypothesis supplied by the compatible extension. No new Lean build was attempted. The main rate bounds require only the Euclidean existence and curvature inputs plus strict comparison. The appendix explains how a tangent limit of the whole-flat law suffices for the entropy lower bound, independently of the stronger local equality.

## Related work consulted at the abstract/index level

- H. Zhou, Asymptotic Spectral Geometry and the Complexity of Tensors, arXiv:2611.38525, https://arxiv.org/abs/2611.38525
- E. Anand, The Asymptotic Rank of the Five-Cycle Tensor, arXiv:2611.36285, https://arxiv.org/abs/2611.36285
- P. Vrana and J. Zuiddam, The asymptotic spectrum of tensors is connected, arXiv:2611.34664, https://arxiv.org/abs/2611.34664
- V. Strassen, The asymptotic spectrum of tensors, J. Reine Angew. Math. 384 (1988), 102–152 (standard theorem; strict form explicitly imported from the primary manuscript).

The review is not exhaustive and does not independently certify the source proofs or the novelty of every conclusion. No source repository was changed.
