# Source provenance and scope

## Repository inspected

- [ProveIt theorem README](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/README.md), blob `f9152be469ed56dcd1b6540fb67374524580c4e2`.
- [ProveIt web catalog](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/README.md), blob `985b403abcdc6749a166aefe6a974b19fb85d911`.
- Vendor index pages for Anthropic, OpenAI and AxiomMath; OpenAI convex and metric geometry, combinatorics, theoretical computer science indices; selected statements in families 093, 095, 096; selected arithmetic-equivalence packages. Not every manuscript in the collection was read.
- [Family 095 catalog and manuscript statements](https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems/web/openai/convex-and-metric-geometry/095-hyperbolicity-cones-without).

## Adopted input

OpenAI, *Hyperbolicity Cones Without Semidefinite Lifts*, 5 October 2026, `thm:main`: there exists a real homogeneous hyperbolic polynomial whose closed hyperbolicity cone has no finite semidefinite lift. Pinned at upstream commit `3344da59991ed94f9ba711217b29c1d760badfa6`:

- [Introduction and theorem](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Hyperbolicity-Cones-Without-Semidefinite-Lifts-October-5-2026/build/source/01-introduction.tex), blob `880c8acfea56b6b87fe230b1b4321ee52da64407`.
- [Determinant construction](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Hyperbolicity-Cones-Without-Semidefinite-Lifts-October-5-2026/build/source/02-cone.tex).
- [Lean scope note](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/095.md).

The other two papers in this family are not interchangeable with the adopted input. The 095.2 explicit nonspectrahedral cone has an exact finite semidefinite lift according to 095.3. The no-lift assertion of 095.1 is stronger and is assumed rather than independently verified. The catalog states that the Lean formalization covers the direct-pencil obstruction, not the general no-lift assertion.

## Standard background and targeted novelty search

- Gårding (1959), convexity of hyperbolicity cones and invariance of hyperbolicity direction inside the cone.
- [Gouveia–Parrilo–Thomas, Lifts of Convex Sets and Cone Factorizations](https://optimization-online.org/2011/11/3249/): relation between lifts and slack factorizations.
- Netzer–Sanyal, *Smooth hyperbolicity cones are spectrahedral shadows*, Math. Program. 153 (2015), 213–221.
- [Scheiderer, Spectrahedral Shadows](https://doi.org/10.1137/17M1118981): general nonliftable semialgebraic convex sets.
- [Scheiderer, Smooth hyperbolicity cones are second-order cone representable](https://arxiv.org/abs/2509.17121): Nash-smooth hyperbolicity cones and Nash-smooth positive-curvature compact bodies.

Targeted searches checked combinations of hyperbolicity, near-ball strict convexity, nonliftability, tangent cones and fixed-size Hausdorff closure. No matching construction was identified. This limited search is not a priority certification. The transfer theorem, geometric bounds, dual consequence and finite-witness proofs are stated and proved in the new research note; the adopted input and standard background are separately identified.
