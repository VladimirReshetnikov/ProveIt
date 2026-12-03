# Source inventory and dependencies

Fetched through the GitHub connector from the `main` branch of [ProveIt](https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems). The survey was targeted; it did not verify every theorem in the catalog. The request stipulated acceptance of the claims.

## Catalogs screened

- `docs/theorems/README.md`, blob `e77f14dca6c525c2247b10dc4cce616b5c4dec78`: inventory of 270 packages and 1,986 result statements.
- `docs/theorems/RESULTS.md`, blob `9915d2a736e36270bca954bebaa4b5a88bdd1bc3`: filtered for Ramsey/combinatorics-related statements.
- `docs/theorems/web/README.md`, blob `7c6887e3d6f9ab18c41c51a935a7d66ac425dd01`: vendor catalog and coverage.
- `docs/theorems/web/hexagon_catalog.tex`, blob `84d8803d9dfe222bf84535cf7d153ce71ee63067`: screened for Ramsey/combinatorics.
- `docs/theorems/web/openai/README.md`, and `docs/theorems/web/openai/combinatorics/README.md`: family index. Read family summaries 170 (off-diagonal Ramsey), 171 (hypercube), 172 (Euclidean), 189 (cycle–clique).

## Imported inputs

1. [Family 172, catalogued statement](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/openai/combinatorics/172-classification-of-finite-euclidean/172.1-a-classification-of-finite-euclidean.md), blob `29433da7d0712d0b2778f70900a8f2b2a465bef7`. Original upstream commit `3344da59991ed94f9ba711217b29c1d760badfa6`; [original manuscript source](https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/A-classification-of-finite-Euclidean-Ramsey-configurations-September-23-2026). All main theorems use the tensor classification. [Lean scope](https://github.com/openai/math/blob/main/lean/docs/172.md) was consulted, not rebuilt.
2. [Sharp Helly number](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/packages/combinatorics/ramsey_helly_research/paper.tex), blob `5a8f3e70386099f800fe30407e3848db71f88b52`. The existence of a minimal non-Ramsey spherical set of size `(d+1)^2` is used **only** to prove sharpness of the row-spanning core bound in every dimension d >= 2. Other deductions are independent of it.

## Related sources (ideas and comparison)

- [Quadratic images and sharp thresholds for Ramsey sets on a circle](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/packages/combinatorics/ramsey-circle/ramsey-circle.tex), blob `1ac9e03de20464d8417aa6b186065cecd4ce0fd0`: biquadratic form, quadratic image construction, moduli and cross-ratios. The manuscript's direct resultant proof rederives the needed particular construction.
- [Three free vertices on algebraic spheres](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/packages/combinatorics/anchored_spherical_ramsey/paper.tex), blob `9833622943f9adc301c0640235db6a92f2a36ddf`: anchored generic obstructions, rigidity and derivation energy.
- [The exact information complexity of Euclidean Ramsey recognition](https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems/packages/combinatorics/ramsey_recognition_research): local descriptive complexity and cross-ratio rigidity.
- [The higher-order obstruction hierarchy](https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems/packages/combinatorics/ramsey_jet_hierarchy): diagonal localization and jets.
- [Ramsey multiplicity from the Sidorenko exponent](https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems/packages/combinatorics/ramsey-multiplicity): considered as an alternative research direction.
- [Strinz, spherical-ramsey](https://github.com/wstrinz/spherical-ramsey), README and FRONTIER: two Möbius groups sufficient, rank problems and frontier. [Möbius invariance](https://github.com/wstrinz/mobius-ramsey) and [two-group archive](https://doi.org/10.5281/zenodo.23407788). The positive two-block direction is prior work.
- [Community summary](https://mathcommunity.github.io/oai-math-revised/papers/A-classification-of-finite-Euclidean-Ramsey-configurations-September-23-2026/): Jones, Strinz, and Guo follow-ups. Guo's reported three-dimensional moduli theorem is not used.

Targeted literature searches did not establish an earlier identical finite-core/extraction or five-anchor classification theorem. This is not an exhaustive priority search. The numerical bounds that are not proved sharp are explicitly identified in the paper. The new proofs have not undergone peer review or Lean formalization.
