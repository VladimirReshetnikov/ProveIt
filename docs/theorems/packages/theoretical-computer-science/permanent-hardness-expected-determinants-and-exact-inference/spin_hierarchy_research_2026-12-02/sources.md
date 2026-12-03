# Source/dependency audit

Read through the GitHub connector on December 2, 2026. The catalog treats these upstream results as claims not independently checked; the requested research premise accepts them.

| File under `docs/theorems/` | Observed Git blob SHA | Use |
|---|---|---|
| `README.md` | `123c68ad4a35b49324b9fd1e2d44631d88462370` | Index of 237 packages, status notes and related work |
| `RESULTS.md` | `031cc33288f14c04d85fedf0cd7207404f152bff` | Existing weighted counting, hard-core and tensor-contraction results |
| `web/README.md` | `7c6887e3d6f9ab18c41c51a935a7d66ac425dd01` | Vendor organization and scope |
| `web/hexagon_complexity_catalog.tex` | `ae5b0eff3dfa8c66ec0da52249b22a640444242e` | Broad complexity screen, 30 principal entries |
| `web/openai/theoretical-computer-science/379-euclidean-tensor-geometry-and-its/379.2-paths-trees-and-grids-separate-valiants.md` | `2a9892c2a96e19ef6355a1b252d84e1f770716a6` | Sole nonclassical input to the three lower bounds |
| `web/anthropic/theoretical-computer-science/k-cnf-counting-and-eth/statements.md` | `5c346ed84c9aad974741786ddb47d6bb79bf68f1` | AF-E01, indirect input to exact bit-time upper bound |

Original source pinned by the vendor catalog: https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Paths-trees-and-grids-separate-Valiants-hierarchy-November-24-2026

## Dependency boundaries

- Compiler, characteristic-free integral identities, width bounds, soft-interaction reduction, positive pinning, large-girth variants: proved in this manuscript.
- Hierarchy lower bounds: use only the three degree-component border lower bounds in the cited family 379.2, transferred to ordinary border models; no need for family 379.6 or AF-V01.
- FPTAS: elementary deletion-ratio recursion, independent of any catalogued breakthrough.
- Exact numerical bit-time comparison: application of `weighted_counting_transfer` from the local catalog, conditional on AF-E01.
- Related `logarithmic_girth_hardcore_circuits`, `planar_boundary_complexity`, and `subcubic_tensor_complexity_2026-12-02` were compared in the manuscript. The first two already provide hard-core circuit hardness (some stronger circuit lower bounds/topology); our novelty candidate is the preservation of both lower-level upper classes and realization in one fixed weak positive interaction, including explicit positive rational pinning. Not an exhaustive novelty survey.

## Limitations

No proof of P != NP, no arithmetic-to-bit lower-bound transfer, no numerical approximation lower bound, no independent replay of upstream formalizations. The positive-pinned construction uses disjoint interpolation copies; connectedness and planarity are not claimed for it. The fully variable large-girth version does not automatically give the same girth exponent after pinning. Tests are finite, not formal verification. No repository changes were made.
