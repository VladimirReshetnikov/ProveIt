# Source review and provenance

Retrieved via GitHub connector from VladimirReshetnikov/ProveIt, branch main, 2 December 2026. Both requested directories were explicitly enumerated. The following Git blob identifiers identify the observed versions of the relevant text sources; this is not a full repository audit.

| File under `docs/theorems/` | Git blob ID | Use |
|---|---|---|
| `README.md` | `383fb84b722c9f7e72cb7bb46520b70d803d9509` | Package index; theoretical CS and probability categories |
| `web/README.md` | `7c6887e3d6f9ab18c41c51a935a7d66ac425dd01` | Vendor layout and pinned snapshots |
| `web/hexagon_complexity_catalog.tex` | `ae5b0eff3dfa8c66ec0da52249b22a640444242e` | Complexity headings |
| `web/anthropic/theoretical-computer-science/arithmetic-circuit-lower-bounds/statements.md` | `9fe17b4108f523032e234f928483f233a8d5b1f3` | AF-V01, AF-V05; sole recent theorem assumed |
| `packages/probability-and-statistical-mechanics/gaussian_parity_research_2026-12-02/README.md` | `37187ea742bc3dfba03643642358b7a6714521b8` | Closest precedent |
| `packages/probability-and-statistical-mechanics/gaussian_parity_research_2026-12-02/gaussian_parity.tex` | `c80cbdda3aa45396b788314fe7add0ab7d0a07e5` | Reviewed section on graph series and smooth-circuit lower bounds, including explicit exclusion of one orthant after the permanent-jet proof |

Also inspected the OpenAI and Anthropic theoretical-computer-science web indexes; examined related Gaussian inference and observation package listings and the Anthropic k-CNF-counting statements. The parity manuscript is inspiration rather than an invoked lemma: the new proof derives its own Hermite diagram formula.

Upstream source pin according to the web catalog: https://github.com/anthropics/formal-math/tree/487d55985d80f85f6b749248c513ec43eae38336 . The correctness of AF-V05 is assumed at the user's request; no independent Lean build of that result is represented.

## Targeted literature screening

Searches included combinations of Gaussian orthant probability, permanent, complexity, exact computation, #P-hardness, simplicial cone solid angle, and Price's theorem. Among relevant retrieved sources:

- Felix Voigtlaender, *A General Version of Price's Theorem*, J. Theoret. Probab. 34 (2021), 1474–1485: https://doi.org/10.1007/s10959-020-01017-w . Classical covariance differentiation context.
- V. Hajivassiliou, D. McFadden, P. Ruud, *Simulation of Multivariate Normal Orthant Probabilities: Theoretical and Computational Results*, Cowles discussion paper (1992): https://cowles.yale.edu/node/140562 . Numerical integration context.
- Philipp Schange, *Solid-angle formulas for simplicial cones and random shifted sections of polytopes*, arXiv:2610.28084 (2026): https://arxiv.org/abs/2610.28084 . Abstract only; related geometric formulas, not a complexity premise.
- Valiant's classical binary-permanent #P-completeness theorem (1979) is the standard premise of the bit-hardness corollary.

No exact prior match to the proposed common-factor permanent filter or explicit two-scale decoder was found in this targeted review. This does not establish historical priority. No repository write occurred.
