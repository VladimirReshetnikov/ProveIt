# Optimal observation budgets in weakly disordered tree reconstruction

The complete manuscript is `paper.tex`; compile twice with `pdflatex paper.tex`.

The new result solves environment-dependent observation allocation for the Gamma information law of four-state disordered tree reconstruction. It gives exact constants in all three asymptotic regimes, an exact one-dimensional dual formula, deterministic optimal allocation in the Gaussian limit, the exact critical crossover, the boundary behavior of the optimal policy, and the exact polynomial error law for a fixed budget.

`checks/verify_allocation.py` regenerates the numerical checks and figures; `checks/README.md` explains which finite integrations are checks and which assertions are proved analytically. `source_manifest.json` pins the imported repository interfaces and their Git blob identifiers.

## Source assumptions

All repository inputs are accepted as requested. Pinned ProveIt commit: `54e62a54e3b73b6327180eac349e94d11398c9e8`.

1. `docs/theorems/packages/reconstruction_and_bath_research_2026-12-01/disordered_tree_reconstruction.tex`: Gamma information law, uniform small-signal and posterior-moment estimates.
2. `docs/theorems/packages/four_state_critical_scaling_2026-11-30/05_repetition.tex`: repeated weak symmetric experiment Gaussian limit.
3. The upstream reconstruction family is cataloged in `docs/theorems/web/openai/probability-and-statistical-mechanics/229-exact-three-and-four-state/`.

## Interpretation

The environment is known. The budget is chosen using that environment before any repeated observations are taken. This is not observation-dependent sequential stopping. The repetitions share the hidden root and environment, but their broadcast randomness is independent conditional on both.

The actual-tree theorem takes weak disorder to zero at a fixed error target first, and then lets the error target tend to zero. No joint-limit rate is asserted. The manuscript is a mathematical proof relative to the accepted source interfaces, not a Lean formalization or a certified historical priority claim.
