# Proof and verification status

## Dependency boundary

| Item | Status |
| --- | --- |
| ProveIt claims used in the research | Accepted as correct, as the user requested. |
| New Clifford-current theorems | Complete proofs in `clifford_currents/paper.tex`; self-contained apart from standard Fourier, Hilbert-space, convexity, and matrix facts. |
| Gamma law, uniform small-signal bounds, posterior fourth-moment bound, positive likelihood floor, and repeated-experiment Gaussian limit | Imported interfaces stated explicitly in Section 2 of `disorder_allocation/paper.tex`, with pinned source references. |
| New observation-allocation theorems | Complete proofs relative to those interfaces, including uniform experiment approximation and passage through the optimization. |
| Numerical scripts | Reproducible finite consistency checks and figure generation. They do not certify infinite limits or historical priority. |
| Formal verification | No Lean or other proof-assistant completion is claimed. |
| Novelty | Proposed relative to the inspected collection and bounded primary-source searches; worldwide historical priority remains provisional. |

## Mathematical review

An independent AI-assisted review checked the following potential failure
points in the matrix-current paper:

- Translation averaging preserves every prescribed constant matrix field
  and the energy, so Fourier reduction does not narrow the admissible class.
- The scalar shell projection has the correct capacities and moments.
- The converse shell construction restores every matrix equation, not only
  a trace contraction.
- Tightness of the second moment preserves both mass and the first moment.
- A strict three-node exchange proves interior saturation and finite support.
- The quadratic reduced cost gives a dual certificate on the whole infinite
  lattice, including untested nodes.
- Anisotropic mixtures, the trace-absolute commutator factor, and coefficient
  sharpness have consistent torus and particle-number normalization.
- The dilute equality classification retains full matrix feasibility and
  is explicitly restricted to Fourier-diagonal states.

The allocation paper was independently checked for:

- Strong duality without assuming convexity of the Gaussian error curve.
- Deterministic attainment using the continuous amplitude law and the
  countable nondifferentiability set of a concave envelope.
- All three sharp leading constants and the exact fixed-budget Mellin constant.
- The critical-window scaling, including localization of the dual multiplier
  and uniformity on compact crossover-parameter sets.
- Uniform approximation over environments and all repetition budgets.
- Continuity of the optimization under weak convergence without inverse-moment
  uniform integrability.
- Full-environment policies, conditional randomization, and integer rounding.
- The required order of limits and the distinction between a mean-error
  target and a target imposed separately in every environment.

No material mathematical gap remained after these reviews. The review is
AI-assisted mathematical scrutiny, not external peer review.

## Recorded finite checks

### Clifford currents

`clifford_currents/checks/results.json` records PASS with:

- 139 exact Clifford anticommutator/trace pairs;
- 45 exact complete lattice-shell checks, containing 1,012 nonzero points;
- 6 exact axis-extremizer and curvature cases;
- 72 independent linear-program comparisons with full matrix reconstruction;
- maximum independent energy discrepancy about `8.53e-14`;
- maximum primal-dual discrepancy about `1.28e-13`;
- maximum matrix-constraint or energy residual about `3.98e-13`.

Exact symbolic/integer checks are identified separately from floating-point
linear programming in the script and report.

### Observation allocation

`disorder_allocation/checks/numerical_results.json` records successful checks,
including:

- relative discrepancy of 160- and 240-point Gaussian quadrature about `9.60e-15`;
- integrated dual-identity residual about `3.45e-8`;
- relative discrepancy between two Mellin integrations about `6.64e-8`;
- critical-window target log-error residual about `1.83e-11`.

The code scans and refines candidate scalar minima and compares independent
grids. It is not interval-arithmetic certification of global optimization.
The numerical experiment is the limiting Gaussian/Gamma model, not a simulation
of finite-disorder trees. Slow convergence in logarithmic regimes is visible
in the figures and is not hidden by fitting the theoretical constants.

## Delivery checks

Both PDFs were compiled with resolved references and no overfull boxes. Every
page was rendered and visually inspected. The ZIP includes LaTeX sources,
PDFs, figures, scripts, numerical reports, source manifests, build instructions,
and a SHA-256 file manifest. TeX build intermediates and unrelated research
downloads are excluded.

