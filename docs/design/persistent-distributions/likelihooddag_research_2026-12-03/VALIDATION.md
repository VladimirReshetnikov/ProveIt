# Validation record

Observed outputs: `results/test_log.txt`, `results/verification.json`, and `results/experiment_summary.json`. Regenerate with `python3 scripts/verify.py` and `python3 scripts/run_experiments.py`.

## Mathematical review

The paper proves canonicity, persistent edit bounds, normalized-state semantics, forward-flow aggregation, spectrum sufficiency, threshold mass, backward lifting, coordinate sampling, the semantic frontier bound, and the repeated-pattern separation.

A separate read-only review checked the derivations and implementation. No substantive mathematical error was found. This is not formal proof-assistant certification or external peer review.

## Exact checks

The gate passed **15 test methods** on Python 3.12.16, with zero failures and errors.

- **289 exhaustive pairs:** all nonzero 2-coordinate arrays over {0,1,2} and 4-coordinate arrays over {0,1}, at four thresholds.
- **Exact probability laws:** small terminal/reverse-path/suffix laws are compared coordinate by coordinate with independent dense rational computations.
- **Real sampler execution:** `test_execution_law.py` replaces only random primitive choices and exhaustively branches the actual `sample()` control flow. It checks the binary selector and alias decisions.
- **Persistence:** 160 edits branch from retained historical roots, all checked against independent dense arrays.
- **Independent construction:** separately rebuilt proportional arrays share cores and compile to one state.
- **Relative parameters:** equal core pairs reached at different posterior values remain distinct.
- **Reverse merging:** parallel labelled edges, unequal prefix flows, indegree above two, and exact alias laws.
- **Boundary conditions:** height zero, zero coordinates, zero residual, zero Q mass, threshold ties, and invalid inputs.
- **Tiny residual:** mass `1/(3*10**40)` still uses the same coordinate-path depth.
- **Huge compressed inputs:** `2**36` in unit tests and up to `2**60` in experiments, without dense expansion.
- **Additional audit:** 80 rational pairs at 1,027 likelihood-breakpoint/interior thresholds, including 943 positive residual laws.

No numerical tolerance accepts probability-law correctness. Seeded random checks supplement exact checks.

## Structural experiments

Twelve repeated-pattern instances verify graph sizes. Unshared traversals are explicitly run through `n=4096`; larger comparator counts are analytic.

Six unrelated fixtures expose the worst case: at `n=4096`, `S=8191`, `E=8190`, `T=4096`.

Five independent proportional builds compile to one state. Seven sparse-edit checkpoints compare states with unshared frontier counts. Sixty-one rational thresholds reproduce the alternating example's complete curve.

These are operation-count demonstrations and exact checks, not production speed benchmarks.

## Document and package

The PDF is compiled from the delivered source, exact tables, and vector figures. Its final layout is rendered and visually inspected. The archive excludes interpreter and transient TeX caches.

