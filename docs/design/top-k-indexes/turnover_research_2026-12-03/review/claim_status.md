# Claim status and evidence map

This map refers to labels in `paper/turnover.tex`, the accompanying implementation, and recorded validation. “Proved” means a mathematical argument in this paper, independently reviewed within the stated scope; it does not mean Lean/Rocq formalization.

| Claim | Proof location | Implementation and evidence | Status / scope |
|---|---|---|---|
| Exact selected membership after a transaction; exactly d final exchanges | `lem:exchange`, `thm:main` | `Version.transaction`; independent materialized sorting oracle, including cancelling batches | Proved and implemented. Default repair only; fixed universe and fixed k. |
| Worst-case O(1+(b+d) log(n+2)) work and fresh storage | `lem:avl`, `thm:main` | Immutable AVL nodes, cached extrema, positive-affine tags; branch and structural invariant tests | Arithmetic/comparison operation bound, not a bit-complexity claim. |
| Constant-time common affine action and selected-root/fork access | Construction and operation table | `AllAffine`, `selected_handle`, `fork`; global actions allocate at most two tree nodes | Positive slope required. Explicit output enumeration remains output-sized. |
| Deterministic O(n log n) initialization | Construction | Comparison-only builder; adjacent duplicate checks; 129 adversarial same-hash keys | Implemented without hash tables or sets in the builder. |
| O(1+b log(n+2)+min(d log(n+2),n)) dense-safe variant | `thm:dense` | Saved pre-repair roots, key merge, BFPRT, balanced rebuild; rational and exact-clock fallback tests | Proved and implemented as opt-in. Provisional swaps are not the returned change list. |
| Successive PPS without replacement at each specified weight version | `prop:law` | Shared exponential-clock module; small-law empirical checks | Exact mathematical law assumes independent ideal bits and weights independent of the clocks. Versions are coupled. |
| Minimum expected replacement cost for one uniformly rescaled group | `lem:nesting`, `thm:optimal`, `cor:costs` | Rank maintenance preserves common clocks; group monotonicity tests | Proved special case, including nonnegative item costs. Not arbitrary-update optimality or a new general overlap principle. |
| Finite total turnover along a monotone same-group sweep | `thm:sweep` | Repeated group-scaling interface | Proved telescoping bound; fixed group, universe, and capacity. |
| Expected drift at most min(n-k, k(1-1/rho)) | `thm:drift` | Application of the same score engine | Proved via independent leave-one-out thresholds. Not guaranteed for sample-adaptive weights. |
| Exact comparisons of rationally scaled exponential clocks | `prop:exact` | Dyadic interval powers; same-tape equality; near-equality and pending-tag tests | Almost-sure termination with ideal fair bits. No worst-case precision, entropy, or bit-time bound. |

## Validation and limitations

The final combined run contains **23 passing test methods**. Core coverage includes 3,240 exhaustive transactions, 2,500 randomized branching transactions, 7,490 historical-snapshot checks, and forced dense repairs. The structural experiment contains **28 oracle-checked cases** through n=32,768. See `results/combined_tests.log`, `test_summary.json`, `operation_counts.csv`, and `experiment_summary.json`.

These are finite checks, not substitutes for asymptotic proofs or evidence of universal speed superiority. Counters exclude initialization and later diagnostic enumeration. Comparators are explicitly named eager updates and full rebuilding; no wall-clock speedup is asserted.

Ordinary Fraction computations are arithmetically exact, but their bit lengths can grow. Lazy-clock comparisons are exact under their model, while seeded pseudorandom experiments do not certify true randomness. `approximate_sampling_demo.py` is separately labeled and does not support exact-distribution claims.

Independent source and mathematical reviews found no unresolved defect within their recorded scope. Historical novelty remains **uncertified**; see `SOURCES.md` and the paper's related-work discussion.

