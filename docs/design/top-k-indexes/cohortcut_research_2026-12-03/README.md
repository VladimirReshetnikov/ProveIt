# CohortCut

**Persistent top-k maintenance after bulk reweighting.**

Prepared for Vladimir Reshetnikov, December 3, 2026.

The complete paper and LaTeX source are `paper/cohortcut.pdf` and
`paper/cohortcut.tex`. This package includes an exact implementation,
independent verification, raw structural counts, figures, and rebuild tools.

## Result

A fixed ordered universe has `n >= 1` record IDs. A version stores scores and the
selected `k` smallest `(score, ID)` pairs. An interval accepts
`score <- a*score+b`, where `a>0`. A batch applies its actions in order and
returns a new immutable version and exactly the entering and leaving IDs.

For `q` interval actions causing `K` final replacements, the delivered core
takes **O(1 + (q+K) log(n+1))** worst-case structural work and new nodes.
It performs exactly `K` exchanges. This is a per-call guarantee under arbitrary
branching, including repeated edits of the same old version. Intermediate
membership churn inside an atomic batch is neither computed nor charged.
A whole-universe affine action and a fork cost O(1).

The paper also proves a stronger construction:

    O(1 + q log(n+1) + K log(1+n/K)),

where the recourse term is zero for `K=0`. It uses the established exact-set
linear-time binary-heap selection theorem.
**That heap-selection backend is fully specified and proved in the paper,
but is not implemented in the Python core.** Its dense executable
specifications deliberately use sorting and claim only functional correctness.

## Sampling consequence

For positive weights `w_i`, retain independent ideal Exp(1) clocks `E_i` and
use priorities `E_i/w_i`.
The selected set has the successive probability-proportional-to-weight
without-replacement law (the unordered Plackett-Luce prefix).

For one common-factor cohort reweight, this shared-clock coupling minimizes
the expected replacement count among all couplings with the prescribed
sample laws. It also minimizes every fixed nonnegative weighted membership
change cost, and attains the per-edge lower bounds simultaneously on a
specified branching scenario tree whose edges are such cohort updates.

For multiplier `c>0` the paper proves the conservative bound

    E[K] <= min(k, n-k, cohort_size, n-cohort_size, k*abs(c-1)/(c+1)).

For example, a 1% cohort increase replaces fewer than 49.752 members in
expectation in a 10,000-item sample, under the stated ideal model. This is
an analytic bound, not an empirical timing result.

### Scope

- Weight scenarios and the version whose sampling law is asserted must be
  independent of the retained clocks. Sample-dependent choices can bias the
  conditional sampling law. Deterministic top-k correctness allows adaptive edits.
- General multi-factor batches retain correct fixed-scenario marginals and
  change-sensitive maintenance, but need not minimize expected replacements.
- This is an O(n)-space retained-priority index, not an O(k)-space stream sketch.
- IDs are fixed. Insert/delete, arbitrary predicate cohorts, version merge,
  and noninjective clamps are not part of the claimed interface.
- Full selected-ID enumeration costs O(1+k log(1+n/k)) from the colored tree.
  Updates return only the membership delta, not a free full copy of the selection.

## Contribution and prior work

The proposed contribution is the combined persistent operation contract and
its final-change-sensitive analysis. Lazy tags, path copying, two-partition
selection, heap selection, exponential sampling, and shared random numbers
are established ingredients credited in the paper.

A targeted review did not find an identical full contract and bound. This
does not certify historical priority or superiority to every known top-k
structure. The closest supplied designs are MonotonePSQ (key-range priority
actions and threshold extraction) and RefreshTree (independent samples with
replacement). CohortCut maintains a fixed-size set and its exact delta.

## Contents

| Path | Contents |
| --- | --- |
| `paper/cohortcut.tex`, `paper/cohortcut.pdf` | Complete paper and compiled PDF |
| `paper/figures/` | Vector PDF and PNG figures |
| `code/cohortcut.py` | Immutable implementation and weighted sampling facade |
| `code/verify.py` | Independent exact tests and sampling checks |
| `code/verify_optimized_cutoff.py` | Exhaustive specification, no optimized-time claim |
| `code/probes.py` | Structural counters, not wall-clock benchmarks |
| `code/make_figures.py` | Figure regeneration |
| `code/write_summary.py` | Verified statistics for the paper |
| `results/` | Test receipts, CSV/JSON data, and LaTeX statistics |
| `sources.md` | Pinned snapshots, primary sources, and search notes |
| `Makefile` | Reproducible build commands |

## Quick example

Put `code/` on the Python import path, or run from that directory:

```python
from fractions import Fraction as F
from cohortcut import CohortCut, CohortReservoir, Stats

old = CohortCut.from_scores([1, 9, 2, 10, 3, 11, 4, 12], k=4)
stats = Stats()
change = old.affine(1, 6, F(1, 4), stats=stats)
assert old.selected_ids() == (0, 2, 4, 6)
assert change.version.selected_ids() == (0, 1, 2, 4)
assert change.entered == (1,) and change.left == (6,)
assert stats.exchanges == 1

# Apply both actions before any membership repair.
cancelled = old.batch_affine([
    (1, 6, F(1, 100), 0),
    (1, 6, F(100), 0),
])
assert cancelled.entered == cancelled.left == ()

# Approximate Exp(1) generation, then exact rational priorities.
sample = CohortReservoir.from_weights([1, 2, 3, 5], k=2, seed=20261203)
updated = sample.scale(1, 3, F(3))
# updated.entered and updated.left give only changed record IDs.
```

All intervals are half-open. Equal scores favor the smaller ID. The simple
implementation returns changes in exchange order, without sorting them.

| Operation | Meaning and bound |
| --- | --- |
| `from_scores(scores,k)` | Linear arithmetic-time construction |
| `fork()` | Same immutable handle, O(1) |
| `affine(lo,hi,a,b=0)` | One action and repair, O((K+1)log(n+1)) |
| `batch_affine(actions)` | Ordered atomic batch, O(1+(q+K)log(n+1)) |
| `set_score(i,value)` | Point assignment, at most one replacement, O(log(n+1)) |
| `resize(k)` | Change size, O(1+abs(delta_k)log(n+1)) |
| `threshold`, `next_priority` | Worst selected / best excluded pair, O(1) |
| `score(i)`, `is_selected(i)` | Record reads, O(log(n+1)) |
| `count_selected(lo,hi)` | Selected count, O(log(n+1)) |
| `select_selected(rank)` | Zero-based selected rank in ID order, O(log(n+1)) |
| `selected_ids()` | All selected IDs in ID order, charged for output/frontier |
| `CohortReservoir.scale`, `scale_batch` | Weight multipliers via priority scaling |
| `CohortReservoir.set_weight` | One score from its retained clock |

Optional `Stats` accumulates node visits, allocations, and exchanges. It is
an observer and does not affect persistent state.

## Arithmetic and randomness

Use integers or `fractions.Fraction` for exact inputs. Finite Python floats
are converted to their exact binary rational values before score, tag, or
weight arithmetic. This prevents subsequent rounding-induced ties, overflow,
and underflow from invalidating cached extrema.

The default exponential generator is still an approximation to the ideal
continuous distribution. Explicit clocks support deterministic experiments;
arbitrary rational clocks are not claimed to have an exponential law.
Rational bit lengths can grow. The theorem counts arithmetic and structural
operations, not constant-time operations on arbitrarily large integers.

## Verification and reproduction

Python 3.10+ and the standard library suffice for the core and tests.
Matplotlib is needed only to regenerate figures. A LaTeX compiler is needed
only to rebuild the PDF.

```sh
python3 code/verify.py
python3 code/verify_optimized_cutoff.py
python3 code/probes.py
python3 code/make_figures.py
python3 code/write_summary.py
make paper
```

Or run `make reproduce`. The frozen verification passed 14 tests, including
7,189 exact version checks, 1,773 delta checks, 43,294 selected-rank checks,
61,440 cohort-monotonicity cases, and 4,776 exact drift-bound cases.
The separate optimized-cutoff checker passed 50,362 exhaustive configurations.

The largest zero-change probe transforms 65,534 records among 131,072 using
67 node visits and 63 allocations. This measures structural work, not a
corresponding elapsed-time speedup.
