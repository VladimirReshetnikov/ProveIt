# The Saturation Cost Tree

A proposed fully persistent data structure for exact cost profiles of scalar
clipped affine histories. The paper proves the construction, compares it to
specific existing representations, and states its limitations. Historical
priority has not been established.

## Main result

An event computes

```
z = a*x + b                         (a > 0)
y = min(high, max(low, z))
cost = holding*y + under*max(low-z, 0) + over*max(z-high, 0) + fixed
```

The state is `y`. Parameters and prices may differ at every event. All bounds
are finite, and `low == high` is allowed. Signed costs are supported; budget
search requires every leaf cost to be nonnegative for every real input.

For a history of n events, the proved arithmetic-operation bounds are:

| Operation | Worst-case cost |
| --- | --- |
| Balanced build | O(n) time and shared cells |
| Terminal state from any initial state | O(1) |
| Full accumulated cost, or one-sided slope | O(log(n+2)) |
| Replace, insert, delete, split, concatenate, splice, range reversal | O(log²(n+2)) |
| Subrange simulation | O(log²(n+2)) |
| First strict cumulative budget excess | O(log²(n+2)) |
| Fork or whole-history reversal | O(1) |

Persistent updates allocate O(log²(n+2)) new tree cells. Every old version is
valid and can be edited again. Concatenation accepts arbitrary retained blocks.
The full cost curve can have Θ(n) breakpoints even when the terminal state is
constant. The construction avoids scanning those breakpoints during an edit.

## Why composition is fast

A block has a terminal map f(x) and a total-cost function F(x). Composition
obeys the classical additive-transducer rule

```
f_AB(x) = f_B(f_A(x))
F_AB(x) = F_A(x) + F_B(f_A(x)).
```

The key invariant is that F_A is affine on the unique interval where f_A is
nonconstant. Outside that interval, F_B(f_A(x)) is constant. Hence composition
cuts and joins three profile pieces, applying lazy coordinate transformations;
it never adds two arbitrary piecewise-linear curves point by point.

## Contents

- `paper.tex`, `paper.pdf`: full paper, proofs, comparisons, extension to
  polynomial stage costs, limitations, and further research questions.
- `code/profile_tree.py`: immutable exact piecewise-affine AVL backend.
- `code/saturation_tree.py`: events, summaries, and persistent event rope.
- `code/test_profile_tree.py`: independent flat-array profile tests.
- `code/verify.py`: exact simulation, symbolic-cell, and persistent-history tests.
- `code/benchmark.py`: deterministic profile-rich scaling experiment.
- `code/make_figures.py`, `code/make_tables.py`: reproduce the paper assets.
- `results/`: JSON verification records, measured CSV, timing samples, and tables.
- `figures/`: standalone PDF figures and PNG previews.
- `SOURCES.md`: inspected repository snapshots and primary prior art.
- `CHECKSUMS.sha256`: checksums of the delivered package files.

## Quick start

Python 3.10 or later is required. The implementation has no external dependency.

```python
import sys
sys.path.insert(0, "code")
from saturation_tree import Event, SaturationTree

history = SaturationTree.from_events([
    Event(b=7, high=10, holding=1, over=2),
    Event(b=-9, high=10, holding=1, under=5),
    Event(b=4, high=10, holding=1, over=2),
])
assert history.run(3) == (5, 16)
branch = history.replace(1, Event(b=-12, high=10, holding=1, under=5))
assert branch.run(3) == (4, 24)
assert history.run(3) == (5, 16)
assert branch.first_budget_excess(3, 15) == 1
```

Values are `fractions.Fraction`. Use `Fraction(1, 10)` or a decimal string to
represent an intended exact decimal, rather than first converting it to float.
Event ranges are half-open `[start, stop)`; indices are zero-based.

`tree.run(x, start, stop)` starts the selected subrange at the supplied state x.
It does **not** execute the prefix before `start`. `tree.reverse()` reverses
event order; it does not invert an event's transition. `.events()`,
`.profile().breakpoints()`, and `.assert_valid()` are deliberate enumerating
diagnostics, outside the query/update bounds.

## Reproduce verification and measurements

From this directory:

```bash
python3 code/test_profile_tree.py
python3 code/verify.py
python3 code/benchmark.py --min-power 5 --max-power 13 --repeats 5
python3 code/make_figures.py
python3 code/make_tables.py
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

Only figure generation requires Matplotlib. The paper uses standard LaTeX
packages. Timing samples depend on machine load and interpreter; the structural
node counts and exact answers are deterministic for the supplied inputs.
The delivered PDF was compiled with Tectonic 0.17.0; `tectonic paper.tex` is an
alternative to the two `pdflatex` commands when Tectonic is available.

The saved main verification record reports 23,731 full-run checks, 4,761
subrange checks, 1,171 complete affine-cell checks, 1,587 branching operations,
and 517 tall-rope split/join checks. The separate backend record reports 56,876
exact comparisons. These are computational checks, not a proof assistant's
formal certification.

## Scope and tradeoffs

The asymptotic theorem counts exact arithmetic and comparisons. Rational bit
lengths can grow; the Python implementation pays those actual costs. Dropping
a large last reference may trigger memory reclamation, which is a separate
account from visits and allocations made by the data-structure operation.

This is an evaluator of prescribed histories, useful for inventory, storage,
and divisible-fluid-buffer scenarios. It does not optimize a control policy,
admit arbitrary additional cost kinks inside an event's active region, model
atomic packet admission, or support general multidimensional dynamics.

The polynomial-cost and repeated-block results in the paper are proved
extensions. Their generic backends are not implemented in this package.
No Lean/Rocq formalization and no production Durable7 integration are claimed.
The primary implementation is a readable exact-arithmetic research prototype.
