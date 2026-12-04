# ClampIndex

**A fully persistent numerical array with worst-case logarithmic global clipping.**

This research artifact contains a paper, an exact Python reference implementation,
independent oracle tests, and reproducible structural-work experiments. It is a
candidate data-structure design with proved bounds for the stated operation set;
it does not claim a universally optimal or established best-known bound.

ClampIndex keeps fixed positional indices while supporting a whole-array action

```text
x <- clip(a*x + b, lo, hi),  a >= 0
```

alongside individual replacements, positional range sums and threshold counts,
and order statistics. Either clipping bound can be absent. Zero slope gives a
whole-array assignment. Every operation can branch from any retained version;
earlier versions remain intact.

**Scope:** transformations affect the entire array. The implementation does not
provide arbitrary subarray transformations, insertion, deletion, concatenation,
or changes to the number of positions. A later point replacement can lie outside
a previously applied cap: clipping is an operation, not a permanent constraint.

## Quick start

Python 3.10 or newer is sufficient for the implementation, examples, tests, and
work-count experiments. They use only the standard library. Run commands from
the artifact's root directory.

```sh
python3 src/example.py
python3 tests/test_clampindex.py --json results/validation.json
python3 experiments/work_counts.py --output results
```

The short example creates four independent snapshots and verifies their exact
contents. A minimal interactive example is:

```python
import sys
sys.path.insert(0, "src")
from clampindex import Action, ClampIndex

original = ClampIndex.from_values([-5, 4, 12, 20])
clipped = original.transform_all(Action(lo=0, hi=10))
corrected = clipped.set(2, 37)

assert original.values() == [-5, 4, 12, 20]
assert clipped.values() == [0, 4, 10, 10]
assert corrected.values() == [0, 4, 37, 10]
assert corrected.total == 51
assert corrected.range_count_le(1, 4, 10) == 2
assert corrected.quantile(2) == 10
assert corrected.sum_smallest(3) == 14
```

## Exact API

Values and action parameters must be `int` or `fractions.Fraction`. Floating-point
inputs and booleans are rejected. Bounds are inclusive; positional ranges are
half open, `[lo, hi)`. Quantile ranks are zero based. The counted histograms retain
duplicates, so quantile ranks and sums of smallest values count multiplicities.

| API | Meaning |
| --- | --- |
| `Action(a=1, b=0, lo=None, hi=None)` | Nondecreasing clipped affine map; `None` means no corresponding bound |
| `f.compose(g)` | Apply `g` first, then `f` |
| `ClampIndex.from_values(iterable)` | Build a fixed-length initial array |
| `version.transform_all(action)` | Return the globally transformed snapshot |
| `version.set(i, value)` | Return a snapshot with one replaced value |
| `version.get(i)` | Read one value |
| `version.count` or `len(version)` | Number of positions |
| `version.total`, `version.total_sq` | Sum and sum of squares of the whole snapshot |
| `version.range_moments(lo, hi)` | Tuple `(count, sum, sum_of_squares)` on the interval |
| `version.range_sum(lo, hi)` | Interval sum |
| `version.range_sum_sq(lo, hi)` | Interval sum of squares |
| `version.range_count_le(lo, hi, t)` | Number of interval values at most `t` |
| `version.quantile(k)` | Whole-array value of sorted rank `k` |
| `version.range_quantile(lo, hi, k)` | Interval value of sorted rank `k` |
| `version.sum_smallest(k)` | Sum of the first `k` values in sorted order; accepts `0 <= k <= n` |
| `version.values()` | Materialize values in their original positional order |
| `version.validate()` | Exhaustively check the data-structure invariants; intended for validation |

An empty array is supported. Empty positional intervals have zero moments and
zero threshold count. Invalid positions or quantile ranks raise `IndexError`;
invalid intervals, counts, or clipping parameters raise `ValueError`. Invalid
numeric or index types raise `TypeError`. The `validate()` operation returns
`True` on success and raises `AssertionError` on an invariant violation.

### Two exact applications

`src/applications.py` supplies two logarithmic-time helpers. The
`winsorize(tree, lower_rank, upper_rank)` function clips to the specified two
global order statistics. The `cap_to_sum(tree, target)` function returns an
exact ceiling and a new capped snapshot whose total equals `target`. It requires
a nonempty array and `target <= tree.total`; the ceiling can be rational. The
latter helper searches the counted histogram directly rather than repeatedly
guessing a numerical ceiling. These helpers belong to the research reference;
`cap_to_sum` uses its internal histogram representation.

```python
from applications import cap_to_sum, winsorize

ceiling, capped = cap_to_sum(ClampIndex.from_values([2, 8, 20]), 18)
assert ceiling == 8 and capped.values() == [2, 8, 8]
robust = winsorize(ClampIndex.from_values([-100, 2, 3, 100]), 1, 2)
assert robust.values() == [2, 2, 3, 3]
```

## Complexity contract

Let `n` be the fixed array length and `L = log(n+2)`. Bounds count exact arithmetic
and comparison operations, treating one number or pointer as one abstract word.
Python integer and rational bit costs can grow with operand size; the table is
not a bit-complexity bound or a wall-clock performance claim.

| Operation | Worst-case time | Fresh persistent tree nodes |
| --- | --- | --- |
| Build | `O(n L)` | `O(n L)` |
| Retain or fork a version handle | `O(1)` | `0` |
| Whole-array clipped affine action | `O(L)` | `O(L)` |
| Point replacement | `O(L^2)` | `O(L^2)` |
| Point read | `O(L)` | `0` |
| Global count, sum, sum of squares | `O(1)` | `0` |
| Global quantile or sum of `k` smallest | `O(L)` | `0` |
| Positional range moments or threshold count | `O(L^2)` | `0` |
| Positional range quantile | `O(L^3)` | `0` |

Queries allocate no persistent tree nodes; the Python implementation can allocate
temporary small action objects. Reclamation of unreachable historical nodes is
not included in the operation bounds. Retaining many versions retains their
reachable shared nodes and the new nodes created by their updates.

The structure uses an immutable positional tree with a counted AVL histogram at
each node. A global clamp splits an ordered histogram at up to two boundaries and
coalesces the discarded tails into endpoint multiplicities. Positive affine
changes preserve value order and use lazy tags. A point replacement repairs each
ancestor histogram by removing one occurrence of the old actual value and adding
one occurrence of the new value. It does not rebuild or merge those histograms.
All balancing and update bounds are worst case, including repeated branches from
the same historical snapshot.

## Validation and experiments

The tests compare retained snapshots against explicit Python lists. They cover
action composition, duplicate and rational values, clipping followed by a point
replacement outside the old cap, empty arrays, invalid operations, AVL and lazy
tag invariants, quantiles, and branching histories. The emitted
`results/validation.json` records the actual completed checks and environment.

The work-count experiment compares independent caps from one retained parent
against the included persistent max/second-max Beats baseline. It also checks
point updates and positional queries after clipping. The CSV records structural
inspections and fresh-node counts, and `results/experiment_metadata.json`
describes the parameters and counting convention. Different kinds of counted
events have different actual costs: the results show growth of structural work,
not a measured wall-clock speedup.

```sh
# Default largest size is 2^15; choose a smaller limit for a shorter run.
python3 experiments/work_counts.py --output results --max-power 12
```

Instrumentation is explicit and can be used independently:

```python
from clampindex import Action, ClampIndex, Stats

v = ClampIndex.from_values(range(100))
work = Stats()
w = v.transform_all(Action(hi=50), stats=work)
print(work.as_dict())
work.reset()
assert w.range_sum(0, 10, stats=work) == 45
assert work.hist_allocations == work.outer_allocations == 0
```

The paper's asymptotic separation is from the specified path-copying Beats
scheme on a branching workload. Beats supports a broader update interface,
including arbitrary subarray updates. ClampIndex's comparison does not claim a
lower bound against all algorithms or settle the full range-update problem.

## Paper and build

The paper is `paper/clampindex.tex`, with its compiled counterpart
`paper/clampindex.pdf`. Figures are loaded from `../results/` relative to the
paper directory. The supplied PDF was compiled with Tectonic. The Makefile uses
Tectonic when available and otherwise runs `pdflatex` twice. Either Tectonic or a
conventional LaTeX installation with the packages named in the source can rebuild
the paper. For a conventional LaTeX installation, run:

```sh
cd paper
pdflatex -interaction=nonstopmode -halt-on-error clampindex.tex
pdflatex -interaction=nonstopmode -halt-on-error clampindex.tex
```

The supplied Makefile provides separate `example`, `test`, `counts`, `charts`,
and `paper` targets. Only chart regeneration requires the optional `matplotlib`
package. The standard-library test and count commands work without it.

## File map

| Path | Purpose |
| --- | --- |
| `paper/clampindex.tex`, `paper/clampindex.pdf` | Mathematical design, proofs, comparison, and results |
| `src/clampindex.py` | Exact deterministic reference implementation |
| `src/example.py` | Executable snapshot example |
| `src/applications.py` | Exact budget capping and rank-based winsorization |
| `src/beats_baseline.py` | Concrete comparison baseline |
| `tests/test_clampindex.py` | Independent semantic and invariant checks |
| `experiments/work_counts.py` | Reproducible structural-work experiment |
| `experiments/plot_results.py` | Optional chart regeneration using matplotlib |
| `results/` | Validation report, count data, metadata, and generated figures |
| `Makefile` | Reproduction commands |

The reference implementation and accompanying artifact code were written for
this design. The paper identifies the prior data-structure techniques it builds
on and the boundaries of its novelty claim.
