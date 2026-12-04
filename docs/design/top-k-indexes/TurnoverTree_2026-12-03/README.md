# TurnoverTree

**Persistent top-k selection under bulk priority actions, with optimal cohort sample coupling and a sharp sensitivity bound.**

Research draft prepared for Vladimir Reshetnikov, December 3, 2026.

## Deliverables

- `paper/paper.pdf`: complete research paper.
- `paper/paper.tex`: complete LaTeX source. Its two figures are in `results/`.
- `src/turnovertree.py`: immutable fixed-universe implementation with two repair backends.
- `src/frontier.py`: persistent index of every membership change under one frozen interval's rescaling.
- `tests/`: exhaustive, randomized branching, exact rational sampling, and frontier checks.
- `experiments/verify_identities.py`: an independent verifier that does not import the implementation.
- `experiments/bench.py`: reproducible allocation counts and exact two-cohort probability calculations.
- `results/`: CSV data, vector PDF figures, test logs, proof-check JSON, and environment metadata.
- `CLAIMS.md`: precise distinction between theorems and implemented bounds.
- `SOURCES.md`: inspected repository snapshots and primary prior work.
- `SHA256SUMS`: file-integrity manifest for the archive contents.

## Main result

Store the k smallest `(priority, ID)` pairs on a fixed ordered universe of n records. A key-interval update applies `priority <- a * priority + b`, where `a > 0`, and returns a new persistent version plus entering/leaving IDs. Let c be the number of entering IDs (also the number leaving).

The theoretical batch construction takes

    O(log(n+1) + (c+1) log(1+n/(c+1)))

worst-case arithmetic operations and allocations, independent of the number of records in the edited interval. It uses published linear-time binary-heap selection. Forks and whole-universe positive affine actions cost O(1). An atomic batch of b actions pays `O(b log(n+1))` for actions and only the final membership turnover for repair.

The delivered elementary backend realizes `O((c+1) log(n+1))` time. The executable batch backend realizes the path-sharing improvement but uses ordinary `heapq`, adding a logarithmic factor to the strongest repair-time bound. **The linear heap-selection backend is not implemented in this release.** Both delivered backends are complete executable algorithms; neither is presented as that missing performance backend.

## Sampling result

Fix positive weights independently of permanent independent exponential seeds, and select the k smallest `E_i / w_i`. This is successive PPS/Plackett-Luce sampling without replacement. A common weight multiplier lambda on one cohort yields a coupling that minimizes expected symmetric-difference distance between the two sample laws. If c counts replacements, then

    E[c] <= min(k, n-k, cohort_size, complement_size,
                k * tanh(abs(log(lambda))/4)).

The universal hyperbolic-tangent term is exact for k=1 and asymptotically sharp for every fixed k. The proof uses a boundary-crossing identity for exponential races and a logistic differential inequality. This is not the conditional-Poisson subset law. It is not a fresh conditional sample under adaptive weight choices based on previous sample outputs.

## Quick start

No external Python packages are needed for the implementation or tests. Use Python 3.10 or newer.

```python
import sys
from fractions import Fraction
sys.path.insert(0, "src")
from turnovertree import TurnoverTree
from frontier import Frontier

base = TurnoverTree.build([1, 2, 3, 4, 5, 6], k=3)
change = base.affine(3, 6, Fraction(1, 2))
assert base.selected() == (0, 1, 2)
assert change.version.selected() == (0, 1, 3)
assert set(change.entered) == {3}
assert set(change.left) == {2}

# An independent branch from the unchanged original version.
branch = base.affine(0, 3, 1, 10, backend="batch").version
assert branch.selected() == (3, 4, 5)

# All what-if weight multipliers on the upper half of the base.
frontier = Frontier.build(base, 3, 6, check_positive=True)
assert frontier.breakpoints == (Fraction(4, 3), Fraction(5, 2), Fraction(6))
assert frontier.sample(5).selected() == (0, 3, 4)
assert frontier.full_version(5).selected() == (0, 3, 4)
```

`selected()` returns IDs in key order. `entered` and `left` have no promised order. Priorities can be integers or exact `Fraction` values; all arithmetic-operation bounds exclude scalar bit complexity. Floating-point inputs do not provide exact field or continuous-sampling semantics. The optional frontier requires strictly positive rational priorities; its default construction trusts that precondition. `check_positive=True` adds a separate O(n) validation pass.

## Reproduction

Run from this directory:

```bash
python3 -m unittest discover -s tests -v
python3 experiments/verify_identities.py
python3 experiments/bench.py
tectonic paper/paper.tex
```

Alternatively, a working TeX Live installation can build the same source with:

```bash
latexmk -pdf -interaction=nonstopmode -halt-on-error -cd paper/paper.tex
```

The supplied paper was compiled with Tectonic. Figure generation needs `matplotlib`; use `python3 experiments/bench.py --no-plot` for standard-library-only numerical reproduction. Existing figures suffice for compiling the paper. No network access is needed by the tests or experiments. A TeX engine may require its ordinary package cache on the first compilation.

## Validation evidence

The 15 unittest groups pass. They include 19,140 exhaustive small-array update cases, 1,920 randomized branching operations, tied priorities, padded universes, every quota, atomic cancellation, and rational affine composition. The independent verifier checks 46,232 ordered rank-partition instances and 63,466 heap-overselection cases, plus 150 exact rational probability identities. The sampling unit tests add 210 exact derivative-inequality cases and 180 finite-change cases. Frontier tests include coincident breakpoints and exact tie behavior.

In the recorded allocation experiment, updating an interval of 32,768 records in a 65,536-record universe with one membership exchange allocates 52 node/projection records in the simple backend. At n=32,768 and c=16,384, the swap and batch backends allocate 786,432 and 98,304 records respectively. These count all allocations, including temporary path copies. They are not retained-byte measurements or claims of universal wall-clock speedup. The ordinary-heap batch backend is slower on many sparse workloads.

Exact rational two-cohort calculations approach the sharp turnover bound: with k=16, lambda=4, and n=4,096, expected churn is approximately 5.324635 against the universal bound 16/3.

## Scope and originality

The construction targets fixed keys, positive affine range actions, a maintained cardinality cut, branching persistence, and explicit membership deltas. It does not supply dynamic key insertion/deletion, arbitrary cross-version merging, nonmonotone actions, or score-sorted O(k) output.

The prior-art review credits lazy range trees, the known in/out heap repair, MonotonePSQ's threshold extraction, published heap selection, and coordinated weighted sampling. No identical combined contract was found in the targeted search; historical priority has not been established. The paper proves the proposed construction and its specific asymptotic comparisons, without claiming a universal lower bound or production readiness.
