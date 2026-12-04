# FrameDeque research package

**FrameDeque** is a proposed persistent catenable deque for numeric sequences.
It integrates a classical constant-amortized catenable core with positional
polynomial actions, reversal, and exact cached moments. The paper states and
proves the representation and arithmetic-model bounds, explains prior art and
tradeoffs, and includes further research questions.

## Start here

- `paper/pcd_paper.pdf`: the complete paper.
- `paper/pcd_paper.tex`, `paper/algebra.tex`, `paper/frames.tex`, and
  `paper/validation_results.tex`: complete LaTeX sources.
- `src/pcd.py`: the scalar polynomial reference implementation.
- `tests/`: semantic tests, independent algebra oracles, and reproducible probes.
- `results/`: actual test transcripts and measured structural-event data.
- `SOURCE_MANIFEST.md`: literature, pinned repository sources, and claim boundaries.
- `PROOF_AUDIT.md`: proof and implementation audit notes.
- `MANIFEST.sha256`: checksums for the delivered files.
- `results/build_validation.txt`: final PDF and package validation record.

## Main guarantee

For fixed polynomial degree and fixed moment order, in the stated arithmetic
and pointer-operation model:

| Operation | FrameDeque |
| --- | --- |
| Push or pop at either end | O(1) amortized |
| Concatenate two retained versions | O(1) amortized |
| Inspect either end | O(1) worst case |
| Whole-sequence `x[i] = a*x[i] + p(i)` | O(1) worst case |
| Whole reversal | O(1) worst case |
| Length and cached `sum(i**j * x[i])` | O(1) worst case |
| Enumerate all n values | O(n) amortized |

Old versions may be reused, and either catenation operand may be the same
version. A polynomial action uses the argument's positions **at the time of
application**. Later structural edits preserve those resulting values.

Catenation improves on the standard O(log(2+min(n,m))) amortized finger-tree
bound. Constant-time catenation itself is classical. The proposed contribution
is the combined positional-action/moment interface and the sharing-preserving
implementation. The paper credits APFT's explicit positional-action future
work, known polynomial lazy updates, and Okasaki's catenable core.

FrameDeque does **not** provide fast arbitrary indexing, splitting, or subrange
updates. It is a specialized deque, not a full replacement for finger trees.
A cold pop or concat can do substantial deferred work; the update bounds are
amortized, not real-time. Python integer bit costs, garbage collection, and
concurrent memoization are separate from the theorem's primitive cost model.

## Example

```python
import sys
sys.path.insert(0, "src")
from pcd import Algebra, Deque

alg = Algebra(degree=2, moment_degree=2)
left = Deque.from_iterable([10, 20, 30], alg).apply(1, [0, 2])
right = Deque.from_iterable([7, 8], alg).apply(0, [1, 3])
q = left.concat(right).reverse().apply(1, [0, 1])

assert q.to_list() == [4, 2, 36, 25, 14]
assert q.moments() == (81, 205, 595)
assert left.to_list() == [10, 22, 34]
assert right.to_list() == [1, 4]

value, rest = q.pop_front()
assert value == 4
assert rest.to_list() == [2, 36, 25, 14]
```

All versions being concatenated must use the **same `Algebra` instance**.
`modulus=None` uses exact Python integers; an integer modulus >= 2 uses the
commutative ring Z/modulus Z. Composite and small-characteristic rings work.
The API takes polynomial coefficients in increasing degree order. The scale
may be zero, and an omitted trailing coefficient is zero.

`len(q)` follows Python's platform-sized length protocol. Use `q.length` for
logical lengths beyond `sys.maxsize`, as can arise under self-catenation.
`to_list()` necessarily expands the logical sequence and should not be called
on a huge shared representation.

The general vector/matrix result and periodic-frame extension are proved in
the paper and checked by separate algebra oracles. The executable deque API
in `src/pcd.py` implements **scalar polynomial** actions only.

## Reproduce checks

Python 3.10 or newer; no third-party dependency is needed for the deque or tests.

```bash
python3 -m unittest discover -s tests -v
python3 tests/check_algebra.py
python3 tests/check_frames.py
python3 tests/probe_costs.py
```

The delivered run passed 14 semantic test groups, including four seeded
branching histories totaling 2,400 public operations; 30,000 positional algebra
checks; and 9,600 finite-frame checks. Tests use independent flat oracles,
singular actions, both orientations, empty pieces, self-catenation, and small
modular rings. The full semantic suite took about 98 seconds in the preparation
environment. These are executable tests, not a formal verification of the code.

The structural probe contains 19 rows. It includes complete build/drain costs,
action-only operations on cold structures, retained-operand catenation after
an explicitly excluded warmup, and 80 self-catenations without flattening.
Counters are instrumented events, not CPU cycles, wall-clock speedups, or
measurements of another implementation. The summed categories overlap.

## Rebuild the plot and paper

Plot generation requires Matplotlib. The PDF was compiled with Tectonic.

```bash
python3 tests/plot_results.py
cd paper
tectonic pcd_paper.tex
```

Alternatively, a complete pdfLaTeX installation can run `pdflatex` twice on
`pcd_paper.tex`. Standard packages include amsmath, amssymb, amsthm, mathtools,
booktabs, tabularx, listings, TikZ, fancyhdr, hyperref, Latin Modern, and microtype.

## Status

This is a research proposal with proofs in an explicit arithmetic model and a
tested reference implementation. Historical priority for the complete
combination has not been established. It does not claim a new solution to the
classical catenable-deque problem by itself, nor a new result on arbitrary
indexed splitting. No Lean/Rocq verification of this implementation is included.

The user's repositories were reviewed read-only. No remote repository was modified.
