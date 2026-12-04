# Hourglass aggregator

A monotone priority queue with a monoid total: values enter with an expiry
instant fixed at insertion, and a query returns the sum, under any commutative
monoid, of the values still alive.

    insert(value, expiry)     expiry > now
    advance(t)                t >= now; everything with expiry <= t expires
    query()                   monoid sum of the live values

The cost is counted in applications of the monoid operation. A tournament
tree, a finger B-tree or a heap with subtree sums spends Θ(log n) of them per
update on n live values. The Hourglass spends an amortized 2h + 3 per inserted
value, where h <= min(ceil(log2 w), K - 1), w is the clock width in bits and
K <= log2(longest/shortest live lifetime) + 4. That is at most 15 for a 64-bit
clock whatever n is, at most 7 when all lifetimes are equal, and 4 to 8 in the
measurements. Queries cost nothing between expirations.

    paper/hourglass.pdf            the paper
    paper/hourglass.tex            its source (pdflatex, twice)
    paper/fig_*.png                measurement figures used by the paper
    paper/tab_*.tex                table bodies, generated from the CSVs
    src/hourglass.py               Hourglass and the lazy tournament (the reference implementation)
    src/baselines.py               brute-force oracle, slot tournament tree, Two-Stacks
    tests/test_hourglass.py        differential tests and checks of the paper's bounds
    tests/mutation_check.py        seeded-defect check of the tests themselves
    cpp/hourglass.hpp              single-header C++17 port
    cpp/bench.cpp                  its differential test and wall-clock benchmark
    experiments/workloads.py       workload generators and measurement harness
    experiments/run_experiments.py the operation-count measurements reported in the paper
    experiments/make_figures.py    draws the figures from the CSVs
    experiments/make_tables.py     writes the table bodies from the CSVs
    experiments/results/*.csv      the measured numbers

Python 3.8+; the library has no dependencies. The figure script needs
matplotlib. The C++ port needs GCC or Clang (it uses `__builtin_clzll`).

## Use

```python
from hourglass import Hourglass

hg = Hourglass(max)                 # any commutative, associative binary operation
hg.insert(7, expiry=100)            # alive at instants 0..99
hg.insert(9, expiry=40)
hg.query()                          # 9
hg.advance(40)                      # the 9 expires
hg.query()                          # 7
hg.insert(3, expiry=41)             # lifetimes may be anything, in any order
hg.advance(10**9)                   # bulk expiry: one call, however many values
hg.query()                          # None: nothing is alive
```

```cpp
#include "hourglass.hpp"
struct Max { long operator()(const long& a, const long& b) const { return a > b ? a : b; } };
hourglass::Hourglass<long, Max> hg;
hg.insert(7, 100);
hg.advance(40);
const long* total = hg.query();     // nullptr when nothing is alive
```

The identity element is never materialized: an empty sum is `None` /
`nullptr`, and the operation is only ever applied to two real values.

## Check

```
python3 tests/test_hourglass.py                 # about 6 s
python3 tests/mutation_check.py                 # 16 of 16 seeded defects caught
g++ -O2 -std=c++17 -o bench cpp/bench.cpp && ./bench test
python3 experiments/run_experiments.py experiments/results    # about 8 min; rewrites three CSVs
./bench bench > experiments/results/cpp_bench.csv             # about 3 min, needs about 2 GB
python3 experiments/make_figures.py experiments/results paper
python3 experiments/make_tables.py experiments/results paper
```

## Bounds, and where they stop

| operation | monoid operations |
| --- | --- |
| `insert` | at most 2, plus its share of flips and repairs: 2h + 3 amortized in total |
| `advance` | none outside flips; a flip of g values costs g - 1, charged to their insertions |
| `query` | 0 if nothing expired since the last query, otherwise at most K - 1 |
| space | one stored monoid element per live value, plus O(w) |

- The bounds are amortized. A flip does g - 1 operations and one sort at once.
- The monoid must be commutative. For an ordered product use a finger tree.
- A value cannot be removed before its declared expiry. With deletion at will,
  Ω(log n) operations are necessary (Proposition 1 of the paper).
- The structure is mutable and not persistent.
- Every generic structure needs Ω(α(N)) amortized operations (Corollary 11);
  whether O(log log) can be lowered on a sparse clock is open.

Section 9 of the paper discusses each of these.
