# Fenchel tree

Convex piecewise linear-quadratic functions of one variable as persistent
values. A function is stored as the graph of its subdifferential, a monotone
polyline, in a balanced tree whose summaries (displacement and enclosed area)
are equivariant under linear maps of the plane. Conjugation, adding a
quadratic, the Moreau envelope, scaling and reflection are such maps and cost
O(1); local edits and point queries cost O(log n); sums and infimal
convolutions cost O(m log(n/m + 1) + log n).

    paper/fenchel-tree.pdf          the paper
    paper/fenchel-tree.tex          its source (builds with pdflatex, twice)
    paper/fenchel_experiments.png   measurement figure used by the paper
    fenchel/tree.py                 persistent AVL tree of edge vectors with pending linear maps
    fenchel/plq.py                  PLQ, the function type (the public interface)
    fenchel/apps.py                 isotonic regression, fused lasso, dispatch: three short solvers
    fenchel/model.py                reference model: explicit pieces, operations by definition
    fenchel/naive.py                the same class on plain arrays, linear time, for comparison
    tests/test_fenchel.py           tests against the definitions, the array version and optimality conditions
    tests/mutation_check.py         seeded-defect check of the tests themselves
    bench/experiments.py            the measurements reported in the paper
    bench/make_figure.py            draws the figure from the CSVs
    bench/results/*.csv             the measured numbers

Python 3.8+; the library has no dependencies. The tests need pytest, the
figure script matplotlib.

## Use

```python
from fractions import Fraction as F
from fenchel.plq import PLQ

f = PLQ.quadratic(1).add_abs(0, 1)     # x^2/2 + |x|
f(2)                                   # 4
f.subdiff(0)                           # (-1, 1)
f.argmin(), f.min()                    # (0, 0), 0

c = f.conj()                           # O(1); f is untouched
c(3)                                   # 2      = sup_x 3x - f(x)
c.domain()                             # (-inf, inf)

h = PLQ.abs(0, 1).moreau(1)            # Huber's function, O(1)
h(F(1, 2)), h(3)                       # 1/8, 5/2

g = f.restrict(-1, 4).add_kink(2, 3)   # f + indicator[-1,4] + 3 max(0, x-2); O(log n)
g.subdiff(2)                           # (3, 6)
g.add_kink(2, -3).subdiff(2)           # (3, 3)   the kink is taken back out

k = f.infconv(PLQ.indicator(0, 2).add_linear(1))   # min over 0<=z<=2 of f(y-z) + z
k(5)                                   # 19/2
f.prox(3)                              # 1
f.clamp_slopes(-1, 2).slopes()         # (-1, 2)
```

Constructors: `zero`, `const`, `linear`, `quadratic`, `indicator`, `point`,
`hinge`, `abs`, `from_edges`. O(1) transforms: `conj`, `reflect`, `shift`,
`add_linear`, `add_const`, `add_quadratic`, `moreau`, `scale`, `dilate`.
O(log n) edits: `restrict`, `add_kink`, `add_abs`, `clamp_slopes`,
`prefix_min`, `suffix_min`, `window_min`. Combinations: `add` (also `+`),
`infconv`. Queries: `eval` (also call), `subdiff`, `deriv`, `argmin`, `min`,
`prox`, `domain`, `slopes`, `corners`, `edges`, `len`.

Use `int` and `Fraction` for exact results. Floats are accepted; ties are then
decided by rounding.

```python
from fenchel.apps import isotonic, fused_lasso, dispatch
isotonic([3, 1, 2, 5, 4])              # [2, 2, 2, 9/2, 9/2]
isotonic([3, 1, 2, 5, 4], loss="l1")   # [1, 1, 2, 4, 4]
fused_lasso([0, 0, 5, 5, 0, 1], 1)     # [1/2, 1/2, 4, 4, 1, 1]
```

## Check

```
python -m pytest -q tests                      # 221 tests, about 40 s
python tests/mutation_check.py                 # 22 of 22 seeded defects caught, a few minutes
python bench/experiments.py bench/results      # about 4 minutes; rewrites the CSVs
python bench/make_figure.py bench/results paper/fenchel_experiments.png
```

## Bounds

n is the number of edges of the polyline (kinks plus pieces); m <= n for the
smaller argument of a combination. All bounds are worst-case; nothing is ever
modified, so every earlier version stays valid.

| operation | time | new nodes |
|---|---|---|
| conjugate, + quadratic, Moreau envelope, scale, dilate, reflect, shift | O(1) | at most 1 |
| value, subdifferential | O(log n) | 0 |
| value and subdifferential of the conjugate, min, argmin, prox | O(log n) | 1 |
| add or remove a kink or |x-a|, restrict, clamp slopes, running min, window min | O(log n) | O(log n) |
| sum, infimal convolution | O(m log(n/m + 1) + log n) | the same |

## Where this stops

- Arithmetic is counted at unit cost. With exact rationals the numbers grow
  with the number of shears, envelopes and dilations applied (about 1200 bits
  after 1000 mixed operations in the measured history).
- Constants are large next to an array: about 70 nodes for one kink at
  n = 2^18. An array merge does less work than the tree unless one argument
  is 16 to 32 times smaller than the other.
- No pointwise max or min of two functions, no subtraction or deconvolution
  beyond removing a kink, no functions of several variables.
- An infimal convolution that is unbounded below raises `ValueError`.
- The three solvers in `apps.py` are demonstrations. Pool-adjacent-violators
  and the linear-time fused-lasso algorithms are faster.

## What is new and what is not

Not new: storing the graph of the subdifferential and transforming it by
matrices (Gardiner and Lucet 2011, on arrays); balanced trees over breakpoints
and slopes with the duality of sum and infimal convolution (Tseng and Luo
1996, piecewise linear, in place, no values); join-based balanced trees, path
copying, lazy propagation. The combination, and the choice of (displacement,
area) as the summary that makes linear maps of the plane lazy, is what this
package adds. The paper's section 8 gives the references and section 9 the
limits, including which prior papers were read only through summaries or
abstracts.

All statements are proved in the paper from first principles or cited from
standard texts. Nothing is taken from conjectural or conditional results.

Licence: MIT-0.
