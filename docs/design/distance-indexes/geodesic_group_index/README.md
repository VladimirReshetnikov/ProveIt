# Subcubic queries for exact group betweenness

The paper gives an index for measuring the shortest-path traffic covered by a group of vertices in a fixed graph. It also evaluates the contribution of each member by returning all scores after one member is removed. The graph may be directed, and a fixed demand matrix controls which source–target pairs carry traffic.

## Contents

| File | Purpose |
| --- | --- |
| `geodesic_group_index.tex`, `geodesic_group_index.pdf` | Source and compiled paper, including proofs, computational models, and pinned references |
| `oracle.py` | Exact general-graph reference with direct cubic kernels |
| `graded.py` | Complete-potential-cover index with an end-to-end Strassen build and query algorithm |
| `hybrid.py` | Exact repair of pairs left uncovered by feasible potentials |
| `verify.py`, `verify_graded.py`, `verify_hybrid.py` | Reproducible checks for the three implementations |
| `verification.txt`, `verification_graded.txt`, `verification_hybrid.txt` | Output from the supplied verification runs |

The two general subcubic exponents in the paper use the specified external algorithms. The Python implementation for general distances uses a row recurrence. The complete- and partial-cover query implementations execute Strassen multiplication.

## A group covering half the traffic

Run the following example from this directory with Python 3.9 or later. No external Python packages are required.

```python
from fractions import Fraction

from graded import GradedExposure
from oracle import Arc, GeodesicExposure

# Vertices are s=0, a=1, b=2, c=3, t=4.
# Paths s-a-b-t and s-c-t both have length 3.
arcs = [Arc(0, 1), Arc(1, 2), Arc(2, 4), Arc(0, 3), Arc(3, 4, 2)]
traffic = [[0] * 5 for _ in range(5)]
traffic[0][4] = 1
base = GeodesicExposure(5, arcs, traffic, normalize=True)
assert base.group_exposure({1, 2}) == Fraction(1, 2)
assert base.group_leave_one_out({1, 2}) == {1: Fraction(1, 2), 2: Fraction(1, 2)}

# This potential increases by each arc's length. One chart covers the graph.
fast = GradedExposure.build(5, arcs, traffic, [[0, 1, 2, 1, 3]], normalize=True)
assert fast.group_exposure({1, 2}) == Fraction(1, 2)

# Multiply path mass by 1/2 at a and by 1/3 at b.
assert fast.weighted_mass({1: Fraction(-1, 2), 2: Fraction(-2, 3)}) == Fraction(7, 12)
```

`Arc(u, v, length=1, weight=1)` separates positive integer travel length from the coefficient multiplied along a path. Distinct parallel arcs are supported. Python integers and `fractions.Fraction` give exact arithmetic in the default mode. Set `modulus=m` and supply integer coefficients for modular arithmetic.

With `normalize=True`, each reachable nonzero traffic entry is divided by its original path mass. Divisors must be invertible in the coefficient ring. For classical group betweenness, use unit arc coefficients and set diagonal traffic to zero. The implementation counts ordered pairs. For the standard unordered score with symmetric traffic in an undirected graph, supply both arc directions and divide the resulting ordered score by two.

- `group_exposure(S)` counts covered mass between endpoints outside the group. `group_leave_one_out(S)` returns this score for every single-member removal.
- `weighted_mass(deltas)` returns the surviving mass when vertex `v` has multiplier `1 + deltas[v]`. Endpoints receive multipliers as well. Blocking all members uses increments of `-1`. The inclusive covered score is the baseline mass minus this avoiding mass.
- `mass_and_gradient(deltas)` computes all supplied marked derivatives. `leave_one_out(deltas)` gives each mass after resetting the corresponding multiplier to one.
- `GradedExposure.build(...)` checks a supplied complete potential cover and constructs all tables. `HybridExposure(base, potentials)` wraps a general index and handles incomplete covers, including a constant potential. A two-dimensional rectangular grid with unit lengths admits the four potentials `x+y`, `x-y`, `-x+y`, `-x-y`. They remain feasible when streets are removed.

## Reproduce the checks

```sh
python3 verify.py
python3 verify_graded.py
python3 verify_hybrid.py
```

The first suite checks against explicit simple-path enumeration. The second forces Strassen recursion, verifies the fast build against the general tables, and checks modular cancellation and incomplete-cover rejection. The third tests the row and column repairs and computes the exact minimum cover of each small residual graph to verify the factor-two bound.

Recompile the paper using a standard TeX Live installation with the AMS, geometry, booktabs, fancyhdr, hyperref and TikZ packages.

```sh
pdflatex -interaction=nonstopmode -halt-on-error geodesic_group_index.tex
pdflatex -interaction=nonstopmode -halt-on-error geodesic_group_index.tex
```
