# CDFBridge reference API

`cdfbridge.py` is a standard-library Python reference implementation. It uses
`fractions.Fraction`; every reported statistic and certificate is exact for
the supplied rational inputs. Structural operation counts are distinct from
the bit complexity of rational arithmetic.

```python
from cdfbridge import Arena, compare

arena = Arena(range(8))
p = arena.build(range(1, 9))
q = p.scale_interval(2, 6, 2)  # half-open coordinate-index interval
index = compare(p, q)
assert str(index.w1) == "10/27"
assert str(index.ks) == "5/36"
assert str(index.cramer_squared) == "11/324"
assert index.potential_gap(p, q) == index.w1

old_branch = p.point_assign(0, 7)
assert p.weight(0) == 1        # previous versions remain valid
lower_bound = index.w1_lower_bound(old_branch, q)
```

## Coordinate arena and versions

An `Arena` contains a nonempty, strictly increasing sequence of rational
coordinates and a fixed balanced interval skeleton. Versions being compared
must use the **same Arena object**. This makes compatibility checking constant
time; independently built versions in that arena remain correct inputs, but
need not benefit from shared internal cores.

Accepted numeric inputs are Python `int` and `Fraction`. Floating-point inputs
are rejected rather than silently approximated. Weights and scaling factors
must be nonnegative. Zero-total versions are valid editable containers, but
cannot be supplied where a probability distribution is required.

| Operation | Meaning | Structural bound |
|---|---|---|
| `arena.build(weights)` | Build a version | O(n) |
| `v.scale_all(c)` | Multiply every weight | O(1) |
| `v.scale_interval(l,r,c)` | Multiply weights indexed by `[l,r)` | O(log(n+1)) |
| `v.point_assign(i,w)` | Assign one raw weight | O(log(n+1)) |
| `v.weight(i)` | Read one raw weight | O(log(n+1)) |
| `v.prefix_moments(end)` | Raw mass and first coordinate moment on `[0,end)` | O(log(n+1)) |
| `v.range_mass(l,r)` | Raw interval mass | O(log(n+1)) |
| `v.materialize()` | Enumerate all raw weights | O(n) |
| `v.total`, `v.first_moment`, `v.mean` | Root summaries | O(1) |

Updates return a new `Version`; cores and handles are immutable. There is no
version log, ancestry search, path compression, or mutation of previous
versions. Scales are consolidated into one scalar per handle.

## Pair construction

`compare(p,q)` returns a `PairIndex` and normalizes each positive-total version.
Its fields include:

- `w1`: exact Wasserstein-1 distance on the coordinate line;
- `ks`: maximum absolute CDF difference;
- `cramer_squared`: the Lebesgue integral of the squared CDF difference;
- `min_cdf_gap`, `max_cdf_gap`, and corresponding witnesses;
- `min_integrated_gap`, `max_integrated_gap`, and corresponding witnesses;
- `total_integrated_gap`, equal to `q.mean - p.mean`;
- `blocks`: coalesced spatial sign blocks defining an optimal dual potential;
- `counters`: actual structural work performed by the comparison.

CDF witnesses include a `side` field. The initial zero CDF before the first
support point is represented by a `"left"` witness; other CDF witnesses are
right-continuous values at a support coordinate. Integrated-CDF witnesses are
ordinary continuous-function values.

The Boolean properties `p_le_st_q`, `q_le_st_p`, `p_le_cx_q`, `q_le_cx_p`,
`p_le_icx_q`, and `q_le_icx_p` give first stochastic order, convex order, and
increasing convex order. Their mathematical conventions are stated in the
paper and method docstrings.

If the versions descend from a common version through k point assignments
or interval multiplications in total, construction uses
O(1 + k log(1+n/k)) exact-arithmetic/tree work, with the expression interpreted
as O(1) for k=0. This is a structural history bound, not a bound solely in
terms of the final Hamming distance. Equal arrays built independently can
require a linear traversal. The fixed universe and multiplicative action
contract are essential.

## Queries and certificates

`cdf_gap(x)` returns F_p(x)-F_q(x), and `integrated_gap(x)` integrates this
difference from minus infinity through x. `stop_loss_gap(x)` returns
E_p[(X-x)_+] - E_q[(X-x)_+]. Each uses O(log(n+1)) tree work.

`edge_flow(i)` returns the signed optimal transport flow across the spatial
edge from coordinate i to i+1. It takes O(log(n+1)) work.

`potential(x)` evaluates an optimal 1-Lipschitz potential normalized to zero
at the smallest coordinate and extended constantly outside the support. It
takes O(log(S+1)) work for S retained pieces. Its expectation difference
under p and q equals `w1` exactly.

`potential_expectation(v)` evaluates the same potential under **any**
positive-total version in the arena. It simultaneously traverses the potential
boundaries and weight tree, stopping on subtrees where the potential is
affine. The work is O(1+S log(1+n/S)).

`potential_gap(v,w)` returns the signed expectation difference; this is a
certified lower bound on W1(v,w). `w1_lower_bound(v,w)` takes its absolute
value, using both the potential and its negation. These certificates remain
valid for unrelated versions, although they need not be tight for those
versions.

## Reproduction

From the archive root:

```text
python3 tests/test_cdfbridge.py
python3 experiments/operation_counts.py
```

The first command writes `experiments/validation.json`. The second writes
the CSV operation counts, JSON summary, and exact worked-example data. Pass
an integer from 8 through 20 to set the largest benchmark size to that power
of two; the delivered benchmark uses 16. The benchmark intentionally reports
node counts rather than wall-clock speedups.
