# PrefixTransport reference implementation

`prefix_transport.py` implements a fully persistent index of nonnegative
weights on one fixed, strictly increasing rational coordinate grid. It computes
exact comparisons between the probability distributions obtained by normalizing
any two positive-total versions. Versions can have different original totals.

Python 3.10 or later and the standard library are sufficient. The implementation
uses `fractions.Fraction`; all results are exact. Its running time includes
arbitrary-precision integer arithmetic, which is not a unit-cost operation.

## Quick example

```python
from fractions import Fraction
from prefix_transport import PrefixTransport, verify_dual_certificate

index = PrefixTransport([0, 1, 3, 10])
base = index.build([1, 2, 3, 4])

# All these versions remain available for independent further edits.
branch = index.assign(base, 1, 7)
branch = index.scale(branch, 2, 4, Fraction(3, 2))
result = index.compare(base, branch)

print(result.w1)                # Exact Wasserstein-1 distance
print(result.ks)                # Kolmogorov-Smirnov distance
print(result.cdf_l2)             # Integral of the squared CDF difference
print(result.energy_squared)    # Twice cdf_l2; no irrational square root
print(result.certificate)       # Compressed slopes of an optimal dual potential
verify_dual_certificate(index, base, branch, result)

# Zero actions are supported. Assignment after zero never divides by a tag.
zero = index.scale(base, 0, index.n, 0)
point_mass = index.assign(zero, 2, 5)

# Same-coordinate copying from any historical version is also implemented.
copied = index.copy_range(point_mass, base, 0, 2)
print(index.values(copied))
```

Only integers and `Fraction` objects are accepted. Floating-point values are
rejected so that the caller chooses the intended exact rational explicitly.
The coordinate grid must contain at least one coordinate. All weights and
multipliers must be nonnegative. Zero-total versions are valid update states;
`compare` requires strictly positive total masses on both sides.

## API

All ranges are half-open. A `Version` is immutable and contains a root handle,
its coordinate-index owner, and the allocation statistics of its creation.
Indices belonging to different `PrefixTransport` objects cannot be mixed, even
if their coordinate arrays happen to contain equal values.

| Call | Meaning |
| --- | --- |
| `PrefixTransport(coordinates)` | Fix the coordinate grid and balanced binary shape. |
| `index.build(weights)` | Build an independent immutable version. |
| `index.get(v, i)` | Read one unnormalized weight. |
| `index.prefix_mass(v, stop)` | Read the unnormalized mass on `[0, stop)`. |
| `index.range_mass(v, lo, hi)` | Read the unnormalized mass on `[lo, hi)`. |
| `index.values(v)` | Materialize every weight for inspection. |
| `v.total` | Read the exact unnormalized total mass. |
| `index.assign(v, i, weight)` | Assign one weight in a new version. |
| `index.scale(v, lo, hi, t)` | Multiply weights in `[lo, hi)` by nonnegative `t`. |
| `index.copy_range(dst, src, lo, hi)` | Copy the same coordinates from `src` into `dst`. |
| `index.compare(a, b, certificate=True)` | Compute normalized distances and an optional dual certificate. |
| `index.validate(v)` | Run an expensive diagnostic invariant check. |
| `brute_compare(coords, a, b)` | Full-scan oracle, including direct pairwise expectations. |
| `verify_dual_certificate(index, a, b, result)` | Expand and check the dual potential independently. |

### Comparison result

The normalized distributions are denoted by `P` and `Q`, their CDFs by `F` and
`G`, and independent samples by `X, X' ~ P` and `Y, Y' ~ Q`.

| Field | Exact meaning |
| --- | --- |
| `w1` | `integral abs(F-G)`, the Wasserstein-1 distance. |
| `ks` | `sup abs(F-G)`, the Kolmogorov-Smirnov distance. |
| `cdf_l2` | `integral (F-G)^2`. |
| `energy_squared` | `2*cdf_l2 = 2*E|X-Y| - E|X-X'| - E|Y-Y'|`. |
| `signed_cdf_integral` | `integral (F-G) = E[Y]-E[X]`. |
| `independent_cross_abs` | `E|X-Y|` for independent samples, which is generally different from optimal transport cost. |
| `self_abs_a`, `self_abs_b` | `E|X-X'|` and `E|Y-Y'|`. |
| `certificate` | Tuple of `DualRun(start, stop, slope)`, or `None` when omitted. |
| `stats` | Exact counters for structural work. |

The square root of `energy_squared` is a common energy-distance convention.
It can be irrational even for rational inputs, so this exact implementation
returns the squared quantity explicitly.

### Certificate convention

A run specifies the slope of a continuous piecewise-linear potential on gaps
`[coordinates[i], coordinates[i+1]]` for `start <= i < stop`. Set the potential
at the first coordinate to zero and integrate the slopes. Every slope is in
`{-1, 0, 1}`, and adjacent equal slopes are coalesced.

Where the CDF difference is nonzero, the slope is its negative sign. On a gap
where the difference is zero, any slope in `[-1,1]` is dual-optimal. This
implementation can extend a neighboring sign through such a gap. It does not
claim that zero differences always have zero certificate slope. This choice
preserves compact certificates without searching through zero plateaus.

`verify_dual_certificate` materializes the potential and checks both the
Lipschitz condition and the exact equality
`sum_i potential[i]*(P[i]-Q[i]) == result.w1`.

## Representation and work accounting

A handle is a pair `(core, scale)`. The core is immutable; its children are
handles. Each core stores local weight `W`, total gap length `G`, and the first
two gap-weighted moments of its local cumulative mass, `M1` and `M2`. Scaling
a whole subtree changes only its handle. A scale of zero is represented
directly; updates expose children by multiplication, without inverse tags.

The synchronized comparison stops at a shared core, at a block with one
zero-mass side, or at a leaf. Within a shared or zero-side block, the CDF
difference has the form `c + alpha*S`, with `S` monotone. Moments give its signed
integral and squared integral directly. Absolute integration descends only
when the incoming and outgoing values have opposite strict signs. In that
case at most one child continues to have a strict sign crossing.

`UpdateStats.new_cores` and `new_handles` count all allocated cells, including
temporary handles, rather than only the nodes retained by the returned root.
`visited_nodes` counts the modifying recursion; the preliminary no-op point
lookup in `assign` is not included. That lookup still costs `O(log n)`.

Comparison counters are:

- `synchronized_visits`: nodes in the pair traversal;
- `frontier_nodes`: terminal blocks of that traversal;
- `shared_core_frontiers`, `zero_side_frontiers`, `leaf_frontiers`: terminal
  reasons, with shared-core detection taking precedence;
- `crossing_profiles`: terminal blocks with opposite-sign incoming/outgoing
  cumulative differences;
- `crossing_visits`: all nodes visited by their monotone crossing searches,
  including child blocks discharged directly by a moment formula.

The counters measure structural work, not Fraction arithmetic bit complexity.
They also exclude certificate expansion and diagnostic validation.

## Complexity boundary

Construction uses `O(n)` core cells and arithmetic operations. Point assignment,
interval scaling, and same-coordinate range copying allocate `O(log n)` cells
and take `O(log n)` arithmetic operations. A whole-vector scale uses one handle
and no new core. Retaining any root is a constant-time fork.
Prefix and interval mass queries take `O(log n)` arithmetic operations and
allocate no version nodes.

Comparison work depends on the actual shared/proportional frontier. For a
frontier with `F` blocks, the first-stage traversal uses exactly `2*F-1` visits;
each terminal block is evaluated from its moments, with additional single-path
searches for blocks that straddle zero. Normalized globally proportional
versions sharing one core compare in constant structural work. Two equal
vectors constructed independently need not share cores and can take linear
work; exact numeric equality alone is not used as an identity certificate.

The paper's update-history bound
`O(1 + k*log2(1+n/k))`, with the `k=0` case interpreted as `O(1)`, concerns
versions connected through point assignments and interval scalings as specified
there. Arbitrary source copying is excluded from that history parameter:
one copy can import an independently built, unshared interior. The structural
frontier comparison guarantee remains applicable to copies.

There is no hash-consing, floating-point hashing, approximate equality, random
fingerprint, background rebuilding, or mutable memoization in this prototype.
It is a clear exact reference implementation, not a production memory layout.

## Reproduce validation

From this directory run:

```sh
python3 test_prefix_transport.py
python3 example.py
```

The script checks exact distances against an independent scan, cross moments
against direct double sums, dual potentials against a separate primal/dual
calculation, persistent updates against retained array models, and all summary
invariants. It writes `test_results.json` and `work_witnesses.json` into the
package's `results` directory. Wall times in the report are observations of one execution, not
performance claims.

The validation covers nonuniform rational gaps, unequal total masses, zero
scales and later assignments, copy from scaled and zero versions, one-coordinate
distributions, multiple sign changes, crossing searches inside shared cores,
point restoration, independently built equal vectors, and old branches after
many later edits. The structural witness varies `n` from 16 through 16,384 and
records the logarithmic work of a single-point comparison.
