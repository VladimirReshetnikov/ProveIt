# RatioBridge reference implementation

`ratio_bridge.py` is a complete standard-library Python implementation of the
paper's fixed-coordinate data structure. It uses exact nonnegative
`fractions.Fraction` weights, immutable structural cores, scalar handles,
and exact rational Bernoulli choices. It is a standalone research artifact;
it is not a production Durable7 port.

Run the worked example and the independent exact tests from this directory:

```sh
python3 demo.py
python3 test_ratio_bridge.py
```

## A small example

```python
from fractions import Fraction as F
import random
from ratio_bridge import WeightTree, RatioBridge

rng = random.Random(123)
old = WeightTree(range(1, 9)).initial
new = old.scale(2, 6, 2)             # Double coordinates 2,3,4,5; preserve old.
pair = RatioBridge(old, new)

assert old.total == 36
assert new.total == 54
assert pair.overlap == F(5, 6)
assert pair.tv == F(1, 6)
assert pair.triangular == F(2, 35)
assert pair.run_count == 3

x, y = pair.sample_pair(rng)        # Exact marginals, Pr[x != y] = 1/6.
old_x = old.sample(rng)
new_y = pair.recouple_certified(old_x, rng)

spectrum = pair.spectrum()
assert spectrum.hockey_stick(F(1)) == pair.tv
error = spectrum.bayes_risk(F(1, 3))
excess_category = spectrum.sample_positive(F(1), rng)
rollout_pair = pair.sample_mixture_pair(F(1, 4), F(3, 4), rng)
assert pair.mixture_tv(F(1, 4), F(3, 4)) == F(1, 12)
```

The pair must be chosen before the old draw is observed, or otherwise satisfy
the conditional-law contract below.

## Weight versions

`WeightTree(weights).initial` constructs the initial `Version`. All values must
be `int` or `Fraction`; floats are rejected. The universe is fixed at
construction, with zero-based indices and half-open coordinate intervals.
Zero weights and zero-total versions are valid containers.

| API | Result |
| --- | --- |
| `v.n`, `v.total` | Universe size and exact unnormalized total |
| `v.set(i, w, stats=None)` | Persistent point replacement |
| `v.scale(lo, hi, c, stats=None)` | Persistent nonnegative multiplication of a range |
| `v.weight(i, stats=None)` | Raw weight at a coordinate |
| `v.range_mass(lo, hi, stats=None)` | Raw mass in an interval |
| `v.prefix_mass(stop, stats=None)` | Raw mass in `[0,stop)` |
| `v.sample(rng=None, stats=None)` | Exact draw from the normalized version |
| `v.sample_range(lo, hi, rng=None, stats=None)` | Exact draw conditional on that coordinate interval |
| `v.sample_mass_interval(a, b, rng=None, stats=None)` | Draw from raw CDF mass coordinates `[a,b)` |
| `v.select_mass(t, stats=None)` | Coordinate whose raw CDF interval contains `t` |
| `v.quantile(u, stats=None)` | Inverse CDF for exact `0 <= u < 1` |
| `v.to_list()` | Materialize raw weights for inspection; linear time |

Every update returns a new version or the old version for a cheaply recognized
no-op. It never modifies an existing core. Retaining a version reference forks
it in constant time. Full-range scaling preserves the root's core pointer;
only its scalar changes, including when the scalar becomes zero. A later point
assignment under a zero scalar remains valid because propagation never divides
by a scalar.

The low-level mass-interval sampler takes **raw** masses, not normalized
probabilities. For a coordinate interval `[lo,hi)`, its arguments can be
`a=v.prefix_mass(lo)`, `b=a+v.range_mass(lo,hi)`. It clips those mass coordinates
during one tree descent, using Bernoulli choices. It does not attempt to draw
a uniform integer using the denominator of the total weight: that shortcut
would be biased when the leaves have different denominators.

## Compiling and using a pair

`RatioBridge(p, q, stats=None)` requires equally sized versions, each with
positive total. It also works for independently allocated versions, although
those may provide little sharing and require a full traversal.

The `runs` tuple contains immutable records with fields
`lo, hi, p_mass, q_mass, p_prefix, q_prefix`. Their masses and prefixes are
**normalized probabilities**. On each run, the two coordinate distributions
are proportional. A run may contain both-zero gaps; these contribute no mass.
`run.ratio` returns the exact normalized likelihood ratio, or `None` for
positive infinity. Adjacent runs with equal extended ratios are coalesced.

`frontier_size` counts nonzero terminal blocks emitted before coalescing.
`Stats.compare_visits` counts all synchronized node visits, including
both-zero prunes. The latter is the paper's construction-size parameter F.

| Pair API | Contract |
| --- | --- |
| `pair.tv`, `pair.overlap` | Exact total variation and common mass |
| `pair.triangular` | Exact triangular discrimination, sum `(P-Q)^2/(P+Q)` |
| `pair.run_count`, `pair.runs` | Retained proportional quotient |
| `pair.sample_pair(rng=None, stats=None)` | Maximal pair `(X,Y)` with laws `P,Q` |
| `pair.sample_common(rng=None, stats=None)` | Draw from normalized `min(P,Q)` |
| `pair.sample_p_residual(rng=None, stats=None)` | Draw from normalized `(P-Q)_+` |
| `pair.sample_q_residual(rng=None, stats=None)` | Draw from normalized `(Q-P)_+` |
| `pair.recouple(x, rng=None, validate=True, stats=None)` | Refresh an old draw, checking positive source mass by default |
| `pair.recouple_certified(x, rng=None, stats=None)` | Refresh a certified old draw without the extra source-leaf read |
| `pair.mixture_tv(s,t)` | TV of `P_s=(1-s)P+sQ` and `P_t` |
| `pair.sample_mixture_pair(s,t,rng=None,stats=None)` | Maximal pair of those mixtures, without rebuilding |
| `pair.spectrum(stats=None)` | Build the optional sorted likelihood index |

A common or residual sampler raises `ValueError` when its requested measure
has zero mass. The maximal pair sampler avoids zero-mass branches
automatically.

### The old-sample contract

The input to either refresh interface must have law P **conditional on the
chosen fixed pair and its index**. This holds, for example, when the pair is
fixed and the source version produces the old draw. Choosing a target after
observing the value of X can violate the contract, even if X was originally
drawn from P. Support validation checks only that `P(x)>0`; one observation
cannot establish a distributional condition.

The certified method additionally assumes the caller already knows that
`P(x)>0`. It locates the run and reads its cached ratio. The retention
probability is `min(1,Q_run/P_run)`; on failure it draws from the cached Q
residual. With r runs and TV delta, its expected tree/arithmetic work is
`O(log(r+1)+delta*log(n+1))`, excluding any previous work used to generate X.
The checked method adds a point query costing `O(log(n+1))`.

For an independently supplied supported coordinate x, the method still defines
a conditional transition kernel. Its Q-marginal guarantee applies when the
source law satisfies the stated contract.

## Every threshold and prior from one spectrum

Let `s=pair.spectrum()`. The build sorts the r retained runs, adding
`O(r log(r+1))` work and `O(r)` storage. Duplicate ratios are retained so each
entry directly identifies a spatial run.

| Spectrum API | Exact answer |
| --- | --- |
| `s.hockey_stick(t,stats=None)` | `sum max(P_i-t*Q_i,0)` for `t>=0` |
| `s.overlap(t=1,stats=None)` | `sum min(P_i,t*Q_i)` |
| `s.bayes_risk(prior,stats=None)` | `sum min(prior*P_i,(1-prior)*Q_i)` |
| `s.scaled_overlap(a,b,stats=None)` | `sum min(a*P_i,b*Q_i)` |
| `s.tail_masses(t,stats=None)` | P and Q masses where `P_i/Q_i>t` |
| `s.sample_positive(t,rng=None,stats=None)` | Draw from normalized `(P-t*Q)_+` |
| `s.sample_overlap(t=1,rng=None,stats=None)` | Draw from normalized `min(P,t*Q)` |

Thresholds and coefficients must be nonnegative exact rationals; priors and
mixture parameters lie in `[0,1]`. Infinite ratios use an explicit marker, not
a finite numeric sentinel. Sampling a zero-mass measure raises `ValueError`.
A new threshold never builds a new table: a binary descent evaluates segment
masses directly from the stored P and Q prefix arrays.

## Cost model and verification hooks

Point replacement, range multiplication, reads and source sampling use
`O(log(n+1))` tree work. Pair construction uses `O(F)` synchronized visits and
retains `O(r)` records plus the two source roots. For k combined point/range
edits after a common ancestor,

```text
F = O(1 + k log(1+n/k)),      r <= min(n,2k+1).
```

At k=0, the preparation bound is constant. The algorithm does not require a
history log. Canceled edits and independently allocated equal vectors need not
recover core identity; construction is sensitive to actual sharing, not just
final value differences. Fixed coordinate shape and multiplicative range
actions are part of the guarantee.

Optional `Stats` fields are `core_allocations`, `ref_allocations`,
`update_visits`, `compare_visits`, `frontier_blocks`, `sample_steps`,
`coin_calls`, `run_search_steps`, `spectrum_steps`, and `query_visits`.
Counters count structural events, not hardware cycles. Spectrum construction
adds its represented run count to `spectrum_steps`, not Python's internal
sorting comparison count. Pass a fresh Stats object when isolating an operation.

All random branches use the module-level function
`bernoulli(prob, rng, stats=None)`. The independent tests replace this primitive
with exhaustive symbolic branching, multiply exact branch probabilities, and
compare complete output probability mass functions. This tests exact sampling
laws, including coupled marginals, rather than relying only on Monte Carlo
frequencies.

The reference's Bernoulli primitive uses `randrange` on an exact denominator.
The no-rejection claim concerns **coordinate proposals**: the data structure
does not repeatedly propose and reject categories. Integer random-bit generation
may itself use rejection. The asymptotic model charges Bernoulli draws and
exact arithmetic as primitives. Large Fraction numerators/denominators, memory
reclamation, and Python object overhead must be accounted for in a practical
implementation; they are not constant-bit consequences of the structural bound.

