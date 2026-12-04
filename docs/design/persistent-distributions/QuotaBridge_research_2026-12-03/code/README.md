# QuotaBridge reference implementation

Python 3.10 or newer; standard library only. All sampling probabilities use
`fractions.Fraction` and arbitrary-precision integers. Floating-point
probabilities are rejected. The operation-count experiment uses ordinary
floating-point numbers only to report means and logarithmic ratios.

The law is the **fixed-size product-weight law**:

```
Pr(A) = product(w[i] for i in A) / e_s(w),    |A| = s.
```

This is also called conditional Bernoulli sampling. It differs from
successive probability-proportional-to-size sampling and exponential-race
sampling without replacement.

## Basic use

```python
from fractions import Fraction
from random import Random
from quota_bridge import build, sample, resize, enumerate_ids, reweight

rng = Random(42)
index = build([1, 2, Fraction(3, 2), 5, 8, 13], max_quota=5)
old = sample(index, 2, rng)
grown = resize(index, old, 4, rng)
print(list(enumerate_ids(index, old)))          # old remains available
print(list(enumerate_ids(index, grown.sample)))
print(grown.added)                            # exactly two identifiers
shrunk = resize(index, grown.sample, 1, rng)
print(shrunk.removed)                         # exactly three identifiers
```

`sample` returns a `SampleHandle(index, root)`. `resize` returns a
`ResizeResult` with `.sample`, `.added`, `.removed`, and `.stats`. Its `.root`
property exposes the internal root only for inspection. Pass `.sample` to
later public operations. Every sample handle is bound to the exact
`WeightIndex` that defines its law; a mismatched index raises `ValueError`.
The internal immutable `SampleNode` is `(count,left,right)`. Empty sample
subtrees are `None`; creating an empty handle does not allocate an n-node
sample tree. Equal child quotas reuse the identical sample-node pointer.

The index-bound sample supports the following deterministic queries, each
in O(log(n+1)) time without allocating sample nodes:

- `contains(index, handle, identifier)`: membership for an identifier in
  `[0,n)`; an identifier outside that interval raises `IndexError`.
- `rank(index, handle, before_id)`: the number of selected identifiers
  **strictly below** `before_id`, with `0 <= before_id <= n`. In particular,
  rank at 0 is zero and rank at n is the sample size.
- `select(index, handle, zero_based_rank)`: the selected identifier at that
  zero-based position in increasing identifier order. An invalid rank,
  including every rank in an empty sample, raises `IndexError`.

`reweight(index, position, new_weight)` persistently rebuilds the weight
index path and shares all other index nodes. This metadata operation does
not migrate old samples to the changed law. Draw a new sample or use a
separately justified repair method. Passing an old handle to `resize` under
a reweighted index is rejected, including when the quota is unchanged.

## Fixed-partition rescaling and repair

```python
from partition_bridge import (
    build_partition, rescale, sample_partition, compile_bridge,
    enumerate_partition,
)

before = build_partition([1, 2, 4], [3, 5, 7], max_quota=4)
after = rescale(before, left_factor=3)
bridge = compile_bridge(before, after, quota=4)
old = sample_partition(before, 4, rng)
repaired = bridge.repair(old, rng)
print(list(enumerate_partition(repaired.sample)))
print(repaired.added, repaired.removed)
```

The bipartition is fixed at construction. Side-local element IDs in the
right side are offset by the left population size in all public reports.
`rescale` creates O(1) scalar metadata. `compile_bridge` prepares **one
fixed-quota** root distribution and residual law in O(k+1) exact arithmetic.
It does not rebuild all root-quota tables. The bridge is reusable for a
pool of samples from the same source index and quota.

An accepted repair reuses the identical internal sample-root pointer and
returns a new target-bound handle. A rejected repair changes the quota of
the two side samples by opposite amounts. If the left quota changes by r,
the code reports exactly r additions and r removals. Only uniformly scaled
versions of the same two side WeightIndex objects are accepted by
`compile_bridge`. Arbitrary intervals and general point-weight repair are
not implemented.

## Exact CDF inversion

`couple_left` is exposed for audit. Suppose the observed source atom has
integer mass P, preceding mass A, source total B, and target total D. The
routine draws an integer R uniformly from `[0,P*D)` and selects the least j
such that

```
B * target_cumulative[j] > A * D + R.
```

It binary-searches only the feasible interval of at most `abs(new-old)+1`
left quotas. When this interval is a singleton, it returns deterministically
without requesting random bits. The strict inequality handles both zero
and last-grid-point boundaries exactly. No rounding is used.

## Guarantees and model boundaries

- Coefficient and CDF tables have O(n*S) scalar entries and arithmetic work
  for a balanced tree and quota cap S >= 1 (O(n) when S = 0).
- A quota change by d visits and allocates O(d*log(1+n/d)) sample nodes,
  with O(1) for d = 0. The restricted CDF searches satisfy the same total
  scalar-comparison bound. Outputs contain exactly d changed IDs.
- Point reweighting rebuilds split tables along a path; its straightforward
  cost is O(S^2*(1+log(1+n/S))) scalar operations for S >= 1, O(log n)
  when S = 0. It is metadata maintenance, not sample repair.
- Python big-integer/Fraction operations and exact `randrange` use
  nonconstant bit cost. The asymptotic claims count arithmetic operations;
  no unit-cost bit-complexity or wall-clock speedup is asserted.
- Sample-law guarantees assume the source handle actually has the stated
  law. Quotas or weights selected adaptively by inspecting the realized
  sample require a separate conditional-law argument. Neither structural
  validation nor an index identity check establishes independence.
- `validate_index` and `validate_sample` are deliberately separate, slower
  audit utilities. They are not run inside every fast operation.

## Reproduce checks and operation counts

From this directory:

```bash
python3 -m unittest -v test_quota_bridge.py
python3 operation_counts.py --output ../results/operation_counts.csv
```

The test suite checks exact coefficient/CDF arithmetic, all 45,524 integer
draws in 104 small conditional atoms, persistent path sharing, source-index
binding, empty/full quotas, 1,200 branching quota resizes, 1,890 partition
repairs, membership/rank/select boundary conventions, and exact finite subset-marginal identities for the partition
bridge. Randomized tests establish structural invariants; they are not
used as a statistical substitute for the distribution proof.

`operation_counts.py` records visits, CDF comparisons, allocations, random
draw counts, and build-table entries. The experiment excludes the cost of
constructing the source sample and the common weight index, because those
are retained inputs to the measured resize operation.
The transitions include both `15 -> 16` and `0 -> 16`, so a one-record
resize and a fresh draw can be compared at the same final quota.
