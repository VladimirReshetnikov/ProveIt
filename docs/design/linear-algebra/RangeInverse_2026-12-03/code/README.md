# RangeInverse exact reference implementation

Requires Python 3.10 or later; no third-party packages.

From the archive root:

```bash
python3 code/verify.py
python3 code/demo.py
```

`rangeinverse.py` implements immutable versions, rectangle additions,
inverse-entry queries, rectangular sums of inverse entries, determinant
queries, and read-only simultaneous hypothetical rectangle edits. All
intervals are half-open and all arithmetic is exact modulo a prime
`p >= 17` (default 101).

```python
from rangeinverse import RangeInverse

index = RangeInverse([[1, 1], [1, 2]], p=101)
v0 = index.initial
v1 = index.rectangle_add(v0, 0, 1, 0, 1, -1)
assert index.last_route.parameter == 2
assert index.last_route.backend_updates == 8
assert index.inverse_entry(v1, 0, 0) == 99
assert index.determinant(v0) == 1       # original root survives
assert index.determinant(v1) == 100

# Hypothetical edits are simultaneous and never write a backend root.
result = index.what_if(v0, [(0, 1, 0, 1, -1)], (0, 2, 0, 2))
assert result.nonsingular
assert result.response == index.inverse_sum(v1, 0, 2, 0, 2)
```

Every update explicitly receives its parent version, so arbitrary old
versions can be forked. No operation changes an existing matrix or
inverse. Empty rectangles and coefficients equal to zero in the field
return the same version object. A singular final update raises
`SingularMatrixError` before any backend entry write. A read-only
`what_if` returns `nonsingular=False`, determinant zero and response
`None` for a singular hypothetical endpoint.

## Backend boundary

`PersistentInverseBackend` specifies initialization, persistent additive
single-entry updates, inverse-entry queries and determinant queries.
The supplied `DenseInverseBackend` uses exact Sherman--Morrison updates
and stores dense inverses: initialization O(n^3), each entry update
O(n^2), and each inverse read O(1). Its matrices and inverses are tuples,
so no mutable alias is shared by persistent roots.

The adapter's operation counts are independent of matrix order:

- A rectangle update reads at most four entries of the initial inverse.
- One endpoint determinant check precedes route selection.
- At most seventeen route candidates each require at most eight
  determinant evaluations of order at most two.
- At most eight successful single-entry backend updates are executed.
- A rectangular inverse response reads at most four inverse entries.

The reference code **does not implement the paper's imported fast
dynamic inverse backend**, and is not a benchmark for the claimed
subquadratic exponent. The tests establish the reduction and persistence
semantics, including nonsingular intermediate states. The `what_if`
reference code uses O(s^3) scalar work for its small s-by-s matrix;
its theoretical counterpart may use a fast inversion algorithm.

## Verification

`verify.py` uses independent Gaussian elimination and direct matrix
multiplication to check the adapter and every hidden backend root. It
checks all nonsingular 2-by-2 matrices whose entries belong to
`{0,1,2,-1}` over F_37, all nine nonempty rectangles and three deltas;
this is a selected exhaustive family, not all matrices over F_37.
Deterministically seeded random branching histories use F_17, F_37 and
F_101 at orders 1 through 6. Additional checks cover full/empty/end-n
intervals, overlapping supports, rejected singular endpoints, persistent
old versions, and simultaneous hypothetical updates with singular
intermediate states or exact cancellation.

Reports are written to `verification/verification.json` and
`verification/verification.txt`. `demo.py` writes
`verification/demo_results.json`.
