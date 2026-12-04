# Claim register

The paper's result is specialized cumulative transformations on a persistent
catenable sequence, with bounded normalized tags and finite boundary summaries.

| Claim | Precise condition and evidence |
| --- | --- |
| Whole supported transforms cost O(1) | Fixed policy parameters; coefficient/primitive-operation accounting. Algebraic closure proofs and root code allocating at most one node. |
| Whole reversal costs O(1) | Closed reversal law; original input summary is used, including for singular tags. |
| Indexed access and assignment cost O(log n) | AVL height, constant-degree contextual exposure, one root-to-leaf path. |
| Split and interval transforms cost O(log n) | Height gaps telescope across reconstruction joins; no separate log factor per path level. |
| Concatenation costs O(1 + height gap) | Ordinary AVL join. This is not claimed as a new structural concatenation bound. |
| Arbitrary persistent branching is supported | Frozen nodes, no destructive credit or memoization dependence, old-version and alias tests. |
| Scan history does not grow tag shape | Five-mode semilattice closure; graded polynomial-matrix closure. |
| Numerical ring need not be a field | All binomial coefficients computed over integers before mapping to the ring; composite modulus tests. |
| General original proposal | Targeted source search found no exact equivalent interface, but exhaustive priority is not established. |

## Deliberate boundaries

- An O(1) transform produces an implicit editable value, not n explicit outputs.
- This AVL backend has O(log n) endpoint updates. No constant-time deque bound
  is asserted.
- Numerical scans are graded source-to-higher-channel operations. Unrestricted
  repeated scalar overwrite by prefix sum is outside the theorem.
- The policy controls which summaries are available. Arbitrary monoid
  annotations are not automatically compatible with these transformations.
- Exact integer bit lengths can grow with sequence size and history.
  O(1) algebraic work is not O(1) arbitrary-integer bit time.
- Floating-point arithmetic does not satisfy the exact ring laws used here.
- Tests are finite checks; the paper's proofs establish the asymptotics.
- The implementation has not been integrated into or pushed to Durable7.
- The referenced ProveIt designs are related-work inputs, not axioms or
  externally verified dependencies of this result.

## Representation conventions

The sequence uses snapshot semantics. Tags transform the current logical
values at the time of the call. A later source-field assignment changes that
field at that position; earlier derived fields retain their existing values.

An interval transform restarts at the interval's local origin. A split of
an already transformed sequence carries its prior prefix contribution into
the suffix, preserving the original logical values.

For positive-characteristic rings, a positional polynomial is a linear
combination of integer-indexed binomial sequences. The integer index is
evaluated before reducing the result in the coefficient ring.
