# Parametric windows: executable reference artifact

This is a dependency-free Python 3.10+ implementation of the paper's persistent
predecessor-window index. It uses immutable AVL trees, not randomized treaps.
The version representation and its update bounds are deterministic. Hash-based
equality and longest common extension are Monte Carlo operations.

## Run

```sh
python3 verify.py
python3 scaling.py
```

The first command writes `verification_results.json`; the second writes
`scaling_results.csv` and `scaling_results.json`. All inputs and test seeds are
fixed. The included files record an actual execution, not projected results.

## Example

```python
from parametric_windows import Family, P, L, verify_certificate

family = Family(6)                 # two independently sampled field bases
a = family.build([P(1), P(2), P(1), L(7), P(3), P(2)])
b = family.build([P(9), P(4), P(9), L(7), P(8), P(4)])
assert a.whole_equal(b)            # same pattern, different parameter names
assert a.exact_window_mapping(0, b, 0, 6) == {1: 9, 2: 4, 3: 8}

c = b.substitute(2, P(8))          # b remains valid and can branch again
assert not a.whole_equal(c)
witness = a.negative_certificate(0, c, 0, 6)
assert verify_certificate(a, 0, c, 0, 6, witness)
assert a.distinct_parameters(1, 5) == 3  # exact; no collision probability
```

`P(k)` is a parameter that may be consistently renamed within the queried
window. `L(k)` is a literal whose code must match exactly. Parameter identifiers
are integers; literal codes are injective integers in `[0, 2**61-1)`. Identifier
comparison and field arithmetic are counted as constant-cost operations in the
asymptotic model. Arbitrarily large Python parameter integers have the ordinary
additional bit cost. The text length is fixed for a version family.

The examples `P(0)` and `L(0)` are distinct. A parameter renaming must be a
bijection on the parameters present in the two windows; different parameters
cannot be merged. Literal values retain their meaning in every version.

## Representation

Each version has an occurrence AVL keyed by `(parameter_id, position)` and an
outer fixed segment tree keyed by position. Each outer node has an augmented
AVL keyed by predecessor position, with two distance-weight sums and an exact
record count. Predecessor `-1` is omitted from these inner trees. Outer nodes
also cache two literal-type sums, two literal-code sums, and a parameter count.

Substituting one symbol changes at most three predecessor records: the edited
position, the old symbol's next occurrence, and the new symbol's next occurrence.
The implementation copies only those outer paths and the affected inner AVL
paths. It never copies a whole text array or whole occurrence dictionary during
an update. The constant-size `edits` dictionary has at most three entries.

Transient duplicate predecessor keys can appear between the three internal
changes. Inner AVL records therefore have additive weights **and positive
multiplicity**. A zero modular weight does not remove a record. None of the
intermediate roots is exposed as a returned version.

Construction sorts occurrence pairs once. Inner indexes are built bottom-up by
merging their sorted children and constructing balanced AVLs. Its actual build
cost is `O(n log(n+2))`, with `O(n log(n+2))` retained nodes. This is not a
repeated-insertion constructor with an extra logarithm. Inner-index enumeration
uses an explicit inorder stack, so each item takes constant traversal work
instead of being forwarded through a chain of recursive generators.

## Operations and actual bounds

Write `h = log(n+2)` and `length` for the queried window length. Bounds count
field operations, identifier comparisons, and immutable-node work.

| Operation | Reference implementation |
| --- | --- |
| `Family(n).build(tokens)` | `O(n h)` time and retained nodes |
| `token(i)` | `O(h)` worst case |
| `substitute(i, token)` | `O(h^2)` worst-case time and fresh nodes |
| Retain an index as a snapshot | `O(1)` |
| `fingerprint(left, right)` | `O(h^2)` worst case |
| `parameterized_equal(left, other, other_left, length)` | `O(h^2)` worst case; Monte Carlo |
| `whole_fingerprint()` / `whole_equal(other)` | `O(1)`; equality is Monte Carlo |
| `distinct_parameters(left, right)` | `O(h^2)` worst case; exact |
| Whole-version distinct-parameter count | `O(1)`; exact |
| `parameterized_lce(...)` | `O(h^3)` worst case; Monte Carlo |
| `negative_certificate(...)` | `O(h^3)` worst case; exact witness if returned |
| `verify_certificate(...)` | `O(h)`; constant number of token reads |
| `iter_window` / `window_tokens` | `O(length+h)` traversal; tuple output adds `O(length)` space |
| `exact_window_mapping(...)` | Scans only those windows; `O(length+h)` expected time under the constant-cost dictionary assumption described below |

For different text lengths, the relevant logarithms come from both families.
The public comparison operations require identical bases; build independent
texts through the same family, or explicitly give their families the same base
pair. A semantic no-op substitution returns the original version with zero
node allocations. Old versions, power tables, and tree nodes are immutable.
Python garbage-collector work is outside the abstract operation count.

Window iteration and whole-text extraction use one explicit traversal stack,
with `O(length+h)` actual traversal work and `O(h)` auxiliary stack space.
Tokens are not forwarded through recursively nested generators.

The exact mapping scan uses Python dictionaries. Its linear expected-time
bound assumes expected constant-cost dictionary operations; Python integer
hashing is deterministic and does not guarantee this against adversarial
integer identifiers. The result remains exact even if dictionary operations
are slow. Replacing those two scan dictionaries by balanced comparison trees
gives a deterministic `O(length * log(length+2) + h)` alternative; that
alternative is described in the paper rather than implemented here.

## Hash semantics and certificate boundary

The hash has independent distance, literal-type, and literal-code channels at
each of two bases modulo `q = 2**61-1`. Its distance channel for `[l,r)` is

```
B**(-l) * sum((i - previous[i]) * B**i
             for l <= i < r if previous[i] >= l)  modulo q.
```

With default construction each base is sampled uniformly and independently
from `{2, ..., q-2}`, a set of size `q-3`. The `seed` argument instead selects a
reproducible pseudorandom test sequence. It is not an information-theoretic or
cryptographic guarantee. The paper's probability statement assumes an
operation/query sequence independent of the hidden random bases.

False from `parameterized_equal` is conclusive; True may be a collision. The
LCE routine uses binary search and may overestimate in a collision execution.
An exact positive answer requires actual verification, such as
`exact_window_mapping`; the cost of scanning is not hidden in the hash query.

`negative_certificate` returns `None` when the fingerprints agree. This does
not certify equality. If they disagree it bisects the **original window's
encoding**, retaining the original clipping cutoff and normalization origin in
both halves. A returned witness gives either one type/literal mismatch or two
offsets whose parameter-equality relation differs. Its verifier uses actual
symbols and no hashes. The witness need not identify the first mismatch.

The method `encoding_slice_fingerprint(a,b,origin)` deliberately differs from
`fingerprint(a,b)`: it is a slice of the canonical encoding whose original
window began at `origin`. Re-clipping the right half at `a` would invalidate
negative-certificate bisection.

## Verification scope

The suite includes exhaustive substitutions of short texts; exhaustive
equal-length window comparisons; 2,500 updates branching from arbitrary old
versions; direct polynomial checks; an independent bijection-based scan
oracle; nearest-predecessor clipping adversaries; exact distinct counts;
fixed-origin negative witnesses; AVL ordering/balance/aggregate checks; and
replay of the same update from one retained root. Tests exercise literal zero,
the largest allowed literal code, type distinctions, empty windows, cancellation,
and predecessor keys whose modular aggregate is zero.

A deliberate polynomial collision at explicitly chosen bases `(2,3)` checks
that a positive hash answer is not mislabeled as an exact certificate: the two
different literal windows with difference polynomial `(x-2)*(x-3)` hash equally,
while the exact window scan rejects them.

`Stats` counts actual node visits and allocations. The scaling experiment uses
64 independent branches per size and does not use wall-clock speedups as proof.
Finite tests are executable evidence, not a proof of the asymptotic theorem or
a proof that hash collisions cannot occur.

No Lean/Rocq formalization or integration into Durable7 is claimed by this
artifact. The supplied implementation is an executable research reference.
