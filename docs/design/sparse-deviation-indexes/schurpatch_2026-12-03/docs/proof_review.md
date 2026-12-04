# SchurPatch proof and implementation review

**Review type:** a separate model-agent review of the argument and reference
implementation, performed during preparation of this artifact. This is an
independent reasoning pass within the same model-assisted workflow. It is
**not external peer review, formal verification, or a certification of research
priority**.

**Reviewed implementation:** `src/schurpatch.py`, including its exact arithmetic
path and electrical-network adapter.

## Assessment

The reviewed exact-arithmetic implementation follows the proposed construction.
No mathematical inconsistency was found in its baseline kernel, support-two
readout, atomic update, positive-definiteness test, determinant update, or core
restoration. The complexity argument is valid with its stated arithmetic model
and baseline preprocessing cost. The limitations below are part of that
assessment.

The review raised input-validation issues concerning silently converted vertex
identifiers and nonfinite floating-point values. Both were fixed before this
review note was completed. A separate testing component supplies the larger
executable correctness suite; the small independent check reported below is
additional evidence, not a substitute for that suite or for the proof.

## Assumptions checked

1. The immutable baseline matrix is real symmetric positive definite. Its
   nonzero off-diagonal pattern is a connected tree; every represented tree
   coupling is nonzero. A matrix with zero couplings splitting the baseline into
   a forest is outside this particular interface.
2. A current version differs from the baseline in `k` **unordered matrix
   coordinates**, counting a symmetric off-diagonal pair once. This counts
   current deviations, not previous updates, version depth, or perturbation
   rank. Exact restoration removes a coordinate from the count.
3. An update adds a symmetric block on one or two distinct vertices. The block
   is applied atomically. Up to three unordered coordinates can change in one
   operation.
4. All successful versions remain positive definite. The implementation checks
   this property exactly in rational mode, using a Schur complement of dimension
   at most two.
5. Arithmetic operations, comparisons, and word/index operations are charged
   unit cost in the asymptotic theorem. Rational numerator/denominator growth is
   not bounded by the arithmetic-operation count.

## Argument audit

### Baseline kernel

The leaf-elimination pivots `d_v` are positive for an SPD baseline. With
`t_v = -A0[v,parent(v)] / d_v`, the quadratic form factors as

    x^T A0 x = d_root x_root^2
               + sum_{v != root} d_v (x_v - t_v x_parent(v))^2.

Independent innovation variables in this factorization give the covariance
formula implemented in `TreePrecision.covariance`. If `g_v` is the product of
`t` factors from the root and `V_v` is the variance propagated from the root,
then, for `z = LCA(u,v)`,

    Q0[u,v] = (g_u/g_z) (g_v/g_z) V_z.

Nonzero tree couplings ensure that each `g_z` is nonzero in exact arithmetic.
The determinant is the product of the elimination pivots. The implementation
uses an iterative traversal and an Euler-tour sparse table, so it does not
assume a balanced baseline tree or consume recursion depth proportional to its
height.

### Core size and attachment support

The root and all endpoints of currently changed matrix coordinates are pinned.
Closing those pins under LCA produces at most `4k+1` core vertices. The component
of any noncore vertex in the tree after deleting the core has at most two core
boundary vertices.

The predecessor and successor of a query vertex in DFS order identify its
deepest LCA with a core vertex. This locates its one- or two-vertex boundary in
`O(log(k+2))` comparisons, with a constant number of baseline LCA queries.

For boundary `B`, the conditional coefficients are

    h_x[B] = Q0[x,B] inverse(Q0[B,B]).

The inverse here has dimension at most two. It exists because `Q0[B,B]` is a
principal block of an SPD matrix. The implementation correctly uses the actual
query vertex `x`, including when it lies on a hanging branch. In a generic tree
precision matrix, replacing `x` by its projection onto the core subtree would
be incorrect.

### Readout identity

Every changed matrix entry has both endpoints in the core. Therefore all blocks
involving eliminated vertices remain equal to their baseline blocks. Block
inversion gives

    Q[x,y] = Q0[x,y] + h_x^T (K - Q0[S,S]) h_y,

where `K = Q[S,S]` is the current inverse restricted to the core. Each attachment
has at most two nonzero coordinates. Consequently an inverse-entry read requires
at most four core entries, and a contrast quadratic form requires at most
sixteen.

The baseline term retains the residual covariance of eliminated components.
This handles query vertices on the same compressed path or in the same hanging
branch without a missing cross term. The root remains an ordinary matrix
coordinate in the generic SPD implementation.

### Core expansion, update, and shrink

Adding one pin to an LCA-closed core adds that pin and at most one new LCA. Thus
a two-vertex update expands the core by at most four vertices. The implementation
reconstructs their covariance rows using the old core and the readout identity;
it does not run a fresh factorization of the whole baseline matrix.

For update coordinates `U`, let `P = Q[U,U]`. The updated matrix is SPD exactly
when

    inverse(P) + Delta

is SPD. This follows because `inverse(P)` is the current precision Schur
complement onto `U`. For dimension two, the leading-entry and determinant tests
are sufficient and necessary. This is an atomic final-state test, not a sequence
of tests on potentially invalid intermediate matrices.

The update uses

    W = inverse(I + Delta P) Delta,
    K_new = K - K[:,U] W K[U,:].

This form does not require `Delta` to be invertible. It supports rank-one
blocks, singular blocks, and indefinite off-diagonal update blocks whenever the
final matrix is SPD. The matrix `W` is symmetric algebraically, even though
`I + Delta P` need not be symmetric.

After exact restorations remove pins, the correct shrinking operation is a
**principal submatrix restriction of the stored inverse matrix**. That is the
inverse of the new Schur complement. The implementation performs this operation,
rather than incorrectly treating the stored matrix as a principal precision
matrix.

The determinant multiplier is `det(I + Delta P)`. It is positive for an accepted
update. The multiplier can be computed in constant dimension.

## Complexity audit

| Component | Reviewed cost and qualification |
| --- | --- |
| Baseline preprocessing | The supplied implementation uses `O(n log(n+1))` words and combinatorial work for its Euler-tour sparse table, plus `O(n)` exact arithmetic operations for factorization and kernel summaries. It does not implement the optional linear-space LCA refinement. |
| Inverse-entry query | `O(log(k+2))` comparisons and a constant number of exact arithmetic operations/core reads. Both baseline kernel access and dense core access are constant time in the model. |
| Contrast/transfer query | The same asymptotic bound; at most four attachment coordinates per contrast. |
| Accepted update | Rebuilding/sorting metadata costs `O((k+1) log(k+2))`; copying and updating the dense core costs `O((k+1)^2)`. The former is dominated by the latter. No preprocessing proportional to `n` is performed per update. |
| Rejected update | A constant number of queries plus a constant-dimensional SPD test; no version is changed. |
| Persistent allocation | New core arrays have `O((k+1)^2)` entries. They are immutable tuples when exposed as a version. Old versions are not modified. Metadata and active deviations have no larger asymptotic size. |
| Fork/determinant read | Constant time: a fork reuses the immutable version, and the determinant is cached. |
| Diagnostic dense materialization | Outside the fast API. It explicitly materializes an `n` by `n` matrix; any entry-search overhead belongs to this diagnostic routine and not to the main theorem. |

The update parameter can be taken as the larger of the parent and child active
counts. One atomic update changes at most three active coordinates, so this is
equivalent up to constants to using either count with an added constant.

The `Work` object records selected structural quantities, including binary
search steps, core reads, and dense core cell counts. It is not a complete
arithmetic instruction counter, a bit-complexity measurement, or a wall-clock
performance model.

## Edge cases reviewed

- A one-vertex baseline, where the root is the entire core.
- A nonzero root index and a baseline with both positive and negative nonzero
  off-diagonal couplings.
- Updates whose endpoints are already in the core, are new pins, or cause a new
  LCA to appear.
- Query vertices in a one-boundary component, a two-boundary component, on the
  same compressed path, or in the same hanging branch.
- Singular/rank-one update blocks, including electrical conductance changes.
- Atomic off-diagonal updates whose final state is SPD even though a careless
  decomposition into other updates would not preserve SPD at intermediate
  states.
- Exact restorations that remove matrix deviations, core vertices, and LCA
  vertices, including return to the baseline core.
- Failed SPD updates leaving the original and all sibling versions unchanged.
- The distinction between a principal inverse block and the inverse of a
  principal precision block.
- Electrical edge deletion that disconnects the graph: the SPD criterion rejects
  it. A connected graph can remain admissible after deleting a baseline-tree
  edge if inserted edges provide a replacement connection; the generic matrix
  theorem remains applicable.

## Additional independent executable check

A targeted review check used a seven-vertex tree with signed off-diagonal
couplings and root index 6. It constructed the baseline, a new off-tree entry,
a two-vertex symmetric block, and a restoration. All 49 inverse entries in each
of the four retained snapshots—196 exact entries in total—matched a separate
Fraction-based Gauss-Jordan inverse of the explicitly materialized matrix.
A deliberately non-SPD diagonal assignment was rejected.

The same check confirmed that noninteger baseline edge endpoints and a NaN
floating-point baseline are rejected by the revised constructor. This check is
small and targeted; the artifact's dedicated test suite provides broader
coverage. Neither finite testing nor this review establishes formal correctness
by itself.

## Input and numerical caveats

- Vertex identifiers are integer indices. Noninteger values must not be silently
  truncated into a different vertex. The revised baseline constructor preserves
  the input identifiers until validation, and checks the root type/range.
- The public version operations validate vertex ranges, block dimensions, and
  block symmetry. Baseline low-level helpers are used with already validated
  indices inside the implementation.
- Exact mode uses Python `Fraction`. Supplying an integer or `Fraction` preserves
  that exact rational value. Supplying a Python `float` preserves the exact
  rational represented by that **binary floating-point value**, which may differ
  from an intended decimal. Use integer ratios, `Fraction`, or rational strings
  when that distinction matters.
- Nonfinite floating-point inputs are rejected. This does not make float mode a
  stable numerical solver: intermediate products can underflow or overflow,
  cancellation can corrupt small Schur complements, and near-singular SPD
  decisions can be unreliable. In particular, baseline path products can
  underflow even when the mathematical covariance exists.
- The optional float mode is an experimental benchmark path. It is not evidence
  for the exact-arithmetic theorem or a certified production numerical method.
- `Version` is frozen and its stored arrays are tuples. The shared
  `TreePrecision` baseline must be treated as read-only by callers; the methods
  never modify it, but Python does not prevent deliberate attribute rebinding.
  Directly constructing inconsistent `Version` records also bypasses the
  supported factory/update invariants.

## Research-status qualification

The review supports the internal argument for this proposed data-structure
contract. Its ingredients—tree Gaussian elimination, Schur complements,
harmonic extension, virtual trees, low-rank inverse updates, and the determinant
lemma—are established tools. The claimed contribution should be their precise
combination into a persistent index measured by current deviations, with
logarithmic-size boundary location and constant-size readout. This review does
not establish that the result has never appeared in prior literature, and does
not establish a matching lower bound or optimality among all data structures.
