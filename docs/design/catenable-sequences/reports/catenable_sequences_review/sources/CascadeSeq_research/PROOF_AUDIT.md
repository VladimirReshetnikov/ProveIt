# Proof and implementation audit

This is an internal research audit, not an external peer review or a formal
verification certificate. Its purpose is to expose the obligations that make
the claims reviewable and connect them to the delivered code and tests.

## Algebraic obligations

1. **Composition order.** compose(new, old, length) always means new after
   old. For numerical tags the resulting pair is (BA, B(P)p + d).
2. **Degree closure.** A path through channels c <= b <= a has degree at most
   (a-b)+(b-c)=a-c. Positional binomial degrees obey the same bound.
3. **Finite summaries.** The needed numerical jet order r+k is at most
   q-b+1; no unstored moment is silently read.
4. **Cut transport.** Right tags include the ORIGINAL left input's endpoint
   sums. In the semilattice policy the corresponding context is its total
   meet, and suffix scans transport context in the opposite direction.
5. **Singular tags.** Neither cut transport nor reversal attempts to invert
   a tag. The core can derive the original oriented input summary from the
   still-unmodified children.
6. **Reversal.** The numeric formula substitutes I-P and adds the finite
   endpoint correction. Merely swapping children with the old tag would fail.
7. **Arbitrary rings.** Integer binomial coefficients are mapped into the
   ring; no inverse of a small integer is required. Composite moduli are
   explicitly exercised.
8. **Singleton action.** The abstract policy includes a bounded-cost
   operation on an actual leaf value. This cannot be inferred solely from
   a possibly noninjective summary.
9. **Empty sequences.** Every action fixes empty. The core uses None as its
   empty root and does not apply nonempty endpoint formulas to it.

## Structural obligations

A branch represents pending(reverse^rev(left ++ right)). Its cache already
includes its pending action; its children's caches do not include that action.

Before a rotation changes a node's child boundaries, the node is exposed:
orientation is propagated, original oriented child summaries are captured,
and the restricted tags are installed on immutable child views.

Whole apply and reverse allocate at most one branch. They do not descend.
Tag shape is bounded, so a chain of previous operations does not become an
additional path.

AVL join has cost proportional to the height gap. For split, the partial
result height a is at most the old on-path child height, while its sibling's
height b is at least that old height minus one. Thus a <= b+1, and each
positive join height gap is charged to growth of the reconstructed output.
The charges telescope separately on both sides. Split is O(log n), not
O(log^2 n).

All node fields are frozen. Operations do not consume credits or mutate
shared subtrees, so persistent replay and self-catenation use the same
per-operation proof as an unshared tree.

## Independent executable checks

The numerical algebra oracle builds prefix arrays directly. The numerical
integration oracle evaluates each transformed expanded list and its endpoint
sums without calling the tested compose, restrict, reverse, or summary-action
formulas. Persistent operations are then checked against these lists.

The complete recorded run passed 15 unit-test groups. The detailed numeric
report is results/numeric_integration.json; the aggregate record is
results/validation_summary.json. The raw unittest output is
results/unit_tests.txt.

The semilattice tests exhaust all nonempty lists through length five over a
three-element ordered alphabet and fifteen selected mode/clamp tags, giving
81,675 pair-composition cases. Other meet policies are checked separately.

The integration histories contain singular overwrites, range transforms,
reversal, old-version reuse, shared repeated blocks, and every cut of chosen
adversarial examples. This specifically exercises the cases in which a
naive lazy-action augmentation would lose the boundary context.

## Review findings incorporated

- The abstract policy now explicitly requires singleton transformation.
- The split proof explicitly states the induction on output height.
- The paper distinguishes coefficient positions from their bit lengths.
- It specifies integer-indexed binomial drifts over positive-characteristic
  rings, rather than treating the residue of the index as sufficient.
- The numerical helper element() produces immutable canonical residues.
- The published bibliography omits an inconsistent article number from an
  author's prepublication metadata and retains the verified DOI.
- The contribution is not described as faster generic concatenation,
  constant-time explicit output, or a universal scalar integration structure.

## Remaining engineering work

Production implementations can avoid temporary query wrappers by carrying
inherited tags through descent. Finger-tree integration, broader measures,
sparse higher-dimensional tags, and formal verification are research and
engineering directions, not delivered guarantees.
