# Proof review: positional actions on an implicit catenable deque

**Final status.** The delivered implementation passed the complete semantic
suite and the targeted cold-history checks. The paper review found no remaining
conditional gap in the main catenable-deque construction. Its recommended
length-to-ring clarification, parameter-uniform algebra bounds, and direct
finite-frame corollary wording were incorporated. This document records an
internal research review, not external peer review or machine verification.

This is an internal mathematical and implementation review of the proposed
augmentation. It is not a machine-checked proof or an independent priority claim.

## Verdict

The augmentation can preserve the implicit catenable deque's persistent
amortized bounds. The defensible argument is a **sharing-preserving operational
simulation**, together with the original debit invariant scaled by the cost of
one decorated local step. Saying only that tags compose in constant time, or that
the raw cell is memoized, is insufficient.

The precise requirements are:

1. Action application and reversal allocate no new structural suspension and do
   not force an existing one. They retain the identical raw cell and replace one
   normalized constant-size view descriptor.
2. Forcing a raw cell has no dependence on the *external* view through which it
   was reached. It executes its originally captured computation once and caches
   that computation's constructor.
3. Exposing a view decorates only the bounded number of immediate fields of that
   constructor. It never recursively maps the constructor's descendants.
4. Every recursive structural computation remains suspended at exactly the same
   location as in the base algorithm. In particular, a deferred tail stays a
   deferred tail after actions or reversal.
5. Exact flattened lengths and summaries are accessible without forcing. The
   algorithm's size thresholds use structural item counts, not flattened lengths.

With these conditions, full branching and confluent reuse of arguments, including
`concat(q,q)`, are covered by the inherited analysis. There is no requirement that
two *new* branch-specific tail suspensions share a cell; the original algorithm
already creates those separately and charges them separately. It is the
*pre-existing* suspension graph that must remain shared across views.

## Source and exact base invariant

Chris Okasaki, *Purely Functional Data Structures*, CMU-CS-96-177, September 1996,
Section 8.5, Theorem 8.4 and Figures 8.5--8.6, printed pp. 121--124:

<https://www.cs.cmu.edu/~rwh/students/okasaki.pdf>

The constant-catenation representation is the five-field implicit catenable
deque, not the preceding three-field simple deque. Write a deep record as
`Deep(F,A,M,B,R)` and a full compound element as `CE(F,C,R)`. The base allowances
are

\[
 d_A=4[|F|>3]+[|R|>3],\qquad
 d_B=[|F|>3]+4[|R|>3],\qquad d_C=4.
\]

The proof bounds the discharged/passed debits of catenation by four and those of
tail/init by five, in normalized units of local work. These are not literal
wall-clock operation counts. They need multiplication by the constant cost of a
decorated local operation and by any base-deque implementation constants.

The invariant is exactly symmetric under

\[
 (F,A,M,B,R)\longmapsto
 (\operatorname{rev}R,\operatorname{rev}B,\operatorname{rev}M,
  \operatorname{rev}A,\operatorname{rev}F).
\]

Indeed the transformed allowance for A equals the original allowance for B, and
vice versa. A compound middle still has allowance four. Therefore constant-time
orientation views introduce no new debit obligation and simply exchange the two
roles. A value action changes no structural count at all.

## Representation contract

Use a view of the conceptual form

`View(cell, orientation, action, flat_length, summary)`.

An eager bounded-arity constructor can serve as a ready cell. A cell may contain
child views which already incorporate *earlier* structural operations' actions;
those children are immutable parts of the cell's fixed meaning. “Raw” must not be
read as “all its descendants have identity tags.” It means that its meaning and
cached result are independent of the particular external action/orientation
currently wrapped around it.

The one normalized descriptor replaces a chain of wrappers. The logical
flattened sequence determines the current coordinate origin; no global index is
written into a raw node. The action can be represented, for a sequence of length
n, by

\[
 y_i=a x_{\rho(i)}+p(i),\quad
 \rho(i)=i\text{ or }n-1-i.
\]

Composition and restriction are polynomial translation/reflection operations of
bounded degree. The action and reversal must have one agreed composition order.

`expose(view)` first calls `force(view.cell)`. It then computes the logical order
of the constructor's immediate fields and applies to each field the restriction
of the external descriptor on that field's logical flattened interval. Child
offsets are prefix sums of **flattened lengths**. The field count is bounded, so
all this is constant work for fixed degree.

Reversing a deque of compound elements reverses both the order of compound
elements and each compound element's flattened contents. The same holds for
ordinary-deque nodes containing nested pairs. Treating those compound payloads
as irreversibly atomic is a semantic error.

The raw cell's pending program executes in its captured orientation. For
example, a stored `tail` is forced as that `tail`; an outer reverse does not turn
its code into a newly allocated `init` suspension. Only the cached constructor
is viewed in the opposite logical orientation afterwards.

## A precise compiler theorem

Fix a degree bound d and the moment order required by the implementation. Let
C(d) bound:

- composing or restricting one descriptor;
- applying it to one scalar or one fixed-size summary;
- computing a constructor summary from its immediate children;
- exposing the immediate fields of one already-available constructor.

Assume the underlying implicit catenable-deque implementation has a
sharing-aware debit proof for arbitrary persistent/confluent histories, with
total base evaluation cost at most K(P+I), where P is the number of structural
public operations and I is the cost of creating any initial structures. Its
local cost model counts pattern inspections, constructor allocation, memo-cell
force checks and first evaluations, and elementary underlying-deque calls.

Suppose the decorated program satisfies the five requirements in the Verdict
and has the following erasure property: after erasing numerical descriptors and
summaries but retaining logical orientations, every local decorated structural
step corresponds to a bounded number of base steps; raw-cell identities and
first-force versus already-forced status are preserved. An action-only or
reverse-only step erases to an identity/view step and costs at most C(d).

Then a history with P structural calls and A action/summary/view calls has total
cost

\[
 O(C(d)(P+A+I)).
\]

The space allocated over the history obeys the corresponding bound in the
pointer/arithmetic model. A single removal can still perform a cascade; this
theorem is amortized, not worst-case real-time.

### Proof

Attach to every raw suspension the base proof's debit obligation, scaled by a
constant at least C(d). An action preserves its raw cell and all item counts, so
its debit assignment is unchanged. Reversal exchanges the symmetric A/B and
left/right roles, so the same assignments remain valid. Neither operation
creates structural work debt.

When a structural call exposes a record, its extra coordinate and summary work
is bounded by C(d) times the base local-inspection cost. Every new structural
suspension and every decrease in an allowance occur at a corresponding base
transition. The base proof therefore pays the scaled work through the same
constant number of discharged/passed debits. If a shared old cell is first
forced through one branch, it is memoized for all branches. Later tagged views
may perform fresh bounded decoration, but that is charged to their own base
inspection steps; they do not reevaluate the old suspension. The published
argument already counts fresh branch-specific update suspensions. Summing the
scaled argument and the direct costs of A view calls gives the stated bound.

This proof charges **every local record exposure**, not just first-time cell
evaluations. Counting only first-time force events would miss repeated
branch-local tag propagation, although that propagation is harmless when
charged correctly.

## Summary maintenance must not cause hidden forcing

The proposed polynomial moments have an advantage over an arbitrary
noncancellative monoid: deletion can be summarized algebraically. If a logical
prefix block P of flattened length w is removed from Q=P·R, its summary is
already known once its handle is returned by the base endpoint primitive.
Subtract the appropriately concatenated prefix contribution, then translate the
remaining moments from old coordinates i+w to new local coordinates i. This is
fixed-dimensional linear algebra. It does not require the new remainder
suspension to be forced.

This step needs to be explicit in the code and paper. “Recompute the summary by
reading the result of the deferred tail” destroys the intended evaluation
discipline. For nested catenable deques, the removed item may have flattened
length w much greater than one. Use w, not the structural item count one.

Polynomial assignment (a=0) is safe: action inversion is never needed. Before
inserting a new element, expose the old root and distribute its pending action
to its existing fields; rebuild with an identity external action and the new
element outside the old transformation.

## Underlying ordinary deque

The ordinary deque D used for F/M/R must also satisfy the same augmentation
contract. Using a strict two-list deque with linear-use amortization is not
enough. A lazy implicit deque of 1--3 digits and paired elements is suitable if
its own memo cells, deferred carries/borrows, cached flattened sizes, and
descriptor distribution meet these requirements.

If D has only amortized O(1) operations, explain composition of the analyses:
first count the catenable skeleton's logical D calls in a unit-cost-D model;
then apply D's persistence-safe bound to their actual history. No free initial
large D can be introduced. New D values must arise through charged D operations
or bounded-size construction. The total number of actual D calls is bounded by
the skeleton's charged local work. Its extra cost can be absorbed by scaling the
outer constant. A worst-case O(1) D implementation makes this modularity simpler
but is not necessary if the nested accounting is stated correctly.

## Adversarial cases the implementation should exercise

1. **Many differently acted branches of one cold deque.** From the same retained
   q, create k different actions and remove from the same dangerous end. All
   versions must reuse the old raw memo cells. Fresh branch update cells are
   expected, but old cell first-evaluation counts cannot multiply by k.
2. **Alternating actions and reversal with no edits.** A long sequence of such
   calls must retain a bounded-depth descriptor. The eventual endpoint read
   cannot traverse a chain of action/reverse thunks.
3. **Self-catenation followed by a position-dependent action.** In q·q, the two
   references to q receive different offsets. They share raw cells but must not
   share a mutable external tag or offset.
4. **Noninvertible action then insertion.** Assign all old entries to a
   polynomial (a=0), then push an unrelated value. The inserted value must remain
   untouched by that old action.
5. **Unequal flattened block lengths.** Use compound elements with very
   different lengths. All child offsets, suffix shifts, and deletion updates
   must use flattened length rather than number of compound items.
6. **Coordinate origin after deletion.** Starting with [0,0,0], add i to get
   [0,1,2], remove the front to get [1,2], then add the new local i to get [1,3].
   An old tag is rebased when its prefix disappears; a new action starts at zero.
7. **Reverse an unforced structural result.** Perform a catenation/tail that
   leaves suspended work, reverse it and force from both orientations in
   independent branches. Each old cell must be evaluated once and contain a
   result independent of which orientation reached it first.
8. **Summary-only reads.** Following many suspended concatenations/actions,
   request all supported whole-deque moments. No raw structural cells should be
   forced by these summary reads.
9. **Retained source unchanged.** At every stage compare all retained versions
   against explicit sequences, including sources sharing the same raw cell
   under different offsets and reversals.

## Concrete failure patterns to exclude

- `apply(t,q) = Lazy(lambda: recursively_map(t,force(q)))`.
- Creating one new mirror suspension per call to reverse, especially without
  cancellation of double reversal.
- Memoizing `expose(view)` into the raw cell; the cached value then depends on
  which tagged branch forced it first.
- Keeping an unbounded stack/list of pending actions.
- Eagerly translating an entire arbitrary-length ordinary deque to move an
  action past its root.
- Eagerly forcing a recursive tail merely to obtain its exact measure.
- Calling the underlying base algorithm directly on opaque tagged handles
  while bypassing the required logical-field accessors.
- Advertising per-operation worst-case constant time from an amortized proof.
- Advertising ordinary machine time independent of degree, coefficient bit
  length, or the number of bits in a potentially exponentially long shared
  sequence. State an arithmetic-operation model or a bounded-word/modular
  instantiation explicitly.

## Recommended wording in the paper

“Our action layer preserves the identity of every pre-existing memoized
structural computation. It performs bounded work on each record inspected by
the implicit deque algorithm and leaves the locations of all recursive
suspensions unchanged. The symmetric debit invariant therefore transfers after
a constant rescaling. Different acted views share structural evaluation but
retain separate normalized coordinate descriptors.”

Do not replace that argument with the less precise sentence “Memoization makes
the amortized bound hold under persistence.”

## Repository priority boundary

The APFT source at
`ProveIt/docs/design/persistent-collections/acted_persistent_finger_tree/paper/apft_paper.tex`
explicitly suggests position-dependent arithmetic-progression actions and a
semidirect-product treatment of reversal as future work (line 354 at the reviewed
snapshot). It does not supply the construction or its proof. The new paper
should cite that motivation and distinguish its realized positional-action,
moment, and constant-catenation combination from this earlier suggestion.

## Audit of the implemented reference

I subsequently reviewed `positional_catenable_deque/src/pcd.py`, including the
revised explicit `_NeedCell` force driver. The semantic correspondence is good:

- `_act` preserves `q.cell` and composes the descriptor into one `Tag`.
- `_parts` rebases by `part.summary.n`, while `_ddeep` and catenable thresholds
  use `items` for immediate structural counts.
- `_dsnoc`/`_csnoc` reverse the inserted compound payload before front insertion
  and reverse the result, restoring its original internal order correctly.
- `_dlast`/`_clast` undo the payload reversal from the reversed parent view.
- `_delay` receives its exact summary independently of its closure.
- `remove_prefix` and `remove_suffix` implement moment cancellation and coordinate
  translation without consulting a shape cell.
- `Cell.force` publishes a constructor only after its captured computation and
  its own resulting descriptor have been exposed successfully; it does not cache
  the external caller's view.

The original recursive force implementation failed on a cold 511-element build
followed by traversal, owing to Python recursion depth. The revised iterative
dependency driver fixes this engineering defect. I independently checked cold
forward and reversed drains at lengths 511, 1024, and 2048 using degree and moment
degree zero; all returned the expected sequences.

The driver's bounded-retry argument needs one additional property: a local
closure must not allocate a fresh pending dependency and then force that fresh
cell before returning. Otherwise restarting the closure can recreate a new
dependency indefinitely. The inspected algorithms satisfy this property:

- `_dcons` and `_dtail` return newly suspended middle work without demanding it.
- `_replace_head` composes tail with cons at a safe front digit.
- `_short_left`/`_short_right` inspect a short operand of at most three items;
  updates of the other operand do not demand a newly created middle.
- `_ctail` only uses a front remainder as the short operand when that remainder
  has two items, and otherwise returns its updated buffer directly.
- The mirrored `_ccat` case recurses once into the opposite, nonmirrored case.

Thus each unmet dependency comes from a stable input cell, and each local closure
has a constant number of such demands. Its reexecutions add only a constant
factor of work and abandoned temporary allocations. `thunk_attempts` records
those attempts; `thunks_forced` records successful cache publications.

The explicit evaluation stack can be linear in a cold history's dependency
depth. No logarithmic auxiliary-stack or worst-case per-removal bound should be
claimed. This does not harm the stated amortized work/space bound.
