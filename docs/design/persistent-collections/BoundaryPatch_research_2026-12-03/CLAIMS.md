# Claim map and limits

| Claim | Paper | Executable evidence |
| --- | --- | --- |
| Total literal-template boundary count 2(q-1) | Template-pool lemma | Baseline.build; templates_sharing test; scaling records |
| Exact splice with two seam repairs | Exact splice lemma | boundary_avl.splice; all 21,504 length-five splices |
| Deterministic logarithmic edits | Persistent splice proposition; payload section | AVL join/split and aligned value tree; counted edits |
| Exact mass and one-descent select | Alternating summary, prefix mass, select proofs | prefix_mass, select_one; all short bit masks |
| O(r+1) maximal-run reporting | Boundary-count lemma and run-query section | iter_runs, select_run; explicit run oracles |
| Branch-safe persistence and aligned copies | Joint correctness proposition | 6,000 full-array edits; historical rechecks |
| Whole prepared paint O(1) | Main table and shared-template witness | Identity-sharing assertions; zero AVL/Mixed allocations |
| O(n+U log(n+2)) retained words | Space accounting within one baseline family | Immutable nodes; constant-number path-copy primitives |
| Linear materialization | Payload representation | Explicit-stack values iterator; all dense oracle checks |
| Fixed weighted mismatch mass | Extension section | Theoretical only; no weighted prototype |
| General precompiled predicates | Extension section | Theoretical compiler contract only |

## Proven improvement and what it compares

The exact complete interface combines logarithmic literal paints/restores/aligned
copies with a continuously maintained output-optimal dirty-run index. Durable7's
RunDeltaVector already has optimal reporting but no bulk literal assignment. A
point-edit adapter performs length-many operations; an explicit eager run index
without precompiled patterns must create length-many records on alternating
examples. These are declared comparator interfaces and representations, not a
lower bound on all known data structures. A conventional lazy value tree already
paints efficiently; range painting alone is not the novelty claim.

## Assumptions

Immutable fixed reference, identical baseline identity for copies, aligned
coordinates, immutable integer atoms in the executable, and unit-cost machine
words in the theorem. Sorted-palette compilation is O(n log(n+2)); dense declared
palette size S gives O(n+S). Prepared literals account for lookup before O(1)
whole painting. History bounds charge each new reference family separately.

## Deliberate omissions

No arbitrary-offset copy, length-changing edits, current-value affine transforms,
general three-way merge, arbitrary cross-version equality, O(1) rebase, succinct
bit-space claim, production latency comparison, formal proof-assistant check,
or actual Durable7 repository integration.

## Counter meanings

AVL Stats: nonempty-node inspections (a node can be inspected by several separate
primitives) and fresh AVL nodes. Payload counters: visited descriptor intervals
and fresh Mixed nodes. Version/Mask/Constant/PaintToken wrappers, Python runtime
instructions, and reference reclamation are excluded. Counters are frozen before
semantic verification and output enumeration. All reported counts come from the
included code; no external implementation was timed.

