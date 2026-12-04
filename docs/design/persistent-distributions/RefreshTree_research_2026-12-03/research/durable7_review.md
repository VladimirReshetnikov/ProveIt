# Durable7 research audit

Reviewed through the GitHub connector on 2026-12-04 host time (2026-12-03 user time).

Pinned commit: `6ca5902dba08d1b8eab5892274f8fcdf875ca73c` (2026-08-09).

## Architecture

Nine semantically aligned ports (C, C++, C#, Haskell, Kotlin, OCaml, Python, Rust, TypeScript). Core families: CHAMP hash tries, Patricia integer tries, memoized lazy measured finger trees, RRB vectors, implicit AVL range-update sequences, Brodal–Okasaki heaps, priority-search queues, canonical zip-zip sorted sets, Merkle search trees. Most convenience APIs compose these substrates. New research-derived APIs are explicitly qualified as scoped syntheses, not historical-priority results.

## Relevant bounds already available

| Structure | Main bounds |
| --- | --- |
| Finger tree | Endpoint push/pop O(1) amortized under memoized full persistence; O(log n) worst case; concat O(log min(n,m)) amortized; index/split O(log n), with finger sensitivity |
| RangeUpdateSequence | Whole tag O(1); proper range tag/query, edit, split, concat O(log n) worst case; path copying |
| ReversibleDeque | O(1) reverse with structural orientation; other finger-tree bounds retained |
| BrodalOkasakiHeap | O(1) worst-case min/insert/meld, O(log n) delete-min |
| ContextualRankSequence | For fixed s-state event machine: O(s log n) event rank/select, contextual prefix, interior updates; O(s) amortized endpoint updates; O(s log min(n,m)) concat; O(sn) summary space |
| PersistentDeltaMap | O(log n) point operations; Θ(k+1) exact net changes against checkpoint; O(1) fork/checkpoint/rollback |
| PersistentRunDeltaVector | O(log n) point edit; Θ(r) maximal dirty-run descriptors; O(log n) accept/revert one entire run, independent of its length; O(1) checkpoint/rollback |
| PersistentMonotoneActionHeap | O(1) worst-case closed monotone action on all current priorities, including noninvertible clamps; later insertions unaffected; independently transformed heaps meld O(1); ordinary BO bounds retained |
| AncestralSliceQueue / BilateralAncestralDeque | Ancestry-restricted sequence: many O(1) handle operations; O(log M) shipped index/slice via Myers links; theoretical incremental level-ancestor backend makes scalar operations O(1) |
| PersistentAncestralConnectionForest | Union by size in fully branching persistent parent map; Find/Connected/Link/FirstConnected O(log n) under integer-key bounded-depth CHAMP; first connection read from edge timestamps, no lineage binary search |

## Primary repository paths

All links below should be pinned to the commit above in any paper.

- `README.md`
- `docs/reference/data-structure-catalog.md`
- `docs/book/durable7-data-structures.tex`, especially *Complexity at a Glance*, *Roads Not Taken*, and research-derived chapters.
- `docs/reference/frontier-structure-catalog.md`
- `docs/proposals/contextual-rank-sequence-2026-07-25.md`
- `docs/proposals/persistent-monotone-action-heap-2026-07-29.md`
- `docs/proposals/persistent-run-delta-vector-2026-07-29.md`
- `docs/proposals/persistent-delta-map-2026-07-25.md`
- `docs/proposals/persistent-ancestral-connection-forest-2026-07-29.md`
- `docs/proposals/ancestral-slice-queue-2026-07-25.md`
- `docs/proposals/bilateral-ancestral-deque-2026-07-25.md`

## Novelty traps and live opportunities

1. An O(1) catenable fully persistent deque alone is not new: the catalog cites Kaplan–Tarjan real-time deques (JACM 1999) with O(1) worst-case endpoint operations and catenation, rejected for implementation complexity.
2. O(log n) persistent array updates are not the best known general bound. The run-delta paper cites Dietz, *Fully Persistent Arrays* (http://hdl.handle.net/1802/5695), and Straka, *Fully Persistent Arrays with Optimal Worst-Case* (https://ufal.mff.cuni.cz/~straka/papers/2009-perarray.pdf): O(log log min(n,m)) worst-case lookup/update, O(n+m) space. Verify source before making a formal comparison.
3. Lifting a finite machine into a monoid and lazily tagging a heap are already explicit in the repo. A new proposal must add a substantive capability.
4. Interval overlap reporting currently has gap-sensitive bounds, not O(log n+k); priority-search queue reporting may visit v nodes. Standard geometric reporting structures already achieve neighboring output-sensitive bounds, so replacing these alone is library improvement, not novel research.
5. Persistent focused cursors expose a real cost boundary: a linear history may give amortized O(1) nearby edits, but b branches at an expensive boundary may cost O(b log n). Memoization/deamortization must be proved under branching, not assumed from a linear potential.
6. The repository's recent design pattern is to name a richer ADT, state an exact comparator family, provide a strict workload witness, and qualify novelty as a scoped synthesis. That is safer than claiming a universal lower bound from comparisons against unaugmented state-only representations.

## Candidate direction worth investigating

A structure for *cross-version semantic comparison under bulk actions* could add useful capabilities beyond these seven: e.g. recognizing whole transformed regions as equal/different and reporting semantic change intervals without scanning every payload. But ordinary path-sharing diff, hash-consing, lazy affine tags, and range-delta indexes are existing ingredients; parent must cross-check ProveIt's AffineMerge and related recent designs before pursuing. No novelty claim is established by this note.
