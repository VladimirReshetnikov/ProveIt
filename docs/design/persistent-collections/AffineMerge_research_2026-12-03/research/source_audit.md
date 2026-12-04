# AffineMerge: source audit and contribution boundary

Research review dated **3 December 2026** (America/Los_Angeles).

This audit records the sources inspected while designing AffineMerge, an exact
persistent array representation whose positional regions carry affine functions
of an immutable anchor value, with finitely many exceptional anchor values.
Its central target is three-way merge and compact conflict indexing after dense
but algebraically simple edits.

The audit establishes the relationship to the inspected sources. It does not
establish worldwide historical priority or a lower bound against every possible
data structure.

## 1. Frozen repository snapshots

| Repository | Inspected revision |
| --- | --- |
| [Durable7](https://github.com/VladimirReshetnikov/Durable7/blob/6ca5902dba08d1b8eab5892274f8fcdf875ca73c/README.md) | `6ca5902dba08d1b8eab5892274f8fcdf875ca73c` |
| [ProveIt design catalog](https://github.com/VladimirReshetnikov/ProveIt/blob/24f42d98fabb807ffd0478e2d2f38bae2425bec3/docs/design/README.md) | `24f42d98fabb807ffd0478e2d2f38bae2425bec3` |

The ProveIt directory was reorganized during the review. Initially it contained
45 unpacked designs and eleven ZIP archives. The pinned revision unpacks the
same eleven packages, giving **56 designs** across twelve named families and
one standalone design. All final links use the pinned unpacked paths. The
catalog and the eleven new package READMEs/abstracts were inspected; the
closest manuscripts listed below were read in full.

The machine-readable source manifest records exact Git blob identifiers,
persistent URLs, and the read scope for external papers. The separate design
inventory records all 56 catalog entries with exact paper paths and source links.

Most numerical fast-algebra bounds in the ProveIt catalog depend on recently
claimed matrix-multiplication or counting inputs. AffineMerge's affine-root
arguments, occurrence-list counting, and persistent interval representation
do not use those inputs.

## 2. Durable7: existing capabilities and the remaining gap

### Persistent range-update sequences

Durable7's [normative range-update contract](https://github.com/VladimirReshetnikov/Durable7/blob/6ca5902dba08d1b8eab5892274f8fcdf875ca73c/src/CSharp/docs/FingerTree/range-update-sequence.md)
and [semantic contracts](https://github.com/VladimirReshetnikov/Durable7/blob/6ca5902dba08d1b8eab5892274f8fcdf875ca73c/docs/reference/semantic-contracts.md) already describe
immutable lazy range actions over an implicit AVL sequence. Whole-sequence
actions take constant time, and proper-range operations have logarithmic
boundary work. A cached monoid summary is updated through a lawful action.
Affine addition, multiplication and assignment are established examples.

AffineMerge does not claim to invent these update costs, lazy tags, persistent
balanced trees, or scalar affine composition. Its additional question is how
to combine three large, differently transformed versions and retain an exact
conflict index without inspecting every changed coordinate.

### PersistentRunDeltaVector and PersistentDeltaMap

The [run-delta vector proposal](https://github.com/VladimirReshetnikov/Durable7/blob/6ca5902dba08d1b8eab5892274f8fcdf875ca73c/docs/proposals/persistent-run-delta-vector-2026-07-29.md)
maintains the exact maximal contiguous runs of positions different from one
checkpoint. It offers output-linear run discovery, point edits, constant-time
checkpoint/rollback, and selective acceptance/reversion of a known hunk. It
explicitly excludes unrelated-branch merge, arbitrary rebase and range
assignment from that interface.

The [delta-map proposal](https://github.com/VladimirReshetnikov/Durable7/blob/6ca5902dba08d1b8eab5892274f8fcdf875ca73c/docs/proposals/persistent-delta-map-2026-07-25.md)
maintains first-before/final-after net changes for one checkpoint, canceling
changes when a key returns to its checkpoint value. Its comparison is carefully
scoped; it does not promise arbitrary-version confluent merge.

AffineMerge uses a different compression parameter. One exception key denotes
**every occurrence of an anchor value inside a positional region**, potentially
many nonadjacent coordinates. A merged result remains in this representation
and may itself serve as the base for later merges. This is not a claim that
run-delta vectors are generally inefficient: their coordinate-run contract
serves different workloads.

### Merkle search trees and existing three-way merge

The [frontier structure catalog](https://github.com/VladimirReshetnikov/Durable7/blob/6ca5902dba08d1b8eab5892274f8fcdf875ca73c/docs/reference/frontier-structure-catalog.md)
documents shipped Merkle search trees with typed three-way merge, content-based
equality, synchronization, and conflict handling. Equal aligned blocks can be
pruned; topology-changing edits can require ordered subtree comparison.

It would therefore be incorrect to describe three-way merge or
history-independent equality as absent from Durable7. AffineMerge's intended
advantage is narrower: unequal numerical regions that have compact affine
descriptions and finite anchor-value exceptions can be merged and counted
algebraically even when their changed-coordinate sets are dense.

## 3. Closest ProveIt designs

| Inspected design | Existing result relevant here | AffineMerge's distinct scope |
| --- | --- | --- |
| [Persistent Mosaic Gram](https://github.com/VladimirReshetnikov/ProveIt/blob/24f42d98fabb807ffd0478e2d2f38bae2425bec3/docs/design/inner-product-indexes/persistent_mosaic_gram_2026-12-03/paper.tex) | Affine views of immutable dictionary-row fragments; range edits/copies; moment formulas; simultaneous cross-version traversal with structural stopping rules | Finite **value** exceptions, three-input merge closure, and exact conflict counts instead of pairwise numerical products |
| [OrbitRope](https://github.com/VladimirReshetnikov/ProveIt/blob/24f42d98fabb807ffd0478e2d2f38bae2425bec3/docs/design/inner-product-indexes/OrbitRope_research/paper.tex) | Arbitrary offsets, reversals, affine actions, and a sparse correction representation for touched **coordinates** | Fixed coordinates and a common anchor; repeated occurrences of one exceptional value are handled together |
| [Affine Tracks](https://github.com/VladimirReshetnikov/ProveIt/blob/24f42d98fabb807ffd0478e2d2f38bae2425bec3/docs/design/string-indexes/affine_tracks/affine_tracks.tex) | Exact unknown-affine equality/LCP; minimum piecewise-affine partition; editable point tracks | Uses explicit value-transform descriptions to compile a three-way predicate, rather than discovering affine equivalence |
| [Content-Defined Fingerprint Rope](https://github.com/VladimirReshetnikov/ProveIt/blob/24f42d98fabb807ffd0478e2d2f38bae2425bec3/docs/design/persistent-collections/content_defined_fingerprint_rope/paper/cdfr_paper.tex) | Literal content comparison and content-defined diff using probabilistic fingerprints | Exact arithmetic conflict semantics with no fingerprint collision assumption |
| [PatchForest / PatchFold](https://github.com/VladimirReshetnikov/ProveIt/blob/24f42d98fabb807ffd0478e2d2f38bae2425bec3/docs/design/tree-structured-counting/patchforest_2026-12-03/README.md) | Sparse current coordinate deviations from a fixed monoid baseline; interval reset and same-position cross-version copying | Finite value classes and three-way merge of dense transformations; not merely sparse coordinate overlays |

### Why Mosaic Gram is especially close

Mosaic Gram already separates a core sequence from an outer affine view and
stores its first two moments. When two views share a core, their inner product
is obtained from the core's moments without descending. This part of an
affine-aware array is established in the supplied collection.

The manuscript explicitly calls its refinement frontier **structural** and
does not perform a general semantic equivalence test. Its sparse correction
bound counts touched coordinates, not all semantic cancellations. Its stated
exclusions include general confluent merges.

AffineMerge's local descriptor algebra supplies a different stopping
certificate. Three affine defaults can disagree at almost every coordinate,
yet their equality predicates change only at a bounded set of anchor values.
This suffices to represent the conflict set and merged output without testing
each coordinate.

### Why Affine Tracks must still be credited

Affine Tracks already proves that greedy affine-LCP decomposition yields the
minimum number of affine pieces, with a dynamic logarithmic cost per piece.
A new paper should not claim that piecewise affine comparison itself is new.
AffineMerge does not need this operation as a black box; it works with the
templates supplied by its own representation.

## 4. Primary external literature

The following works establish substantial ingredients and context. The read
scope is stated to avoid attributing unseen technical details to a source.

1. **Olle Liljenzin, _Confluently Persistent Sets and Maps_ (2013).**
   [Author abstract](https://arxiv.org/abs/1301.3388).
   Canonical hash-consed treaps skip equal subtrees and support
   conflict-detecting meld. The abstract states expected
   `O(m log(n/m))` commit/refresh work for `m` modifications and `n`
   items. This is the closest named persistent-map comparison. AffineMerge's
   parameter counts represented regions and exception values, which may be
   small while `m` is linear. Only the author abstract was used here; this
   audit does not infer a general lower bound from the quoted upper bound.

2. **Benjamin Farinier, Thomas Gazagnaire and Anil Madhavapeddy,
   _Mergeable persistent data structures_ (2015).**
   [Author-hosted paper](https://gazagnaire.org/pub/FGM15.pdf).
   Irmin provides persistent values with application-defined three-way merge;
   the paper develops mergeable queues and ropes and an explicit
   success/conflict interface. The PDF was retrieved and its interface and
   architecture examined. Mergeability and persistent application-specific
   conflict policies are established ideas.

3. **Sébastien Collette, John Iacono and Stefan Langerman,
   _Confluent Persistence Revisited_ (SODA 2012).**
   [Author abstract](https://arxiv.org/abs/1104.3045).
   This concerns a general pointer-model persistence transformation.
   It is background for sharing and combining versions, not a theorem that
   computes the domain-specific three-way result for free. Only the abstract
   was used in this review; AffineMerge proves its own operation costs.

4. **Scott Sanner and David McAllester, _Affine Algebraic Decision
   Diagrams (AADDs) and their Application to Structured Probabilistic
   Inference_ (IJCAI 2005), pp. 1384–1389.**
   [Proceedings record and manuscript](https://ijcai.org/proceedings/2005/181).
   Affine edge labels and canonical compact representations of additive and
   multiplicative structure are longstanding. The paper's record and extracted
   manuscript were inspected. AffineMerge claims neither affine sharing nor
   symbolic piecewise function representation as an isolated invention.

5. **Aaron Son, _Cell-level Three-way Merge in Dolt_ (2020).**
   [Primary engineering description](https://www.dolthub.com/blog/2020-07-15-three-way-merge/).
   Dolt streams differences from an ancestor in key order and resolves rows
   at cell level. A cell conflicts when both branches change it to different
   values. This is a concrete comparator for materialized difference streams,
   not a lower bound for every versioned database or all future Dolt versions.
   The full article was read.

6. **Sanjeev Khanna, Keshav Kunal and Benjamin C. Pierce,
   _A Formal Investigation of Diff3_ (FSTTCS 2007), pp. 485–496.**
   [Author-hosted paper](https://www.cis.upenn.edu/~sanjeev/papers/fsttcs07_diff3.pdf).
   The paper analyzes alignment and reconciliation of list-structured states.
   AffineMerge assumes a fixed shared coordinate domain, so it does not solve
   text alignment, arbitrary insertions/deletions, or the subtleties of general
   diff3 alignment. The PDF was retrieved and its introduction and semantics
   inspected.

7. **Marcelo Sousa, Isil Dillig and Shuvendu Lahiri,
   _Verifying Semantic Conflict-Freedom in Three-Way Program Merges_ (2018).**
   [Author abstract](https://arxiv.org/abs/1802.06551).
   This work verifies a property of program behavior. AffineMerge's
   pointwise numerical conflict predicate is much narrower. A conflict-free
   array merge is not a claim that downstream application behavior is safe.
   Only the abstract was used here.

## 5. What the proposed result adds

For an anchor array `A`, an interval descriptor denotes a function
`f(A[i])`, where `f` is affine except at finitely many input values.
On a common positional region, let `K` be the union of the three input
exception sets.

- The left-preferred three-way output is again affine plus at most
  `|K|+1` exceptional values.
- The exact conflict predicate is a default bit with at most
  `|K|+3` exceptional values.
- Sorted occurrence lists for the immutable anchor turn these value
  predicates into exact interval counts.
- The output is a normal retained version, so the same proof covers later
  updates and repeated merge generations, including a previously merged base.

These are direct algebraic and data-structure proofs. The improvement is over
specified coordinate-expanding or changed-key-stream implementations on dense
algebraically simple workloads. When the number of positional regions or
stored value exceptions is large, the parameterized bound may approach or
exceed a scan. Reporting every conflict still costs at least its output size.
The design does not claim automatic reconciliation of incompatible edits:
the selected branch policy determines provisional values while the conflict
mask remains explicit.

No inspected source states this exact combination of finite-value exception
closure, occurrence-indexed three-way conflict counting, and persistent
interval operations. The comparison is evidence for a scoped construction
contribution, not proof of first discovery or global optimality.

