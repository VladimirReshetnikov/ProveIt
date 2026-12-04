# Suggested integration with Durable7

This is a design note, not a completed integration or pull request.

## Placement and public surface

A practical first implementation is a separate fixed-length collection,
`ContextualDifferenceIndex`, alongside `ContextualRankSequence`. Keeping a
separate type makes the stronger source-canonicality requirement and the
fixed-alignment contract explicit. The existing finger tree should continue
to provide its insertion, deletion, catenation, and endpoint operations.

The common machine policy supplies a finite state count and a pure
`Step(state, token) -> (nextState, outputLabel)` operation. Freeze or copy its
transition/output tables before constructing any source nodes. Output labels
require stable exact equality. A source version is an immutable arena/root
handle. A comparison view binds two versions and two entry states.

Recommended operations map directly to the prototype:

| Operation | Meaning |
|---|---|
| `Build(tokens)` | Import a word into the arena |
| `SetItem(version, index, token)` | Persistent point assignment from any retained version |
| `SourceEqual(a, b)` | Exact equality within the arena |
| `FinalState(version, initialState)` | Root-table state read |
| `Compare(a, b, initialA, initialB)` | Prepare a reusable mismatch view |
| `view.Count` | Number of unequal annotation labels |
| `view.Rank(end)` | Count in `[0,end)` |
| `view.CountRange(start,end)` | Count in `[start,end)` |
| `view.Select(ordinal)` | Position of a zero-based mismatch ordinal |
| `view.First` | First mismatch, or no result |
| `view.Positions()` | Every changed input position |
| `view.Runs()` | Maximal half-open changed intervals |

## Representation

Use integer node handles and contiguous arrays for the state functions and
pair-state matrices. For symmetric Hamming disagreement, triangular storage
and an implicit zero diagonal are possible, though a full matrix is simpler.
The exact unique-table keys are token IDs for leaves and ordered child IDs for
branches. Never replace these keys with equality of the node summary itself.

Lookup an existing unique-table entry before recomputing its summary. A
substitution rebuilds a fixed root-to-leaf path. Readers need only immutable
source nodes and view nodes. An implementation with concurrent writers must
make unique-table creation atomic so two equal live keys cannot acquire
different identities. This concurrency guarantee is not implemented by the
reference Python code.

The comparison skeleton should keep equal-source terminals without eagerly
expanding them. Each terminal carries its entry-state pair. Rank and select
continue directly into its source children, using pair-state counts, so a
query crosses that interface only once and remains one tree descent.

## Validation that preserves the asymptotic claim

Use counted operations alongside behavior checks. The mandatory regressions
are semantic cancellation, independent equal construction, forced interning
collisions, one input edit causing a dense output difference, equal event
totals with different output masks, and an equal-output prefix whose exit
states still differ. The last case catches an incorrect optimization that
merges contexts merely because their current disagreement is zero.

Verify every retained old version after deriving new branches. Reject alien
arenas, unequal source lengths, invalid states, and malformed root handles.
Compare all mask operations against a literal scanner. Record initialization,
update allocations, preparation visits, and subsequent navigation separately.

## Deliberate boundaries

Porting to a catenable rope does not by itself prove the semantic source-
Hamming frontier bound, because equal substrings may have different geometry
after edits. An exact canonical dynamic-string or alignment layer would need
its own proof and cost accounting. The standalone fixed-coordinate version is
already useful for versioned record arrays, bounded protocol traces, and
fixed-length byte buffers.

The proof applies to finite synchronous annotation rules. It does not justify
advertising a complete context-free parser, arbitrary token-stream diff, or
Unicode standard implementation without compiling and validating the relevant
policy separately.
