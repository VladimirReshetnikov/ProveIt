# PrefixFold C++20 reference implementation

`prefixfold.hpp` implements a fully persistent set whose elements are **fixed-width bitvectors**.
One manager has one positive width `b`; widths greater than a machine word are supported.
The implementation uses packed immutable words, a binary Patricia trie with lazy prefix caps,
and a persistent AVL tree of branching-depth multiplicities.

## Build and reproduce

No third-party libraries are required. From this directory:

```bash
make test
make benchmark
make sanitize
```

`make test` writes `test-results.txt`. `make benchmark` writes `operation-counts.csv`.
The benchmark reports **operation counts**, not elapsed-time speedups. Its eager reference
explicitly materializes every transformed key and deduplicates using `std::set`.

The delivered validation ran with GCC and `-std=c++20 -O2 -Wall -Wextra -Wpedantic -Werror`.
All **1,354,306 model/invariant checks** passed. AddressSanitizer and UndefinedBehaviorSanitizer
passed the same suite. LeakSanitizer could not run in the instrumented execution environment
because it uses `ptrace`; the sanitizer command therefore sets `ASAN_OPTIONS=detect_leaks=0`.
No leak-detection result is claimed.

## Small example

```cpp
#include "prefixfold.hpp"
#include <cassert>

int main() {
    prefixfold::Manager m(8);
    auto s = m.empty();
    s = m.add(s, m.from_uint64(0b10100001));
    s = m.add(s, m.from_uint64(0b10100110));
    s = m.add(s, m.from_uint64(0b11100011));

    // Keep the first three bits and clear the rest. The first two keys collide.
    auto coarse = m.round(s, 3);                  // {10100000, 11100000}
    assert(coarse.size() == 2);
    assert(s.size() == 3);                       // the old version survives

    // A later insertion retains its own suffix: old caps never affect new keys.
    auto branch = m.add(coarse, m.from_uint64(0b10100011));
    assert(branch.size() == 3);
    assert(m.contains(branch, m.from_uint64(0b10100011)));

    assert(m.distinct_prefixes(s, 3) == 2);
    assert(m.prefix_for_count(s, 2) == 2);         // first divergence is at bit 1
    auto budgeted = m.coarsen_to_budget(s, 2);     // finest possible cutoff with <=2 keys
    assert(budgeted.size() == 2);

    auto lazy = m.lazy_round(s, 3);               // constant work, no tree traversal
    assert(lazy.size() == 2);                    // O(log(D+2)) profile query
    auto counted = m.materialize(lazy);          // O(log(D+2)), no key materialization
    assert(counted.size() == 2);                 // O(1) thereafter
}
```

## Representation and bit order

Bits are numbered from zero at the most significant end. `round(s,d)` preserves positions
`[0,d)` and replaces positions `[d,b)` by zero, with mathematical set deduplication.
It accepts `0 <= d <= b`; `d=0` maps every nonempty set to the singleton zero bitvector.

`from_words` takes `ceil(b/64)` words in most-significant-word-first order. Within each word,
the earliest bit is its most significant bit. Unused **low** bits of the final word must be zero.
For example, at width 65, the second word has exactly one meaningful bit, its top bit.
`from_hex` interprets conventional hexadecimal integer notation, padding leading zero bits as
needed and rejecting values that do not fit. `from_uint64` is available for widths at most 64.

Key handles retain shared immutable packed backing and a prefix cap. `round_key` creates a
constant-size projected key handle. `enumerate` returns sorted key handles and does not copy
their packed contents; `to_words` and `to_hex` explicitly materialize the requested output.
There is no hash-consing or canonical key-equality claim.

## API and bounds

Let `q=ceil(b/64)`, `n=|S|`, `h` be the maximum **visible** Patricia path length in the
involved version, and `D` the number of populated branch depths. Always
`h <= min(b,n-1)` and `D <= min(b,n-1)` for a nonempty set.

| Operation | Bound | Result |
|---|---:|---|
| Copy a `Version` | O(1) | A persistent snapshot |
| `size()` | O(1) | Exact cardinality |
| `contains(s,key)` | O(q+h) worst case | Exact membership |
| `add`, `remove` | O(q+h+log(D+2)) worst case | Arbitrarily branching persistent edit |
| `round(s,d)` | O(log(D+2)) worst case | Counted projected version; no key or trie scan |
| `distinct_prefixes(s,d)` | O(log(D+2)) worst case | Cardinality after hypothetical projection |
| `prefix_for_count(s,k)` | O(log(D+2)) worst case | Least `d` yielding at least `k` prefixes |
| `depth_for_budget(s,K)` | O(log(D+2)) worst case | Greatest `d` yielding at most `K` prefixes |
| `coarsen_to_budget(s,K)` | O(log(D+2)) worst case | Projection at that greatest depth |
| `lazy_round(s,d)` | O(1) worst case | Lazy projected view, no deferred member scan |
| `LazyView::size()` | O(log(D+2)) worst case | Exact count by one profile rank |
| `materialize(lazy)` | O(log(D+2)) worst case | Convert lazy to counted view |
| `enumerate(s)` | O(n) handle work | Sorted immutable key handles |
| `to_words(key)` | O(q) | Packed key materialization |

`prefix_for_count` requires `1 <= k <= n`. The number of prefixes can jump, so the answer
promises **at least** `k`. A nonempty set cannot fit budget zero. Empty sets accept budget zero;
budgets at least `n` select full depth `b`. Budget selection chooses the finest depth satisfying
the budget, even when some attainable prefix counts are skipped.

For a `LazyView`, the logarithm uses the number `D0` of entries in its retained backing
profile, which can exceed the number of currently surviving depths. Conversion to a counted
version trims that profile. `materialize` here means metadata conversion, not key expansion
or memory reclamation.

Existing `Key` handles can avoid some packed comparisons by shared-backing identity, but the
worst-case bounds charge a fresh exact comparison. `from_words` accepts its vector by value:
an lvalue call copies `q` words; a moved vector transfers its allocated storage. This does not
make a subsequent fresh-key membership comparison constant time. The `raw_words_ingested`
counter records the number of words adopted into keys, not a claim that each was scanned.

`set_union`, `intersection`, `difference`, and `symmetric_difference` are exact, persistent,
element-by-element **reference fallbacks**. They do not claim the efficient merge bounds of
specialized Patricia or canonical-treap union algorithms. They are included for API completeness
and exhaustive semantic checks, and are not the paper's asymptotic contribution.

## Why deduplication needs no member scan

For a nonempty compressed binary trie, the number of leaves is one plus the number of internal
branches. Projection at `d` preserves exactly the branches whose split depth is less than `d`.
Thus the projected cardinality is `1 + sum_{j<d} H[j]`, where `H[j]` counts branches at depth `j`.
One insertion introduces exactly one new branching node; one deletion removes exactly one.
Only this global histogram changes, even though several immutable trie ancestors are copied.

Trie edges carry independent caps. Exposing an edge either preserves its branching node and
passes the cap to both children, or immediately treats the whole subtree as one projected leaf.
Blind Patricia search examines only critical bits, followed by one full packed-key comparison.
Insertions and deletions use explicit path vectors; there is no call-stack growth proportional
to a potentially long Patricia path. The only recursive routines operate on an AVL tree and have
logarithmic depth.

## Persistence, ownership, and space

The manager is noncopyable and nonmovable. All versions and lazy views must be used with the
manager that created them and while that manager remains alive. Key handles may be used with
another manager of the same width because their packed backing is independently shared.
Updates never mutate existing trie nodes, profile nodes, or keys. Queries increment diagnostic
counters, so concurrent access to the same manager requires external synchronization even for
read-only queries.

The implementation uses monotone arenas. It intentionally retains **all allocated history**
until manager destruction, including nodes unreachable from currently retained versions and
subtrees hidden below projection caps. Point updates create O(h+log(D+2)) new structural nodes;
counted projections create O(log(D+2)) profile nodes and no trie nodes. A materialized fresh key
uses q words. Reachable histograms have O(D) nodes, but a projected trie can retain hidden
historical subtrees; no O(current cardinality) physical-memory claim is made. Destruction of an
arena is a separately charged operation.

To compact one selected snapshot, create a **new** manager, enumerate its visible key handles,
materialize those keys, and rebuild in the new manager. Clearing roots in the old manager does
not reclaim its arena. That rebuilding process is not included in the operation bounds.

Width zero is rejected. Cardinalities use `uint64_t` and insertion rejects overflow. Normal
memory-allocation failure may leave unused nodes in the manager's arena, but existing published
versions remain valid. The reference is single-threaded, has no disk persistence, and is not an
authenticated/Merkle collection.

## Validation coverage

- Every one of the 256 sets over the 3-bit universe, every cutoff, every subsequent insertion
  and deletion, and a further cutoff after insertion.
- Every pair of the 16 sets over the 2-bit universe under all four set-algebra operations.
- 16,500 mixed edits over arbitrarily old versions at widths 1, 2, 7, 31, 63, 64, 65, 127,
  128, 257, and 1025, checked against `std::set<vector<uint64_t>>`.
- Every cutoff of a 257-depth Patricia comb, including deletion of a projected collapsed leaf.
- Prefix count, inverse resolution, and budget selection checked against exhaustive depth scans.
- Input validation, no-op identity, packed padding seams, retained old versions, lazy views,
  and no-trie-scan coarsening counters.
- Complete visible-trie and AVL invariants, including branch histograms, cardinality, strict
  sorted enumeration, subtree totals, AVL heights, and key-order boundaries.

`operation-counts.csv` includes 64-bit sets up to 65,536 elements, keys up to 65,536 bits,
and branch-depth spectra with up to 1,024 populated depths. The CSV should be interpreted as
evidence that the implementation follows the proved work bounds, not as a general performance
comparison with Durable7 or mature BDD libraries.
