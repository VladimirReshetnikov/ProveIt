# PrefixFold research artifact

**A fully persistent set of arbitrary-width bitvectors with exact bulk prefix coarsening.**

The distinguishing operation keeps the first d bits of every key, zeros the remaining
bits, and removes duplicates. It returns an editable new version while preserving all
earlier versions. A persistent histogram of critical trie positions makes the operation
independent of the number of keys being transformed.

## Paper and principal result

The complete paper is [paper/prefixfold.pdf](paper/prefixfold.pdf), with editable LaTeX
source [paper/prefixfold.tex](paper/prefixfold.tex).

Let b be the common positive key width, q = ceil(b/w) the packed words per key,
n the current cardinality, h <= min(b,n-1) the semantic Patricia height, and
D <= min(b,n-1) the number of distinct critical bit positions, for nonempty sets.

| Operation | Worst-case time |
| --- | ---: |
| Snapshot; read the count of a counted version | O(1) |
| Membership | O(q+h+1) |
| Persistent insertion or deletion | O(q+h+log(D+2)) |
| Coarsen every key and cache the exact deduplicated count | O(log(D+2)) |
| Count distinct prefixes at any depth | O(log(D+2)) |
| Choose the finest resolution with at most K distinct keys | O(log(D+2)) |
| Construct a count-deferred coarsening view | O(1) |
| Count/finalize that view | O(log(D0+2)), using its backing profile size D0 |
| Enumerate immutable key views | O(n+1) |
| Materialize all packed key contents | O(nq+1) |

A fresh key's storage/reading is charged separately when appropriate; a moved immutable
packed buffer is not freshly read input. Trie representatives share key buffers and
never copy all q words at each branch.

For a nonempty set, the proof rests on the exact invariant

**|round_d(S)| = 1 + sum(H[j] for j < d)**,

where H[j] counts visible Patricia branches at absolute bit position j.
A point insertion adds exactly one occurrence; a successful deletion removes exactly one.
Coarsening discards all spectrum entries at or beyond d.

The Python implementation also realizes the word-sized transformation monoid
T(d,c)(x) = (x & prefix_mask(d)) XOR c. It supports whole-set XOR, common-suffix
assignment, and compositions. Its arbitrary-size integers are tested for correctness,
but their bit-operation and storage costs must be charged. The additive packed-key
bound belongs to the C++ zero-suffix implementation.

## Quick example

~~~python
import sys
sys.path.insert(0, "python")
from prefixfold import PrefixFold

m = PrefixFold(8)
original = m.empty
for key in [17, 19, 44, 160, 161, 240]:
    original = original.add(key)

coarse = original.round(4)
assert list(coarse.values()) == [16, 32, 160, 240]
assert original.size == 6

edited = coarse.add(21)  # the new key retains its suffix
assert list(edited.values()) == [16, 21, 32, 160, 240]
assert coarse.size == 4

budgeted = original.coarsen_to_budget(3)
assert budgeted.size <= 3
~~~

The C++ API, packed-word format, ownership rules, and a complete example are in
[cpp/README.md](cpp/README.md).

## Contents

- paper/: paper PDF and LaTeX.
- cpp/: header-only C++20 implementation, tests, benchmark, Makefile, API notes, and logs.
- python/: prefix-mask/XOR executable specification and tests.
- review/: independent code/proof review, executable adversarial audit, and results.
- results/: CSV, figures, exact experiment tables, and validation summaries.
- scripts/: reproducible build, figure, and packaging scripts.
- SOURCE_MANIFEST.json: pinned repository revisions and primary literature.
- NOVELTY_AND_LIMITS.md: precise contribution and prior-art boundary.
- SHA256SUMS: checksums of the package files.

Compiled binaries, Python caches, LaTeX temporary files, and third-party paper copies
are not included.

## Build and reproduce

Required: a C++20 compiler, Python 3.10 or newer, and command-line build tools.
Python tests have no third-party dependencies. Matplotlib is needed only for figures.
The paper rebuilds with a normal LaTeX installation or a cached Tectonic engine.

~~~bash
make test
make independent-review
make benchmark
make paper
make sanitize
~~~

The sanitizer target runs AddressSanitizer and UndefinedBehaviorSanitizer with leak
detection disabled because LeakSanitizer was unavailable under the validating environment's
ptrace configuration. This is not a successful leak-detection claim.

## Validation and concrete evidence

Recorded C++ run: **1,354,306 model/invariant checks passed**.
Coverage includes all 256 three-bit sets and all cutoffs/future point edits, all Boolean
operations on all pairs of two-bit sets, 16,500 randomly branching operations across
widths 1–1025, and every cutoff of a 257-depth Patricia comb.

Recorded Python run: eight groups passed, including 46,454 complete version-oracle checks,
16,000 random history operations, 8,192 small set/transform cases, and 111,200 scalar
composition checks.

Independent audit: **127,064 semantic/structural checks passed**, including 12,000 deeper
mixed-history operations. These counts overlap by purpose; they are not independent
statistical trials. The package supplies proofs and executable validation, not a Lean/Rocq
formalization.

At 65,536 64-bit keys, counted coarsening to 32,768 keys used **7 profile visits and
3 profile allocations**, with **zero trie visits, zero trie allocations, and zero packed-key
comparisons**. At 1,024 keys of 65,536 bits each, coarsening used 5 profile visits and 2
profile allocations, again with zero key work. A subsequent insertion scanned 1,024
packed words, showing where long-key cost is paid. These are work counters, not CPU
speedup factors against Durable7 or production BDD libraries.

## Contribution and optimality scope

The proposed contribution is the integrated persistent coarsening/split-spectrum API:
exact deduplication, cached counts, future arbitrary edits, and resolution selection.
Patricia trees, lazy tags, path copying, and the adjacent-LCP identity are established.
Targeted searches did not identify this exact combined API; worldwide priority remains
unestablished.

The strict improvement is over explicit per-element transformation and deduplication:
linear member visits become logarithmic metadata work. The paper proves comparison
optimality for depth-metadata rank and an unavoidable fresh-key input-probe term.
It makes no universal word-RAM optimality or best-dictionary claim.

Important boundaries:

- A prefix is retained, not an arbitrary subset of coordinates.
- Old capped content stays capped; newly inserted keys retain complete values.
- Counted versions have O(1) count; lazy counts use the backing histogram.
- Managers retain allocated trie history. Shrinkage does not reclaim physical storage.
- Semantic equality is not constant-time canonical equality.
- Rank/select among keys is not supplied by the global histogram.
- Boolean set-algebra methods are correctness fallbacks, not optimized merges.
- No compacting collector, disk persistence, authenticated format, concurrent writer
  support, or nine-language Durable7 port is claimed.
- This package has not been committed or published to either supplied repository.

The research is unconditional. Full proofs, references, and tradeoffs are in the paper.

