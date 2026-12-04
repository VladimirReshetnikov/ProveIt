# BitAtlas

**Exact persistent sets of variable-length bitvectors, with sparse member updates.**

BitAtlas is a C++20 research implementation and an accompanying mathematical
paper. Every element is a finite bitvector with its own length. The empty
vector, `0`, `00`, and `000` are different keys. Old bitvectors and old set
versions remain usable after updates and binary set operations.

The package's main result is an end-to-end cost: after a vector occupying
`M` machine words has been admitted, editing one bit and replacing that
member of an `n`-element set takes expected amortized
`O(log(2+M) + log(2+n))` time under the stated dictionary and random-priority
model. It does not copy or rehash the whole vector. All Boolean set algebra
operates on canonical identifiers, without visiting payload words.

This is a new specialized implementation and analyzed composition, **not a
claim to have invented hash-consing, canonical treaps, or a universally
optimal persistent-set algorithm**. The paper credits the direct antecedents,
including Filliâtre–Conchon (2006) and Liljenzin (2013), and proves the specific
payload/update composition and representation-relative allocation bounds.

## Contents

| Path | Contents |
|---|---|
| `paper/bitatlas.pdf` | Complete compiled research paper |
| `paper/bitatlas.tex` | LaTeX source |
| `paper/figures/` | Reproducible PDF/PNG operation-count figures |
| `include/bitatlas.hpp` | Checked public API and canonical bitvector atoms |
| `include/bitatlas_words.hpp` | Exact immutable dyadic word DAG |
| `include/bitatlas_set.hpp` | Exact canonical randomized treap set engine |
| `examples/basic.cpp` | Compilable API example |
| `tests/` | Exhaustive, randomized, collision, persistence, and counter tests |
| `benchmarks/` | Operation-count experiments, plotting script, methodology |
| `results/` | Executed test reports and all 79 benchmark rows |
| `artifacts/` | Repository audit, literature notes, theory details, environment |
| `MANIFEST.sha256` | Checksums for packaged files |

## Build and reproduce

The implementation needs a C++20 compiler and the standard library only.
From this directory:

```sh
make test
make example
make collisions
make sanitize
make benchmark
make plots
make paper
```

`make test` runs the normal set and whole-structure suites. `make collisions`
compiles with every interning hash forced to zero, retaining exact comparisons.
The whole-structure collision configuration reduces the random history from
8,000 to 800 operations but keeps its exhaustive cases. The set-layer collision
suite retains 12,000 random operations.

`make sanitize` uses AddressSanitizer and UndefinedBehaviorSanitizer with
`ASAN_OPTIONS=detect_leaks=0`. LeakSanitizer could not run under the execution
environment's tracing instrumentation; the included sanitizer results are
not leak checks. The implementation deliberately retains canonical records
until arena destruction.

Plots require Python and Matplotlib (`requirements-plots.txt` records the
executed version). The paper build script prefers Tectonic, then latexmk,
then a two-pass pdflatex build. The delivered PDF was compiled from the
delivered LaTeX using Tectonic. Figures are included, so compiling the paper
does not require rerunning the benchmarks.

Individual compilation is also straightforward:

```sh
g++ -std=c++20 -O2 -Wall -Wextra -Wpedantic -Iinclude examples/basic.cpp -o basic
./basic
```

## Example

```cpp
#include "bitatlas.hpp"
#include <array>

bitatlas::BitAtlas arena;
auto empty_vector = arena.intern_bits("");
auto x = arena.intern_bits("0101");
auto y = arena.intern_bits("0111");

auto s0 = arena.empty_set();
auto s1 = arena.insert(arena.insert(s0, empty_vector), x);
std::array<bitatlas::BitChange, 1> edits{{{2, true}}};
auto s2 = arena.edit_member(s1, x, edits);
auto s3 = arena.unite(s1, s2);

// s1 = {"", "0101"}; still unchanged.
// s2 = {"", "0111"}.
// s3 = {"", "0101", "0111"}.
bool exact = arena.equal(s2, arena.insert(arena.insert(s0, y), empty_vector));
// exact == true; equality compares canonical root IDs.
```

### Packed input

Logical bit `i` is bit `i % 64` of word `i / 64`; the first logical bit is the
least significant bit of the first word. This is a word API, not an implicit
byte serialization format.

```cpp
std::array<std::uint64_t, 1> words{0b1010};
auto x_again = arena.intern_words(4, words); // "0101"
bool same = arena.equal(x, x_again);        // true
```

The supplied word count must be exactly `ceil(length/64)`. Unused high bits
in the last partial word are normalized to zero. The length is part of the
canonical identity, so padding never makes distinct lengths equal. The
ASCII helper scans `L` characters; use the packed API for `O(ceil(L/64))`
word admission.

## Public operations

All handles belong to their arena. Keep the arena alive and do not transfer
handles into a different arena. The public wrapper rejects cross-arena use.

| Operation | Meaning |
|---|---|
| `intern_words(length, words)` | Admit an exact packed finite vector |
| `intern_bits(text)` | Admit ASCII `0`/`1` input |
| `find_words(length, words)` | Nonallocating optional lookup of an admitted atom |
| `edit_bits(bits, changes)` | Persistent sorted batch of bit assignments |
| `with_bit(bits, i, value)` / `flip_bit(bits, i)` | Persistent point edit |
| `length(bits)`, `bit(bits, i)`, `export_words(bits)`, `to_bits(bits)` | Payload queries/export |
| `empty_set()`, `insert(set, bits)`, `erase(set, bits)` | Set construction/updates |
| `contains(set, bits)` / `contains_words(set, length, words)` | Membership by handle/raw data |
| `unite`, `intersect`, `difference`, `symmetric_difference` | Boolean set algebra |
| `equal`, `subset`, `disjoint`, `size`, `empty` | Equality/relations/cardinality |
| `elements(set)` | Enumerate admitted handles in registration-ID order |
| `replace(set, old, replacement)` | Replace a present member |
| `edit_member(set, old, changes)` | Edit a present member and replace it |
| `stats`, `reset_stats`, `validate` | Instrumentation and invariant checking |

Bit changes must have strictly increasing indices. Empty batches are accepted;
duplicates, unsorted indices, and out-of-range positions are rejected.
Replacing an absent old member is an error. If the replacement is already
in the set, ordinary set semantics coalesce the two members. A no-op replacement
retains the same root. General finite-universe complement is `difference(U,S)`.

## Complexity contract

Let `M = ceil(L/w)` and let `n` be the set size. For a batch, `r` counts supplied
bit assignments and `t` counts touched words. For set algebra let
`N=max(|A|,|B|)` and `q=min(|A|,|B|,|A symmetric_difference B|)`.

| Operation | Cost |
|---|---|
| Raw packed admission | `O(1+M)` |
| Raw packed membership | `O(1+M+log(2+n))` |
| Handle membership/insert/delete | `O(log(2+n))` |
| One-bit vector edit | `O(log(2+M))` |
| Batch vector edit | `O(1+r+t log(1+M/t))` |
| Batch member replacement | Previous cost plus `O(log(2+n))` |
| All four Boolean operations; subset/disjointness | `O(1+q log(1+N/q))` |
| Bitvector equality, set equality, cardinality | Exact deterministic `O(1)` |
| Enumerate handles | `O(n)` |

Terms involving `t=0` or `q=0` are defined as zero, leaving constant overhead.
Except for identity/cardinality/enumeration and direct output work, time bounds
are expected amortized under expected constant dictionary operations and an
independent random priority order for an oblivious operation sequence. Structural
work counts are distinct from the amortized cost of table/vector resizing.

The prototype's fixed mixing functions and seeded PRNG do not prove an
adversarial expected runtime guarantee. Correctness remains exact under every
hash collision; no digest is accepted as a proof of equality.

Subset and disjointness use difference/intersection emptiness and can intern
intermediate set nodes. `find_words` does not admit absent keys. Enumeration
returns handles; exporting all bitvectors additionally costs the output size.

## What the experiments establish

One-bit replacement in a set of 256 members gave:

| Words in edited member | Visited word-tree nodes | New word blocks | New set nodes | Raw input words rescanned |
|---:|---:|---:|---:|---:|
| 1 | 1 | 1 | 18 | 0 |
| 16 | 5 | 5 | 18 | 0 |
| 256 | 9 | 9 | 18 | 0 |
| 4,096 | 13 | 13 | 18 | 0 |
| 65,536 | 17 | 17 | 18 | 0 |

These are operation counts, not timing speedups. The flat-key `M`-word scan
shown in the plot is an analytic baseline for a full-scan contract; no Durable7
implementation was timed. Equal sets rebuilt independently through size 16,384
converged to one root; all four Boolean operations used one combine call, no
new nodes, and no payload work. Raw reimport still pays for reading its input.

Normal suites passed 826,560 set-layer assertions and 542,654 whole-structure
assertions. Forced-collision and sanitizer runs also passed. See
`results/validation_notes.md` for exact counts and the sanitizer limitation.
Tests are implementation evidence; the paper gives the mathematical arguments.

## Scope and tradeoffs

The paper's new implementation and derived composition improve the specified
flat-key path asymptotically. The binary dyadic edit allocation bound is tight
for cold outputs in this representation. Raw input inspection and constant-time
identity are optimal in their explicit elementary models. No general claim
of first-in-literature novelty or universal optimality is made.

Iteration is not lexical; bitvector edits preserve length; concat/split and
prefix indexing are not implemented. Strong interning keeps all distinct
block, atom, and set-node records, including intermediates, until the arena
is destroyed. Space is `O(D+K+T)` for those retained records, not only for live
user roots. Sharing can save substantial space, while unstructured data can
incur significant node/table overhead. There is no garbage collector, disk
format, crash-recovery protocol, or internal thread synchronization. Treap
update/merge recursion can have linear worst-case depth. These are explicit
prototype limits, not hidden assumptions in the advertised bounds.

## Audited sources

- Durable7: commit `6ca5902dba08d1b8eab5892274f8fcdf875ca73c`.
- ProveIt: commit `2ecaebad05609d98301325ada751e364b54c0ebe`.
- Filliâtre–Conchon, *Type-Safe Modular Hash-Consing* (2006).
- Liljenzin, *Confluently Persistent Sets and Maps* (2013).
- Blelloch–Ferizovic–Sun, *Just Join for Parallel Ordered Sets* (2016).
- Other primary trie and persistent-string references are in the paper and
  `artifacts/prior_art.md`.

The repositories were inspected read-only. This archive does not claim to
have modified or integrated code into either repository.
