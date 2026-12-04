# Reproducible operation counts

These experiments record instrumentation counters from the actual C++20 implementation. They do not measure elapsed time or estimate a speedup against another library. Compile and run from the project root:

```sh
mkdir -p build
g++ -std=c++20 -O2 -Wall -Wextra -Wpedantic -Iinclude benchmarks/benchmark.cpp -o build/benchmark
./build/benchmark results
python3 benchmarks/plot_counts.py
```

The C++ executable uses only the standard library. Plotting additionally requires Python and Matplotlib. The deterministic seeds are recorded in `results/operation_counts.json`. The executable validates the expected result of every experiment; it exits nonzero if a check fails. Counters are captured before validation, so checks and exports are excluded.

## Scenarios

1. **One-bit member replacement.** A set contains 256 vectors sharing most of their payloads. The measured operation replaces one member with a version differing in its last bit. Payload sizes are 1, 16, 256, 4,096, and 65,536 64-bit words. Generating and admitting the initial vectors is fixture preparation. The corresponding dyadic node visits are 1, 5, 9, 13, and 17; no raw words are read by the replacement.
2. **Sparse batch edits.** Starting from a 65,536-word zero vector, one bit changes in each of t evenly spaced words. The measured visited-node count is checked against the exact complete-binary-tree expression `t * (log2(M/t) + 2) - 1`. The many repeated subtrees in this particular fixture mean that newly allocated blocks can be much fewer than visited nodes. This distinction is intentional.
3. **Independently rebuilt equal sets.** One set is built in ascending atom order and the other in descending order. Exact root equality and all four set operations are checked at sizes up to 16,384. Equal union/intersection return the input root and difference/symmetric difference return empty, each through one merger call.
4. **Near-equal sets.** Starting with n elements, replace delta/2 evenly spaced members with fresh atoms, giving equal cardinalities and symmetric difference delta. Each of union, intersection, difference, and symmetric difference is measured in a fresh identically seeded arena. No earlier algebra result can warm the arena for a later row. Set construction itself necessarily leaves useful interned nodes, as it would in real persistent use.
5. **Long payloads admitted independently.** Two construction passes each independently supply 64 raw vectors of 4,096 words. Each pass is charged 262,144 raw-word reads. The second pass reuses all payload blocks and atoms; construction of differently ordered intermediate sets can still allocate set nodes. Once admitted, equality requires only the arena's root comparison, and union executes one merger call with zero payload work.

## How to interpret the columns

- `raw_words`: raw input words inspected by admission or lookup.
- `edit_visits`: dyadic nodes visited along changed-word paths.
- `block_requests` / `new_blocks`: canonical block constructor requests / newly allocated blocks. They differ when existing identical blocks are reused.
- `word_reads`: payload leaves read by explicit bit/word access or export.
- `combine_calls`, `split_calls`, `join_calls`, `relation_calls`: the corresponding recursive calls, including empty/equal base cases.
- `structural_calls`: sum of those four set recursion counters. It is **not** the complete instruction count and does not count the separate point-insert/erase recursion directly.
- `intern_attempts`, `new_set_nodes`, `reused_set_nodes`: set node constructor requests and their outcomes.
- `contains_visits`: set nodes visited by membership checks.
- `modeled_flat_scan_words`: an analytic comparator equal to M when included: one complete scan of a flat immutable key. It is not a timed or instrumented Durable7 result, not an assertion that every competing structure performs that scan, and not a universal lower bound.
- `scale_reference`: a reference formula used to show shape, not a proven numerical upper bound with unit constant. For nearby sets it is `1 + delta * log2(1 + |A union B|/delta)`.

The expected complexity theorems concern ideal independent priorities and expected constant-cost interning. One fixed pseudorandom seed illustrates the structural counts but does not establish those expected bounds experimentally. No timing ratio should be inferred by dividing different primitive counters.

## Why the batch fixture allocates only 17 blocks

In the evenly spaced batch fixture, every modified word becomes the same value, 1. Many resulting dyadic blocks are therefore identical. Exact interning creates only one block for each repeated shape/content at a level, yielding 17 new blocks in every reported row, while node visits range from 17 to 131,071. Canonical output sharing can be stronger than the saving in traversal work. This does not contradict a fresh-node lower bound established using distinct cold output blocks: the regular fixture intentionally lacks that hypothesis.

`paper/figures/payload_scaling.pdf` is a compact two-panel figure showing one-bit replacement scaling and batch work versus output allocation. The three-panel `operation_counts.pdf` additionally shows nearby-set union counts. The same figures are available as PNG files for convenient inspection.
