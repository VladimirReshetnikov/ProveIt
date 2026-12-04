# SpliceTrace

**Exact comparison of historical orderings in time depending on the block edits between them.**

This research package proposes and implements a fully persistent permutation structure with a history-relative comparison index. It was developed in response to the Durable7 and ProveIt data-structure-design repositories, reviewed on December 3, 2026. The paper is `paper/splicetrace.pdf`; its complete LaTeX source is `paper/splicetrace.tex`.

## Main result

Let `n` be the number of distinct, stable record IDs and `k` the number of recorded edit edges between two versions. Allowed edits reverse a contiguous block or transpose two adjacent blocks; an ordinary cut-and-paste move is one adjacent-block transposition.

The compiler replays the path between versions on a **virtual identity ordering**, represented by signed consecutive intervals. It does not enumerate the actual records. A reversal adds at most two boundaries and a transposition at most three, so the relative permutation has at most `min(n, 1 + 3*k)` runs for `n > 0`, even after an arbitrarily fragmented common earlier history.

The resulting index builds in deterministic **O((k+1) log(k+2))** time with **O(k+1)** live auxiliary words. Its outputs are exact:

| Operation | Cost after construction |
|---|---:|
| Read Kendall distance / inversion count | O(1) |
| Read LCS length and minimum number of single-record moves | O(1) |
| Read footrule, squared rank displacement, Hamming count, maximum displacement | O(1) |
| Translate a position between versions, in either direction | O(log(r+2)) |
| Signed or absolute movement CDF / exact quantile | O(log(r+2)) |
| Top-`t` overlap, entering count, and leaving count | O(log(r+2)) |
| Arbitrary two-window common-ID count | O(r+1) |
| Return compressed LCS witness | O(r+1) output descriptors |

Here `r` is the number of relative runs. Ordinary persistent edits take O(log(n+2)) worst-case time and new storage; whole-order reversal and forks take O(1). Inverting a bridge preserves its run count. Composing bridges with `r` and `s` runs creates at most `r+s-1` pieces for a nonempty universe.

`compare_versions` stops history traversal after `n` steps and uses explicit comparison if needed. Its bound is O((h+1) log(h+2)), where `h=min(k,n)`, so a long cancelling history need not cause a regression beyond the conventional O(n log n) approach.

## What is proposed as new

The proposed contribution is the **maintained historical interface, query-local relative-permutation compiler, and reusable exact comparison index**. Signed-run compression, persistent ropes, weighted inversion counting, weighted LIS, and familiar permutation metrics are established components. The paper cites and distinguishes the closest inspected primary sources. Targeted searches did not locate this exact full interface; that is not a proof of literature-wide priority.

The asymptotic improvement is over comparison workflows that enumerate historical sequences or otherwise construct an explicit relative permutation. It is not a claim to improve every known permutation data structure, nor a claim that O(n log n) is the fastest possible algorithm for every explicit-input statistic.

## Contract and limitations

- Every version contains exactly the same `n` unique IDs. Payloads can repeat; IDs cannot. Insertions, deletions, and duplicated occurrences are outside the main contract.
- Every new version has exactly one parent. Editing any old version is supported; arbitrary confluent merges are not.
- `k` is **recorded version-tree path length**, not minimum edit distance, final run count, or number of moved records. A cancelling script may have large `k`.
- All positions are zero-based; ranges are half-open. `transpose(l,m,r)` swaps `[l,m)` with `[m,r)`.
- A bridge lists **positions in A in the order of B**: `f(j)=position_A(B[j])`. Signed displacement is `f(j)-j`; positive means the item moved earlier in B.
- Quantiles are zero-based selection with multiplicity. `count_leq` is inclusive.
- The LCS witness is compressed B-position intervals. Listing actual record IDs has an additional output and rope-lookup cost.
- A block move is not a single-record move. `ulam_distance=n-lcs_length` counts the latter, not minimum block operations.
- Complexity counts word operations on O(log(n+history_size))-bit integers and constant-many-word statistics. Python uses exact big integers; bit cost still grows with coordinate length.
- The prototype is not integrated into Durable7, and no machine-checked Lean/Rocq proof is claimed.

## Quick start

Python 3.10 or later is sufficient. No external package is needed for the data structure, tests, demo, or experiments.

```bash
python3 -m unittest discover -s tests -v
python3 examples/demo.py
python3 scripts/run_experiments.py
```

For interactive use, put `src` on `PYTHONPATH` or use a normal editable package installation in your own environment.

```python
from splicetrace import History, compile_bridge, PairIndex, compare_versions

h = History(12)
a = h.reverse(h.root, 2, 8)
b = h.transpose(h.root, 1, 5, 10)
bridge = compile_bridge(a, b)
idx = PairIndex(bridge.runs, bridge.n)

assert bridge.history_edges == 2
assert idx.kendall == 17
assert idx.lcs_length == 6
assert idx.footrule == 24
assert idx.squared_displacement == 88
assert idx.hamming == 8
assert idx.topk_replacements(6) == 2

assert idx.map_b_to_a(1) == 4
assert idx.signed_displacements.kth(0) == -5
assert idx.absolute_displacements.count_leq(2) == 7

# The convenience wrapper enables the capped-history fallback.
answer = compare_versions(a, b)
assert answer.index.metrics() == idx.metrics()
```

An arbitrary immutable record-ID array can be stored once outside `History`. The initial rank returned by `at(version.root, position)` indexes that array. The symbolic implementation therefore also handles enormous synthetic universes without allocating one entry per ID.

## Rebuild the paper

The compiled PDF and plots are already included. The build wrapper prefers a configured LaTeX installation with `pdflatex` and the standard packages named in the source. If its format is unavailable, the wrapper can use Tectonic with an already cached bundle. The fallback is offline and does not change the system TeX installation. Both routes run LaTeX twice:

```bash
make paper
```

To select an engine explicitly, use `python3 scripts/build_paper.py --engine pdflatex` or `--engine tectonic`. Build output is retained in `paper/build-output.log`; LaTeX diagnostics are in `paper/splicetrace.log`.

Optional figure regeneration requires Matplotlib:

```bash
python3 scripts/run_experiments.py
python3 scripts/make_figures.py
make paper
```

The paper's `results.tex` is generated from actual experiment measurements. Rerunning the script updates the timing table, so local times will differ.

## Evidence included

The 17-test suite includes all **874 permutations through size six** under two encodings; explicit quadratic inversion and two-string LCS oracles; persistent branching; every small primitive operation and its inverse; exact displacement and prefix-overlap multisets; bridge composition; invalid ranges; empty/singleton cases; cancellation fallback; and exact reversal/rotation formulas at **n=10^18**.

Reproducible structural experiments found:

- A fixed 64-edit comparison produced **166 runs**, **3,155 cumulative compiler node allocations**, **1,090 split calls**, and **1,662 join calls**, identically at n=2^20, 2^30, 2^40, and 2^59.
- A two-edit comparison after 0, 64, 256, 1,024, or 4,096 earlier edits always produced **6 relative runs and 22 compiler allocations**. The stored common version grew from 1 to **10,044 runs**.
- On a fixed 32-edit workload at n=262,144, the observed compact index build took about **2.34 ms**, versus **534.84 ms** for the included explicit baseline. These are local Python measurements, not a general performance promise. The baseline does not build the additional top-prefix index.

Exact results, workloads, environment metadata, and raw CSV files are in `results/`. Node allocations are cumulative, not peak live memory. Tests and experiments support the proofs but do not establish novelty or replace formal verification.

## Package contents

| Path | Contents |
|---|---|
| `paper/splicetrace.tex`, `paper/splicetrace.pdf` | Complete research paper and compiled version |
| `paper/results.tex` | Generated observed-results section |
| `src/splicetrace/core.py` | Immutable AVL run ropes, edits, history, compiler |
| `src/splicetrace/analysis.py` | Metrics, displacement/prefix indexes, rank maps, bridge algebra |
| `src/splicetrace/api.py` | Capped-history comparison |
| `tests/test_splicetrace.py` | Independent oracle tests |
| `scripts/run_experiments.py` | Deterministic workload and baseline experiments |
| `scripts/make_figures.py` | Optional plot regeneration |
| `examples/demo.py` | Small and enormous symbolic examples |
| `results/` | Validation log, data, timing metadata, and demo output |
| `figures/` | PDF and PNG figures |
| `SOURCE_NOTES.md` | Inspected source identities and novelty boundary |
| `REVIEW_NOTES.md` | Mathematical/implementation audit and limitations |
| `MANIFEST.sha256` | Integrity hashes of delivered files |

Further research questions appear in Section 13 of the paper, including population edits, net-change-sensitive compilation, weighted movement distributions, confluent histories, and formal verification.
