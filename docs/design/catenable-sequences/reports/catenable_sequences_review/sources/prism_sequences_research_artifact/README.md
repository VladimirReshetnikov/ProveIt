# Prism sequences

**A persistent catenable sequence with bulk class erasure and relabeling, followed by indexing and splitting in the surviving sequence.**

This research artifact accompanies *Prism Sequences: Catenation, Splitting, and Bulk Erasing Relabelings through Closed Projection Families*, dated December 3, 2026. It contains the paper, a standalone Python implementation, independent executable checks, and reproducible structural measurements.

Prism records have a category in `range(q)` and an arbitrary payload. The structure maintains a family of stable category projections. A global category map can therefore select already compact subsequences instead of scanning the full sequence. A map entry of `None` or `-1` deletes that category; any other entry supplies its new category. Surviving payloads keep their relative order and identity.

Writing `r` for the number of maintained projections and `n` for the **current** sequence length, the implemented immutable AVL version has the following worst-case structural bounds:

| Operation | Time |
| --- | --- |
| Read length | `O(1)` |
| Index a record | `O(log(n + 2))` |
| Global erasing relabeling | `O(q r)` |
| Pure category filtering, full projection family | `O(r)`, with no AVL-node allocations |
| Split, point edit, push/pop at either end, range transformation | `O(q r log(n + 2))` |
| General concatenation of lengths `n` and `m` | `O(q r log(n + m + 2))`; a sharper height-sensitive bound appears in the paper |
| Self-concatenation | `O(q r)`, inherited from equal-height AVL joins |
| Reverse the sequence | `O(r)` |
| Iterate the sequence | `O(q(n + 1))` in the explicit alphabet-parameter model |

For fixed `q` and a fixed projection family, global erasing relabeling is constant time as `n` grows. The benefit is paid for by maintaining multiple projections. **The implemented version gives up finger trees' constant amortized endpoint updates:** its endpoint updates are logarithmic. It is a specialized tradeoff, not a replacement for every finger-tree workload.

The paper proves the representation invariants and bounds in a word-operation model. The tests are finite executable validation, not a formal proof-checker development. The novelty claim is limited to the proposed combination described in [SOURCE_AUDIT.md](SOURCE_AUDIT.md).

## Files

| Path | Purpose |
| --- | --- |
| `paper/prism_sequences.tex` | Complete paper source |
| `paper/prism_sequences.pdf` | Compiled paper |
| `paper/validation_results.tex` | Validation table included by the paper |
| `paper/scaling_results.tex` | Structural scaling results included by the paper |
| `code/prism_core.py` | Original immutable AVL and projection-family implementation |
| `code/test_prism.py` | Independent flat-model, algebra, persistence, and structural checks |
| `code/experiment_prism.py` | Reproducible operation-count experiment |
| `results/` | Raw verification and experiment results |
| `CLAIMS.md` | Exact claim boundaries, cost model, and implementation status |
| `SOURCE_AUDIT.md` | Reviewed repository revisions, prior work, and novelty scope |
| `LICENSE` | MIT-0 license for the original Python code and Makefile |

## Run the implementation and checks

Python 3.10 or newer is sufficient. The core and semantic tests require only the standard library. Run commands from this artifact's root directory:

```sh
python3 code/test_prism.py
python3 code/experiment_prism.py
```

The first command writes `results/verification.json`. The experiment writes its structural measurements and paper inputs into the artifact directories; consult its `--help` output for available options. Re-running measurements changes recorded elapsed times, while the semantic assertions and structural conclusions should remain the same.

Matplotlib is optional for regenerating the experiment's PDF/PNG chart. Without it, or with `python3 code/experiment_prism.py --no-plot`, the program still produces JSON, CSV, and the LaTeX results table. A chart is included in the delivered artifact.

The supplied suite checks small words and all small erasing maps, actual compositions of maps, every maintained projection after updates, current-position splits, reversal, self-concatenation, branching versions, and the absence of removed payloads from a result's rope-child graph. The default random test performs 12,000 operations, retaining and revisiting historical branches.

The structural experiment includes a flat scan as an explicit baseline. It is not a benchmark of the complete Durable7 library or an optimized finger-tree package. Its counters count named structural events, rather than every Python instruction. Read the mathematical analysis alongside the measurements.

## Example: delete, merge, split, and insert

Run the example with `PYTHONPATH=code python3`, or place it beside `prism_core.py`:

```python
from prism_core import Prism, Record, Stats

original = Prism.from_records(
    [
        Record(0, "alpha"),
        Record(1, "comment"),
        Record(2, "beta"),
        Record(0, "gamma"),
    ],
    q=3,
)

counts = Stats()
# Keep class 0, delete class 1, and merge class 2 into class 0.
clean = original.relabel((0, None, 0), stats=counts)
assert [(x.label, x.payload) for x in clean] == [
    (0, "alpha"), (0, "beta"), (0, "gamma")
]
assert counts.leaf_reads == 0

# Position 2 means after two CURRENT surviving records.
left, right = clean.split(2)
edited = left.push_back(Record(1, "fresh")).concat(right)
assert [x.payload for x in edited] == ["alpha", "beta", "fresh", "gamma"]
assert edited.at(2).label == 1  # Old transforms do not affect new insertions.

# Earlier branches remain usable.
assert len(original) == 4
assert original.at(1).payload == "comment"

# A pure filter can reuse every selected root without copying an AVL node.
filter_counts = Stats()
visible = original.filter_mask(0b101, stats=filter_counts)
assert len(visible) == 3
assert filter_counts.node_copies == 0
```

All index and gap arguments are zero-based and refer to the current word. `split(k)` produces `S[:k]` and `S[k:]`. `range_transform(l, r, f)` first selects the half-open interval `[l, r)` in the input version, then transforms that interval; the result can be shorter. A deleted occurrence cannot be recovered by later relabeling, although an earlier persistent version retains its original contents.

After a noninjective relabeling merges classes, future operations see the merged labels. They do not secretly retain a queryable distinction between the former classes.

## Choose the projection family

The sequence order is arbitrary; the optional order on categories does not require sorting the records.

| Factory | Number of roots | Supported policy example |
| --- | ---: | --- |
| `ProjectionFamily.full(q)` | `2**q` | Any erasing relabeling |
| `ProjectionFamily.suffixes(q)` | `q + 1` | Erase low categories and monotonically merge the remaining levels |
| `ProjectionFamily.intervals(q)` | `1 + q*(q + 1)//2` | Keep one category band, then monotonically relabel or reverse its category order |
| `ProjectionFamily.from_generators(q, generators)` | At most `2**q` | Compile the least family closed under the specified commands |
| `ProjectionFamily.from_masks(q, masks)` | Number of distinct supplied masks | An explicitly selected family; runtime closure checking still applies |

For any chosen family, a map is accepted only if the inverse image of every maintained mask belongs to that same family. This condition is checked before successor construction. A mask being present in a custom family does not by itself make filtering to that mask valid: the required intersections must be present too.

```python
from prism_core import ProjectionFamily, Prism, Record

family = ProjectionFamily.suffixes(4)
levels = Prism.from_records(
    [Record(3, "high"), Record(0, "low"), Record(2, "medium")],
    q=4,
    family=family,
)
assert family.admissible((None, 0, 1, 1))
result = levels.relabel((None, 0, 1, 1))
assert [x.payload for x in result] == ["high", "medium"]

# Compile just the survivor domains needed by a command vocabulary.
commands = [(None, 1, 2), (0, None, 2)]
compiled = ProjectionFamily.from_generators(3, commands)
assert all(compiled.admissible(command) for command in commands)
```

The full family is practical only for a small category alphabet. An arbitrary predicate over payload values is outside the constant-time operation contract. Such a predicate requires a maintained category assignment or a scan.

## Build the paper

The supplied PDF was compiled with Tectonic. A Tectonic installation can build the same source with:

```sh
cd paper
tectonic prism_sequences.tex
```

Its first run may need to download TeX resources into its cache. The source also works with conventional TeX distributions.

With a conventional TeX installation containing the packages used in the source:

```sh
latexmk -pdf -interaction=nonstopmode -halt-on-error -cd paper/prism_sequences.tex
```

Without `latexmk`, run `pdflatex` twice from `paper/` so its relative inputs resolve:

```sh
cd paper
pdflatex -interaction=nonstopmode -halt-on-error prism_sequences.tex
pdflatex -interaction=nonstopmode -halt-on-error prism_sequences.tex
```

The Makefile's `make pdf` uses Tectonic when available and otherwise invokes `latexmk`. Explicit targets are `make pdf-tectonic`, `make pdf-latexmk`, and `make pdf-pdflatex`; `make test` and `make experiment` run the respective Python programs. Building the supplied paper does not require re-running the experiments first because their paper inputs are included.

## Persistence, memory, and implementation scope

Nodes, roots, and map tables are immutable. Payloads are shared by identity; use immutable payload values when snapshot contents must be immutable. The optional mutable `Stats` object is instrumentation and is not part of a sequence value.

The current version's structural graph contains only its surviving projected records. Historical versions deliberately retain their own data. A surviving payload may itself reference other objects; those application-level references are outside the rope's structural-space guarantee.

Operation bounds exclude reclamation. In CPython, dropping the last reference to a large old version can synchronously destroy many nodes. The experiments retain source versions during measured operations. No constant wall-clock latency is claimed for reclaiming an arbitrarily large deleted history.

The prototype stores lengths, category histograms, normalized label maps, and reversal flags. It does not implement a generic payload monoid or a finger-tree backend. The paper's payload-measure extension and persistence-aware backend-lifting result are separate theoretical statements.
