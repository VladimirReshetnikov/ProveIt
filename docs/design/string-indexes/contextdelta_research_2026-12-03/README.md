# ContextDelta

**Exact change queries for stateful annotations of persistent sequences.**

Research delivery prepared for Vladimir Reshetnikov, December 3, 2026.

The paper is [paper/contextdelta.pdf](paper/contextdelta.pdf). Its complete
LaTeX source is [paper/contextdelta.tex](paper/contextdelta.tex), with the
generated experimental table in `paper/validation_results.tex` and vector
figures in `figures/`.

## The result

Fix a deterministic finite-state machine that emits one annotation per input
position. Two persistent source versions of length `n` differ at `k` input
positions. ContextDelta prepares their **exact annotation mismatch count**
and a navigable comparison view in

    O(1 + k log(1 + n/k))

time, with `k = 0` interpreted as constant time. This bound is independent of
the number of output annotations that change. A single quote or mode switch
can change a whole suffix while preparation remains logarithmic.

After preparation:

- Count: `O(1)`.
- Mismatch prefix rank, range count, first position, or select: `O(log(n+1))`.
- Report `r` individual mismatches: `O(1 + r log(1+n/r))`.
- Report `t` maximal changed intervals: `O(1 + t log(1+n/t))`.

For an `s`-state machine, preprocessing takes expected `O(s² n)` time and
point substitutions from arbitrary historical versions take expected
amortized `O(s² log(n+1))` time. Query traversal is deterministic. The empty
word is handled in constant time.

The representation is exact. Hash-table collisions are resolved by full key
equality; there are no probabilistic string fingerprints. Canonical interning
recognizes canceled edits and independent equal builds in the same arena, so
`k` is the semantic difference in current sources, not a history length.

## Why it works

Every source block stores its final-state map `T[p]` and a matrix `D[p,q]`
counting output disagreements when **the same input block** is read from two
states. For adjacent blocks `X,Y`:

    T_XY[p]   = T_Y[T_X[p]]
    D_XY[p,q] = D_X[p,q] + D_Y[T_X[p], T_X[q]]

A comparison skips a canonical equal source block using the appropriate
matrix entry, even if the incoming states disagree and many annotations
change. Only blocks containing an actual source mismatch require comparison
recursion. The retained comparison view supports later mask navigation.

## Evidence included

The final validation passed **17 tests**, including **8,000** randomized
branch comparisons across **5,600** update versions, **193,898** rank checks,
**38,528** select checks, and **8,041** checks each for individual-position and
maximal-interval reporting. It includes forced dictionary collisions,
semantic cancellation, independent equal builds, all entry-state pairs of a
four-state fixture, malformed-handle rejection, and divergent future states
after an equal-output prefix.

The operation-count experiment contains 55 cases. For `n = 262144`, one input
change produces `262143` output mismatches, but preparation visits **37** node
pairs and retains 37 comparison nodes. The source update allocates 19 nodes
with 114 transition/disagreement table cells for the two-state machine.
An identical source from different initial states produces `262144` output
mismatches while preparation and interval reporting each visit one node.

These observations validate the proposed implementation and the mechanism of
the theorem. They are not production benchmarks against Durable7, editors,
or a specialized parity data structure. Timings are included with runtime
metadata and should be treated as machine-specific observations.

## Files

| Path | Purpose |
|---|---|
| `paper/contextdelta.pdf` | Complete paper with definitions, proofs, comparison, and limitations |
| `paper/contextdelta.tex` | Main LaTeX source |
| `paper/validation_results.tex` | Experimental section generated from the raw result files |
| `code/contextdelta.py` | Standalone reference implementation |
| `code/dense_oracle.py` | Independent literal machine execution |
| `code/test_contextdelta.py` | Correctness and API-contract validation |
| `code/benchmark_contextdelta.py` | Operation counts and measured timings |
| `code/README.md` | Executable API examples |
| `results/validation.json` | Recorded test results |
| `results/operation_counts.csv` | All 55 benchmark cases |
| `results/benchmark_summary.json` | Environment and measurement details |
| `figures/operation_counts.pdf` | Vector figure included in the paper |
| `figures/operation_counts.png` | Raster preview of the figure |
| `scripts/make_report.py` | Regenerates the paper's measured table and figures |
| `docs/PRIOR_ART.md` | Source audit and novelty boundary |
| `docs/CLAIMS.md` | Exact status of each claim |
| `docs/INTEGRATION.md` | Suggested Durable7 integration contract |
| `MANIFEST.sha256` | Checksums for all other delivered files |

## Reproduce

The data structure, validation, and benchmark require Python 3.10 or later
and only the standard library:

```sh
python3 code/test_contextdelta.py --output results/validation.json
python3 code/benchmark_contextdelta.py --output-dir results
```

To regenerate the figure and experimental section, install Matplotlib if it
is not already available:

```sh
python3 -m pip install -r requirements-figures.txt
python3 scripts/make_report.py
```

To compile the paper, use a standard TeX Live or MiKTeX installation:

```sh
cd paper
latexmk -pdf -interaction=nonstopmode -halt-on-error contextdelta.tex
```

`make all` runs these stages in order. Individual `make test`, `make benchmark`,
`make figures`, and `make paper` targets are also provided. Timings and elapsed
test durations will vary on rerun; deterministic operation counts and answers
should agree. Reproducing files changes their checksums from the delivered
manifest, as expected.

## Scope and originality

The inspected Durable7 contextual-rank implementation stores per-state
transition/event-count summaries. This delivery adds pair-state discrepancy
summaries, canonical source sharing, and a prepared comparison view. The
construction has a proved asymptotic advantage over literal replay and eager
one-word-per-annotation materialization for the stated queries.

Product automata, monoid summaries, hash-consing, and persistent tree
differencing are established ingredients. Related incremental lexers already
have logarithmic updates. The novelty claim is a proposed combination and
cross-version query interface; the literature search does not prove global
historical priority or an optimal bound among all data structures.

The implemented theorem requires a fixed finite machine, one output per
input position, fixed coordinate alignment, and a common canonical arena.
The prototype supports point assignments, not insertion/deletion or arbitrary
rope alignment. Memory includes all interned history. Generic monoid
comparison summaries and two fixed policy comparison are proved extensions
in the paper, not implemented features.

No remote repository was modified. The package is standalone and ready for
review or later integration into `docs/design`.
