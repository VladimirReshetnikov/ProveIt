# ContextDelta reference implementation

Requires Python 3.10 or later; no third-party packages.

From the archive root:

```sh
python3 code/test_contextdelta.py --output results/validation.json
python3 code/benchmark_contextdelta.py --output-dir results
```

`contextdelta.py` implements the data structure. `dense_oracle.py` is an
independent left-to-right executor used for differential verification.

## Interface

```python
from contextdelta import ContextArena, quote_machine

arena = ContextArena(quote_machine())
v0 = arena.build([0] * 1024)
v1 = arena.update(v0, 0, 1)
view = arena.prepare(v0, v1, left_state=0, right_state=0)
assert view.count == 1023
assert view.rank(100) == 99       # disagreements in [0,100)
assert view.select(0) == 1        # zero-based mismatch ordinal
assert view.report() == list(range(1, 1024))
assert view.runs() == [(1, 1024)]
assert view.range_count(100, 200) == 100
assert view.first() == 1
assert not arena.source_equal(v0, v1)
assert arena.final_state(v1) == 1
assert view.stats.pair_visits == 21
```

Input tokens are integers in the machine's finite alphabet. Transition and
output tables are indexed by the entering state and token. An output is
emitted before following the corresponding transition. There is exactly one
output per input token. Output labels must have stable, pure, constant-cost
exact equality throughout the arena's lifetime; being hashable alone does not
make a mutable object suitable. Integer and short-string labels are natural.
The machine's tables are frozen tuples, the arena's public `machine` reference
is read-only, and version/comparison handles are frozen. Observational
statistics counters remain mutable and never determine query answers.

All compared versions must be in the same arena, have equal source lengths,
and use its fixed machine. Any historical version can be the parent of an
update. Independent builds of equal words in the same arena have equal root
identities. A source edit may cancel; historical edit counts play no role in
the comparison algorithm.
`source_equal` and `final_state` are constant-time operations. Invalid version
root identifiers are rejected, including negative identifiers that Python
would otherwise interpret as indices from the end of its node list.

`prepare` retains an explicit comparison frontier. Its count is a cached
integer. `rank`, `select`, `range_count`, `first`, `runs`, and `report` consume it without recomparing the
sources. `QueryStats` optionally records node visits for each of these queries.
`runs` returns maximal half-open mismatch intervals and skips both wholly
matching and wholly mismatching blocks in one step.

## Exactness and costs

The implementation does not use probabilistic fingerprints. Canonical source
nodes are interned by exact token or child-ID keys. A Python dictionary may
encounter hash collisions, but resolves them by exact equality. Expected
constant-time dictionary operations are required for the advertised expected
update cost. The prepared-comparison traversal is deterministic. The code
does not implement a deterministic worst-case constant-time interning table.

The implementation retains all allocated interned nodes and does not perform
arena garbage collection. It is a research prototype, not a production text
buffer. It supports fixed-length point assignments, not insertion/deletion,
general context-free parsing, arbitrary variable-length outputs, or edits to
the machine itself.

The benchmark CSV gives exact operation counts and measured timings on the
recorded Python/runtime environment. Timings do not constitute a comparison
against optimized editors, automata packages, or specialized parity indexes.
Each row is checked against dense execution. The one-quote example is chosen
to demonstrate long context propagation, not to claim superiority over an
algorithm specialized to quote parity.
