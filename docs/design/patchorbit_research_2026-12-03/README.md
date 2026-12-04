# PatchOrbit

**Exact function iteration after sparse online rewiring.**

Prepared for Vladimir Reshetnikov, 3 December 2026.

Read `paper.pdf`; the LaTeX entry point is `paper.tex`. This archive
includes the full paper, proofs, complete mutable reference implementation,
independent exact checks, source manifest, and reproducible structural
measurements. It does not require an external repository checkout.

## Main result

Preprocess a fixed successor function `f0` on `n` vertices. Maintain
arbitrary online successor assignments, and let `k` be the number of
**currently changed** successors. Restoring a value to `f0` reduces `k`.

After O(n log(n+2)) shared preprocessing, the proposed structure supports:

| Operation | Deterministic worst-case construction |
| --- | --- |
| Assign or restore one successor | O(log(k+2)) |
| Return the state after t transitions | O(log(k+2)) |
| First time one state reaches another, or unreachable | O(log(k+2)) |
| Tail length, cycle period, and first cycle state | O(log(k+2)) |
| Additional current logical storage | O(k+1) |

This uses a published worst-case top-tree backend. It improves the
O(log n) ordinary dynamic pointer-following comparator when
log(k+2) = o(log n), for example to O(log log n) when k is polylogarithmic
in n. With k = Theta(n), it has the same logarithmic scale.

The key representation is a maintained weighted functional graph with at
most 8k vertices between queries. Every source and current target of an
override is protected. Cycle anchors and necessary lowest common
ancestors connect the remaining baseline paths. Each endpoint insertion
or removal causes only constant structural changes, including after
restoration. Weighted edges store actual original transition counts.

## Exactly what is implemented

| Variant | Status |
| --- | --- |
| Static O(1)-query baseline ancestor/jump/LCA index | Complete |
| Online current-support compression and exact weighted queries | Complete |
| Mutable splay link-cut backend | Complete; O(Q log(K+2)) graph work over Q operations of peak support K |
| Deterministic worst-case top-tree backend | Proved construction using a published interface; not implemented here |
| Fully persistent O(log²(k+2)) variant, with O(1) forks | Proved logical-memory simulation; not implemented here |

Python sparse metadata uses ordinary dictionaries. The deterministic
theorem uses balanced maps and direct child-list handles. The prototype
does use linked child lists, so reading a sole child does not scan past
hash-table tombstones. Live record counts are not claims about Python's
reserved allocator capacity. Arbitrarily large integer jump counts are
accepted exactly but carry their usual bit-arithmetic cost; the stated
RAM bounds assume word-sized counts.

## Quick example

Run `python3 code/example.py`, or import from the `code` directory:

```python
from patchorbit import PatchOrbit

p = PatchOrbit([0] + list(range(11)))
p.set_successor(3, 9)
assert p.jump(11, 10) == 8
assert p.orbit(11) == (2, 7, 9)  # tail, period, first cycle vertex
assert p.first_hit(11, 4) == 7
assert p.first_hit(11, 0) is None
p.restore(3)
assert p.support == 0
```

`set_successor`, `restore`, `jump`, `orbit`, `first_hit`, and `successor`
validate vertex labels. Valid labels are integers from 0 through n-1.
`jump` accepts nonnegative integer counts. Queries preserve the logical
function but may restructure the mutable backend. This object is not
thread-safe and does not expose a persistent snapshot method. Independent
mutable scenarios can share one immutable `BaseGraph` instance.

## Reproduce

Python 3.10+ and its standard library suffice:

```sh
python3 reproduce.py
```

The script executes independent raw-pointer and expanded-weight oracles,
small exhaustive cases, randomized histories, adversarial component and
reference-count cases, the example, and operation-count experiments. It
writes `results/summary.json`, the detailed test summaries, CSV data,
and `results/reproduction.log`. Figure generation is optional:

```sh
python3 code/make_figures.py
```

That command requires Matplotlib and uses the recorded CSV data. The
figures are already included. Rebuild the paper with TeX Live:

```sh
pdflatex -halt-on-error paper.tex
pdflatex -halt-on-error paper.tex
```

`tectonic paper.tex` is an alternative build command.

## Research status and comparison

This is a scoped research construction, not a claim of established
publication priority or universal optimality. It is unconditional: it
does not rely on new matrix multiplication exponents or unverified
theorem-catalog premises. It uses established static ancestor and
dynamic-tree structures. The paper proves the maintained sparse
reduction and a separate persistence corollary.

Virtual-tree and stable-path compression are prior art. In particular,
Sacha's offline auxiliary-tree tutorial explicitly includes functional
graphs. The proposed distinction is online maintenance in **current**
support, with arbitrary cross-component rewiring, restoration, exact
weighted orbit queries, and a clearly separated branching-persistent
construction. `SOURCES.md` gives the primary references and the exact
Durable7/ProveIt snapshots reviewed.

The structure is suitable for pre-enumerated deterministic simulations,
single-next-hop routing policies, redirect chains, and fixed-transition
automata with sparse exceptions. It does not solve arbitrary directed
reachability, enumerate an implicit exponential state space, or make
baseline replacement free.

## Artifact map

- `paper.tex`, `persistence.tex`, `results_section.tex`, `references.tex`:
  complete LaTeX source; `paper.pdf`: compiled paper.
- `code/`: full mutable implementation, independent tests, example and
  measurement/plot scripts.
- `results/`: executed exact-check summaries, CSV data and transcript.
- `figures/`: PDF and PNG operation-count figure.
- `CLAIMS.md`: guarantees, proofs, and implementation boundaries.
- `SOURCES.md`, `sources.json`: bibliography, pinned repository review,
  and prior-art scope.
- `verification/`: independent audits and resolved findings.
- `SHA256SUMS`: integrity hashes of the final package files.

No remote repository changes were made as part of this standalone delivery.

