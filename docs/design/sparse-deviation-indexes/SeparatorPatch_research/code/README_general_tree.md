# General-tree reduction validator

This zero-dependency Python implementation checks the **exact sparse reduction**
underlying SeparatorPatch on arbitrary supplied degree-three tree
decompositions. It supports directed graphs, nonnegative integer edge weights,
zero-weight cycles, infinite weights, and arbitrary branching versions.

The implementation is intentionally small enough to inspect. It is **not** an
implementation of the general theorem's persistent top-tree layer. The
companion `path_index.py` supplies a faster, asymptotically faithful path case.

## Files

- `algebra.py`: complete min-plus boundary matrices, exact closure, and
  union/elimination. Distinct bag copies have distinct port labels.
- `persistent_avl.py`: immutable balanced map of the current edge overrides.
- `general_tree.py`: graph validation, port expansion, clean-component messages,
  precomputed clean corridors, LCA-closed virtual skeleton, and terminal-aware
  contraction.
- `test_general_tree.py`: original-graph Floyd--Warshall differential checks and
  adversarial regression cases.
- `run_general_experiments.py`: deterministic operation counts, saved in
  `../results/general_tree_results.json`.

Run from this directory:

```sh
python3 -m unittest -v test_general_tree
python3 run_general_experiments.py
```

The code requires Python 3.10 or newer and no third-party packages.

## Minimal example

```python
from general_tree import Edge, TreeIndex
from algebra import INF

index = TreeIndex(
    bags=[(0, 1), (1, 2)],
    tree_edges=[(0, 1)],
    edges=[Edge(0, 1, 3, owner=0), Edge(1, 2, 4, owner=1)],
)
a = index.baseline
b = a.set_edge(0, 10)       # Edge handles are zero-based input positions.
c = a.set_edge(1, INF)      # Branch independently from a.
assert a.distance(0, 2) == 7
assert b.distance(0, 2) == 14
assert c.distance(0, 2) == INF
assert b.restore(0).k == 0  # Restoration removes the deviation record.
assert a.fork() is a        # An immutable version is already a snapshot.
```

An edge's owner bag is fixed and must contain both endpoints. If omitted, the
validator finds a suitable bag. Its endpoint support is fixed; assigning
infinity disables a supported arc. An infinite baseline arc can be enabled
later. Parallel arcs are accepted by the validator and minimized when their
owner factors are assembled; the paper's simple-graph local-factor bound
assumes at most one supported arc per ordered pair.

## What the general-tree code actually does

For every bag occurrence of an original vertex, create a separate port.
Adjacent occurrences of a shared vertex are joined by two zero-cost arcs. Each
original graph arc belongs to its single owner bag. This port graph preserves
all original directed distances.

A clean directional message `directional[u,v]` summarizes only the component
on the `u` side of the removed decomposition edge `{u,v}`. Its boundary is the
ports of bag `u`. It cannot use an arc outside that component. This restriction
is necessary: unrestricted baseline distances could use an arc whose weight
is subsequently changed and thereby produce a stale shortcut.

A cached ancestor corridor contains its internal bags, their clean side
components, and the zero-cost connectors to its two endpoints. It excludes
**both endpoint local factors and their off-corridor branches**. Consequently,
each local factor is owned exactly once. This is equivalent to the paper's
pendant local-factor gadget, implemented here by explicit node aggregation.

A query pins the root, every changed edge's owner, and one fixed occurrence of
each query terminal. Adding LCAs produces a virtual tree with O(k+1) nodes.
Every virtual edge uses one cached clean corridor. At each virtual vertex,
unused incident directions are filled by the corresponding clean-component
messages. Bottom-up contraction retains the current bag ports and any query
terminal ports still needed. Terminal pins are temporary and do not alter a
version or its deviation count.

Each boundary matrix stores **all directed boundary-to-boundary distances**.
`glue` unions these complete boundary graphs, applies Floyd--Warshall closure,
and only then forgets interior ports. A single rectangular product is
insufficient because a shortest path may cross a shared separator repeatedly.

## Implemented complexity and deliberate differences from the theorem

Let N be the number of bags, b their maximum size, and k the number of current
edge overrides.

| Component | Implemented bound |
|---|---|
| Persistent override edit or restoration | O(log(k+2)) time and newly allocated AVL nodes |
| Fork | O(1) |
| Clean directional messages | O(N b³) boundary-algebra work |
| All-ancestor corridor table | O(N² b³) work and O(N² b²) retained matrix entries in the worst case |
| Cached corridor lookup | O(1) Python dictionary access |
| LCA queries in this validator | O(log(N+2)) using binary lifting |
| Construct virtual skeleton | O((k+1)(log(k+2)+log(N+2))) |
| Contract the skeleton | O((k+1)b³) boundary-algebra work for simple fixed support |

These costs describe the general-tree reference implementation. In particular,
the quadratic table and explicit O(k+1)-node contraction must not be cited as
evidence that the full general-tree logarithmic query theorem has been
implemented. Python dictionaries provide ordinary interpreter lookups;
deterministic RAM dictionary bounds are not being experimentally certified.

The static index also contains ordinary tree navigation arrays and baseline
arc ownership. Owner inference can scan bag occurrences; provide the owner
explicitly when assessing decomposition-oracle preprocessing costs.

## Validation coverage

The retained-version differential test makes 924 edits from arbitrary parent
versions on 22 randomly generated valid decompositions, checks 4,620 random
terminal-pair queries against Floyd--Warshall on the **original graph**, and
rechecks historical branches after further edits. It checks a virtual-skeleton
size bound and a constant boundary-size bound on each query. Separately, 1,200
arbitrary-branch AVL updates are compared with independent Python dictionaries.

The deterministic regressions include:

- a shortest path that must alternate between two separator pieces multiple
  times; a deliberately insufficient single cross-product returns infinity;
- a clean side subtree that creates an essential shortcut inside a collapsed
  corridor;
- a side-component message that must not import an outside baseline arc;
- terminal occurrence pinning and equality of distances between every relevant
  pair of port copies and the corresponding original vertices;
- zero cycles, disconnected graphs, infinite arc weights, arbitrary-precision
  integer weights, single-bag graphs, different decomposition roots, parallel
  arcs, and restoration to the baseline;
- rejection of negative or inexact finite weights, invalid running
  intersection, uncovered arcs, degree-four decompositions, unknown handles,
  and versions from a different index.

Finite distances use Python integers; `math.inf` is only a sentinel. Thus the
reference performs exact integer arithmetic, with its actual bit cost. The
paper's word-RAM arithmetic bounds require its stated word-size assumptions.

## Structural experiment

On directed path fixtures with one edited arc, the query visits three virtual
bags and performs exactly 161 counted min-plus relaxations for N=8,16,32,64.
The retained corridor counts are respectively 28,120,496,2016, exposing the
quadratic static-cache tradeoff. At fixed N=64, the relaxation counts for
k=0,1,2,4,8,16 are 64,161,246,416,756,1436, consistent with this validator's
explicit skeleton contraction. These are structural operation counts, not
wall-clock performance claims.
