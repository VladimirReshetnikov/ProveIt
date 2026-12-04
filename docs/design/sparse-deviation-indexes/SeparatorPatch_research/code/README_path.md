# Fully persistent path-decomposition implementation

`path_index.py` is the fast executable specialization described in the paper.
It uses an immutable AVL tree over currently dirty bags, augmented with
complete distance-linkage products. A disjoint sparse table supplies products
over arbitrary unchanged baseline gaps. Both edits and arbitrary-terminal
distance queries use O(b³ log(k+2)) arithmetic/comparison operations, where b
is the largest bag size and k is the number of currently nonbaseline arcs.
An edit allocates O(b² log(k+2)) cells. The shared baseline costs
O(N b³ log(N+2)) construction time and O(N b² log(N+2)) cells for N bags.

These are exact arithmetic-operation bounds. Python's arbitrary-precision
integer arithmetic has a bit cost depending on the values. The implementation
accepts nonnegative integer weights and `math.inf`; finite floats are rejected.
The graph has fixed supported arcs and a supplied path decomposition. Vertex
IDs are dense integers starting at zero. Each arc has one supplied owner bag
containing both endpoints. Repeated directed endpoint pairs are rejected;
self-loops are accepted and recorded even though they do not improve a
nonnegative shortest distance.

## Example

Run from this directory:

```python
from math import inf
from path_index import Arc, PathIndex

index = PathIndex(
    bags=[(0, 1), (1, 2), (2, 3)],
    arcs=[Arc(0, 1, 0, 2), Arc(1, 2, 1, 3), Arc(2, 3, 2, 4)],
)
base = index.empty
branch = index.set_weight(base, 1, 10)
closed = index.set_weight(branch, 2, inf)
restored = index.restore(branch, 1)

assert index.distance(base, 0, 3) == 9
assert index.distance(branch, 0, 3) == 16
assert index.distance(closed, 0, 3) == inf
assert index.distance(restored, 0, 3) == 9
assert restored.deviations == 0
assert restored.root is None
assert index.fork(base) is base
```

Every version is immutable. Edits can branch from any retained version.
Queries do not modify any version or create a hidden cache.
`assign` is an alias of `set_weight`, matching the paper's operation name.

## Checks

```bash
python3 -m unittest -v test_path_index.py
python3 experiment_path.py
```

The nine tests include 18 randomly generated graph instances, 612 randomized
branch updates, and 1,260 full snapshot checks in that randomized suite,
including rechecks of retained historical versions. Each snapshot is compared
against full-graph Floyd–Warshall for every source-target pair. Other tests
cover dirty-gap products, AVL rotations and shuffled restorations, zero and
infinite weights, disconnected graphs, varying bag sizes and port orders,
same-bag queries, and shortest paths that make excursions outside the corridor
between the two home bags. A separate regression combines repeated bag sets,
permuted port orders, changing bag sizes, and arc owners in later repeated bags;
it checks every linkage interval in each of its retained scenarios.

`experiment_path.py` writes `../results/path_operation_counts.json` and `.csv`.
It excludes construction and replays eight updates, a distance query, eight
restorations, and another query on paths with 63, 255, 1,023, and 4,095 bags.
The measured structural counts and number/order of closures are identical
across these sizes. This checks independence from baseline length on that
workload; it is not a wall-clock benchmark or a substitute for the proof.

`materialize_weights` and `check_invariants` are diagnostic methods that scan
data and are not part of the logarithmic public operation interface.
