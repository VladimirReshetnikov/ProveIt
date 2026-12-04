# Reference algorithms

The programs use Python 3 and its standard library. Run the commands in this directory. The single-link and general-network validation suites use integers. The two-link suite also exercises exact rational arithmetic and large integers. Vertices have indices from 0 through $n-1$. A positive entry in `demands` is a supply.

## One shortcut

```python
from tree_oracle import TreeOracle

edges = [(0, 1, 4), (1, 2, 2), (2, 3, 3)]
tree = TreeOracle([6, 0, 0, -6], edges)
assert tree.base_cost == 54
assert tree.break_even_price(0, 3) == 9
assert tree.shortcut(0, 3, price=1, capacity=2) == (38, 2)
assert tree.best_exchange(0, 3, price=1) == (6, 6, 3)
```

Six units travel from vertex 0 to vertex 3 on the original tree at unit cost 9. A shortcut priced at 1 saves 8 for each unit it carries. At capacity 2 it saves 16. With unlimited capacity it can carry all six units. The returned child 3 identifies the original edge from 2 to 3, which can then be removed.

* `TreeOracle(demands, edges, root=0)` accepts nonnegative undirected tree edge lengths and balanced demands. Sorted flow coordinates, two persistent root-path histograms and an Euler-walk range-minimum table take $O(n\log(n+1))$ operations and words.
* `break_even_price(u,v)` returns the nonnegative threshold below which a symmetric, positive-capacity shortcut yields a strict improvement. It takes $O(1)$ operations.
* `shortcut(u,v,price,capacity=None,reverse_price=None)` returns minimum cost and signed forward flow. An omitted capacity permits unlimited flow. An omitted reverse price uses the forward price. It takes $O(\log(n+1))$ operations.
* `best_exchange(u,v,price)` returns cost, signed forward flow and the child of one removable parent-edge on the cycle. Equal-cost outcomes retain the original tree and return `(base_cost, 0, None)`. Setting `force=True` requires a deletion and returns the best possible exchanged tree, even when the cost increases. Both forms take $O(\log(n+1))$ operations.
* `path_cost(a,d,z)` gives the cost on edges strictly below ancestor `a` through descendant `d` after adding `z` to each upward flow. `path_slope(a,d)` gives the sum of edge weights times the sign of the base flow, and the total zero-flow edge weight. The two methods take logarithmic and constant time, respectively.

The operation counts use unit-cost arithmetic and indexed word access. Python integer sizes affect measured running time.

## Two or more links

`two_shortcuts(index, first, second)` in `two_chords.py` accepts two `(source, destination, price)` triples. The result contains the minimum cost, both optimal signed flows, and the common dual slope. It supports exact integers and `fractions.Fraction` values.

`solve_overlay(index, links, edits)` in `overlay.py` accepts any number of symmetric uncapacitated links as endpoint-price triples and balanced `(vertex, change_in_supply)` edits. It returns the minimum cost, signed link flows, and tree-path increments. `jointly_improves(index, links)` checks for strict savings with unchanged balances. Both functions treat each query independently. The overlay optimizer uses integral balances and the implementation checks for integral link prices.

`solve_fixed_rank(index, links, edits)` in `fixed_rank.py` accepts the same symmetric link and sparse edit representation with exact rational data (integers or `fractions.Fraction`). It implements the magnitude-independent fixed-rank theorem using implicit shifted breakpoint lists, recursive hyperplane tests and subgradient support inequalities. It returns the minimum cost, signed link flows and path increments. Facet enumeration makes this reference most suitable for small numbers of links.

## Independent small-instance checks

```sh
python test_tree_oracle.py
python test_two_chords.py
python test_overlay.py
python test_fixed_rank.py
```

`reference_flow.py` implements successive shortest augmentations with Bellman–Ford on a directed residual network. It uses the original vertices, supplies and edge capacities. `test_tree_oracle.py` checks the oracle optimum against this independent solver, fixes the returned shortcut flow to check its cost, and removes the returned cycle edge to check the exchange witness. It exhausts a three-vertex path family and adds 180 random trees with seed 11003. Expected totals are 216 trees, 3,365 directed path segments, 18,828 shortcut queries, 10,769 threshold checks, 3,626 optional exchange checks, and 2,485 forced-exchange queries checked against every permitted deletion.
