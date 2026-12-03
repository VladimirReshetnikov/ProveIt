# Exact distance queries in products of weighted trees

Open **tree_distance_oracles.pdf** for the paper. Its editable source is **tree_distance_oracles.tex**. Keep **distance_figure.tex** in the same directory when compiling. All Python programs use only the Python 3 standard library.

## Results and implementation

A record names one vertex in each of a collection of weighted trees. The index answers distances between specified pairs of stored records. The paper constructs integer features and sparse corrections. Its two uniform worst-case tradeoffs use the Alman–Vassilevska Williams thin integer-product oracle. The executable reference computes the same features and corrections and offers a sparse dot product or a table of repeated feature projections. The numerical worst-case theorem uses the imported algorithm. The programs test correctness and structural counts.

| File | Purpose |
| --- | --- |
| tree_index.py | Weighted trees, centroid factorization, sparse corrections and named-pair queries, including fixed integer powers |
| projection_tables.py | Optional table backend for repeated feature projections, with a configurable table budget and a reproducible example |
| tree_transport.py | Exact minimum transport cost for stored integer histograms on a weighted tree, plus exhaustive small matching checks |
| verify.py | Differential tests against shortest-path tables and finite path-rank checks |
| verify_exponents.py | Exact rational interval certificate for the two main tradeoffs |
| make_figure.py | Regenerates the three matrices in Figure 1 from the reference index |
| verification.txt | Recorded outputs from the supplied verification programs |

## Examples

From the extracted directory, run the following in Python.

```python
from tree_index import TreeProductIndex
from projection_tables import ProjectionTables
from tree_transport import TreeTransportIndex

trees = [[(0, 1, 3), (1, 2, 5)], [(0, 1, 2), (0, 2, 4)]]
left = [(2, 1), (1, 0)]
right = [(0, 2), (2, 1)]
index = TreeProductIndex(trees, left, right, leaf_limit=2)
assert index.query(0, 0) == 14
assert index.coarse(0, 0) + index.correction(0, 0) == 14
table = ProjectionTables(index, groups=2, max_cells=100)
assert table.query(0, 0) == 14

transport = TreeTransportIndex(trees[0], [[2, 0, 1]], [[0, 2, 1]], leaf_limit=1)
assert transport.query(0, 0) == 6
```

Vertices in each tree are numbered from zero through its edge count. An empty edge list represents one vertex. Each tree coordinate accepts repeated records, and edge lengths can be zero. The stopping threshold counts red and blue occurrences together. In the paper it is the ceiling of N/B. To evaluate a sum of squared tree distances, for example, pass `power=2` to `TreeProductIndex`. For histograms, `query` returns unnormalized transport cost. Dividing by positive common mass gives the Wasserstein distance between the normalized distributions.

## Reproduce

```sh
python3 -B verify.py
python3 -B tree_transport.py
python3 -B verify_exponents.py
python3 -B projection_tables.py
python3 -B make_figure.py
latexmk -pdf tree_distance_oracles.tex
```

The existing figure source is sufficient to compile the paper. A standard LaTeX distribution or Tectonic with its usual package bundle can build it. The included PDF was typeset directly from the enclosed LaTeX. The bibliography links to the precise ProveIt snapshot and the source papers.
