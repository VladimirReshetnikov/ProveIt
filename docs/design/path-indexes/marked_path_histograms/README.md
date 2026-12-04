# An index for marked-path histograms

The eight-page paper proves a rectangular matrix multiplication bound and a matching reverse reduction for evaluating exact coverage histograms from terminal path sums. The half-power threshold and the 9/4 full-histogram exponent in the paper use the ProveIt catalog premise. The upper and reverse reductions themselves are independent of the numerical value of the matrix multiplication exponent.

## Files

| File | Contents |
| --- | --- |
| marked_path_histograms.tex and .pdf | Self-contained manuscript and compiled paper |
| code/marked_paths.py | DAG preprocessing, query, and explicit terminal-kernel API |
| code/products.py | Schoolbook and rectangular tiled Strassen products, truncated schoolbook and Karatsuba convolution |
| code/patches.py | Persistent additive forward-edge edits and independent enumeration checks |
| code/shortest_paths.py | Positive-length shortest-route queries on directed multigraphs with exact integer masses |
| code/hardness_demo.py | Positive twin reduction, quadratic construction of terminal sums, and recovery of rectangular products |
| code/verify.py | Exhaustive and seeded differential tests, secondary reductions, and multiplication counts |
| code/benchmark.py | Exact comparison with two full graph scans on a 256-layer DAG |
| validation.txt | Output of the four verification commands |

## Try the six-route example

Run Python 3.9 or later in the code directory. All code uses the standard library. Number DAG vertices in topological order. Each arc triple gives the source, target, and integer weight.

```python
from marked_paths import PathIndex
from patches import PatchVersion

# Vertex numbers stand for s, a, b, c, t.
edges = [(0, 1, 1), (0, 2, 1), (0, 4, 1), (1, 2, 1),
         (1, 3, 1), (2, 3, 1), (2, 4, 1), (3, 4, 1)]
base = PathIndex(5, edges)
ans = base.query(0, 4, [1, 2, 3])
assert ans.total == [1, 1, 3, 1]
assert ans.suppressed[2] == [2, 2, 2, 0]
assert ans.knockout[2] == [1, 0, 1, 0]
assert ans.through[2] == [1, 2, 1, 0]

# First two bins in a child version after adding the missing a-to-t arc.
original = PatchVersion(base)
child = original.add(1, 4, 1)
assert child.query(0, 4, [1, 2, 3], max_hits=1).total == [1, 2]
assert original.query(0, 4, [1, 2, 3], max_hits=1).total == [1, 1]
```

The paper's bin count is h = max_hits + 1. Queries count marked endpoints. The through profile counts other checkpoints on the routes through a given vertex. The knockout profile discards those routes. On a shortest-route query, knockout refers to the original set of shortest routes.

Pass backend="fast" to enable Strassen tiles and Karatsuba over Python integers. The default schoolbook backend makes small examples easy to inspect. Set threshold=1 to exercise the recursive formulas on small arrays. The fast backend has the elementary bound derived on page 4. The sharper rectangular exponent in the paper uses asymptotic matrix multiplication algorithms. Operation counts and bit complexity are separate, and no wall-clock crossover is claimed.

## Reproduce

```sh
cd code
python3 verify.py
python3 hardness_demo.py
python3 patches.py
python3 shortest_paths.py
python3 benchmark.py
```

From the package root, compile with Tectonic using `tectonic marked_path_histograms.tex` or run `latexmk -xelatex marked_path_histograms.tex` with a standard TeX installation. The paper has no external bibliography or figure files. Source links in the PDF point to the inspected ProveIt snapshot and primary publications.
