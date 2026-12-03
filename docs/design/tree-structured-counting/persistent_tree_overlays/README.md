# Exact partition queries on a persistent tree with temporary edges

The manuscript is **paper.pdf**. Its complete LaTeX source, including the figure and bibliography, is **paper.tex**.

The index maintains versions of a weighted finite-state tree. A temporary query gives a list of extra pair interactions and unary observations. It returns a partition sum modulo a chosen integer or saturated at a chosen positive threshold. Persistent replacements can branch from any previous version.

## Running the reference code

Use Python 3.10 or later. All Python dependencies are in the standard library. Run the following from the extracted directory.

```sh
python test_tree_index.py
python test_blocks.py
python test_overlay.py
python examples.py
```

The first and third commands print fixed-seed verification counts. The second checks the block solver against independent calculations, including a 4,000-cycle cactus and one width-two block with 998 cycles. The last command verifies the six-site example and the cubic matching reduction, then regenerates **operation_counts.csv**.

To compile the paper on a TeX Live installation with Latin Modern, TikZ, microtype and standard LaTeX packages, run the following commands.

```sh
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

## Example

```python
from tree_index import Arithmetic, TreeIndex

hard_core = (1, 1, 1, 0)
tree = TreeIndex(
    2,
    [(1, 1)] * 6,
    [(v, v + 1, hard_core) for v in range(5)],
    Arithmetic(modulus=97),
)
close_cycle = [(0, 5, hard_core)]
print(tree.query(tree.base))                         # 21
print(tree.query(tree.base, close_cycle))            # 18
print(tree.query(tree.base, close_cycle, [(0, (0, 1))]))  # 5
child = tree.set_vertex(tree.base, 2, (1, 0))
print(tree.query(child, close_cycle))                # 13
print(tree.query(tree.base, close_cycle))            # 18
```

Vertices in the primary front end are numbered from 0. Pair tables are flat in row-major order, with the first table axis belonging to the first listed vertex. Construction takes a nonempty tree of maximum degree three. Section 3 gives the equality-copy transformation for other host trees. Choose `Arithmetic(cap=2)` with indicator weights to distinguish no solution, a unique solution, and at least two. Supplying `Arithmetic()` enables unrestricted integer calculations for small cases, with size-dependent arithmetic costs.

## Files and scope

| File | Contents |
| --- | --- |
| paper.tex, paper.pdf | Manuscript, proofs, primary references and scope of the comparisons |
| tree_index.py | Persistent contraction hierarchy, joint factor extraction, point and batch replacements, overlay query API |
| block_backend.py | Block decomposition, unary messages, low-degree reductions and exact residual enumeration |
| overlay.py | Independent binary heavy-light implementation with persistent segment trees and endpoint conditioning |
| test_tree_index.py | Conditional entries, public queries and evidence, branching and batch edits, arithmetic domains |
| test_blocks.py | Block contraction, including loops, opposite orientations, high total cycle rank and width two |
| test_overlay.py | Independent full-assignment comparisons and long-path regression cases |
| examples.py, operation_counts.csv | Worked examples and deterministic counts of opened gates and frontier factors |
| verification.txt | Output of the bundled correctness checks |

The Python code implements the query reduction and an elementary exact solver. Formula (1) uses the ProveIt contraction theorem for the hard residual blocks. The optional SPQR refinement in Corollary 6 is also a paper algorithm. The recorded counts describe tree access, correctness and core sizes. The executable uses Python hash tables. The paper specifies deterministic RAM implementations for the worst-case bounds.
