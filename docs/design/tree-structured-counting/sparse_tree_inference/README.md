# Sparse changes in exact inference on trees

The paper proves a worst-case bound for exact factor edits and one- or two-site marginals on a fixed tree. At a fixed number of states it takes O(log(k+2)) time per operation, where k is the number of currently changed factors. A two-state reduction to dynamic prefix products gives a matching lower bound for word-sized prime fields. The base is shared across independent mutable scenarios.

## Read and reproduce

Open **paper.pdf**. The main source is **paper.tex** and its four section files plus **references.tex** sit beside it. With TeX Live, build in the extracted directory using:

    pdflatex -halt-on-error paper.tex
    pdflatex -halt-on-error paper.tex

Run the code from that same directory with Python 3.9 or later. There are no third-party Python dependencies.

    python example.py
    python -m unittest discover -v
    python subdivision_experiment.py

The example reproduces the five-site calculation. The tests compare results with explicit matrix products, full-tree message passing and assignment enumeration. The last command prints the operation counts reported in the paper. The archive includes the recorded test run and counts.

## Using an index

Construct TreeBase(parents, unary, kernel, p), where p is prime. Vertex 0 is the root, parents[0] is -1, and every other parent has a lower index than its child. Each vertex has at most two children. An arbitrary finite tree can be converted using the equality-copy construction in the paper. Each unary is a length-d list; kernel[v] has parent states in its rows and child states in its columns. The constructor ignores kernel[0]. Treat the base as immutable.

Create separate scenarios with OnlineOverlay(base). Initially each has the base factors. Operations are:

| Call | Result |
| --- | --- |
| set_unary(v, weights), reset(v) | Replace or restore a unary factor. |
| set_edge(w, matrix), reset_edge(w) | Replace or restore the edge from parents[w] to w. |
| partition() | Return the current total modulo p. |
| marginal(v) | Return its unnormalized vector in state order. |
| joint(v, w) | Return the unnormalized table with v indexing the rows. |

Assigning a factor its base value removes the corresponding deviation. Distinct scenario objects can be interleaved on the same base. They do not share mutable state. For actual rational probabilities the theorem applies over the rational field; the supplied code uses modular arithmetic. Its outputs are residues. A zero partition is permitted.

## Files

| File | Contents |
| --- | --- |
| rank_paths.py | Static rank-reducing matrix path index, explicit products and vector application. |
| inference.py | Base model, Euler LCA, message precomputation, virtual-tree edits, and a simple evaluation backend. |
| online_overlay.py | Sparse online backend with an AVL event set and splay-based link-cut contraction. |
| test_rank_paths.py, test_inference.py, test_online_overlay.py | Independent reference calculations and regression cases. |
| example.py | Worked example from the paper. |
| subdivision_experiment.py, subdivision_counts.csv | Reproducible scaling experiment and recorded counts. |
| verification.txt | Output of the example and test run. |

The link-cut implementation uses amortized operations and ordinary Python dictionaries. Its two-site query performs d clamped singleton queries. The deterministic worst-case theorem uses a top tree with two exposed boundaries. Arithmetic, navigation, and support-size costs for the general construction are given separately in the paper.
