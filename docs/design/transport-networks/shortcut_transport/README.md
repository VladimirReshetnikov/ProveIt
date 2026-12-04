# Pricing new links in a transport tree

The paper gives a static index for independent link proposals against a fixed tree with known edge tariffs and baseline supplies and demands. A single proposed link has a constant-time break-even test and a logarithmic-time exact cost and best tree exchange. Two links may share any part of their routes. The multi-link solvers support sparse changes in the balances as well.

## Read or build the paper

Open **paper/shortcut_transport.pdf**. The editable manuscript consists of **paper/shortcut_transport.tex**, **paper/fixed_rank.tex**, and the vector figure **paper/example.pdf**. From the paper directory run:

~~~sh
tectonic shortcut_transport.tex
~~~

Alternatively, run pdflatex twice from that directory. The figure can be regenerated with Matplotlib by running **python code/make_figure.py** from the archive root.

## Run the algorithms

All solvers and validators use the Python standard library. The reference was exercised with Python 3.12. From the archive root, run:

~~~sh
cd code
python test_tree_oracle.py
python test_two_chords.py
python test_overlay.py
python test_fixed_rank.py
python measure.py
~~~

The code directory's README describes the public interfaces and signed-flow convention. The general scaling solver accepts integral balances. The fixed-rank solver accepts exact rational data. A positive balance means supply. Every query starts from the same preprocessed tree.

## Reproduce the example in Figure 1

From the code directory:

~~~python
from tree_oracle import TreeOracle

tree = TreeOracle([-4, 3, -1, 2], [(0, 1, 3), (1, 2, 2), (2, 3, 1)])
assert tree.base_cost == 16
assert tree.break_even_price(3, 0) == 6
assert tree.shortcut(3, 0, price=1) == (10, 2)
assert tree.best_exchange(3, 0, price=1) == (10, 2, 3)
~~~

The final tuple identifies the new cost, the signed flow on the proposed link, and the child of the original tree edge that can be removed. Here two units use the link, and the old edge from vertex 3 to its parent carries zero.

## Verification and measurements

**verification.txt** contains the recorded test summaries. The tests use explicit edge deletions, flow enumeration on tiny graphs, and successive shortest augmentations in the original directed residual network. They check costs and returned flow witnesses. **code/measurements.csv** contains exact operation counts for Table 1. The two measured columns count different access types and exclude preprocessing.
