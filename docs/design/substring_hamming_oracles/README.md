# Faster exact Hamming distance oracles for arbitrary substrings

The paper studies two fixed sequences and queries that count mismatches between arbitrary equal-length substrings. Read **paper.pdf** for the statements, proofs, parameter ranges and cited comparisons. The included LaTeX source reproduces the paper.

For two length-\(n\) strings over an arbitrary word alphabet, the block index gives \(O(n^{2/7})\) worst-case query time and \(O(n^{12/7})\) retained words at a build budget of \(\widetilde O(n^{7/4})\), under the catalogued rectangular integer-product bound. The general-alphabet tradeoff of Boneh et al., CPM 2026, gives \(O(n^{1/2})\) queries at that build budget. Their sampled table uses less retained space at that operating point. At the same \(O(n^{2/7})\) query time and \(O(n^{12/7})\) retained space, their construction has build bound \(\widetilde O(n^{13/7})\).

For shorter query budgets the paper gives a second index using a compressed selected-entry product. It also gives a classical construction and an index for comparisons restricted to a known band of shifts.

## Run a query

With Python 3.11 or newer, run the following example from this directory. All indices are zero-based and lengths may be zero. String labels and hashable token identifiers are supported by the reference implementation.

~~~python
from block_hamming import BlockHammingOracle
from hamming_oracle import SubstringHammingOracle
from banded_hamming import BandedHammingOracle

s, t = "GATTACAGAT", "TAGATTACAT"
blocks = BlockHammingOracle(s, t, width=4, heavy_count=2, backend="packed")
assert blocks.distance(5, 0, 5) == 1  # CAGAT versus TAGAT

full = SubstringHammingOracle(s, t, macro=4, stride=2,
                             heavy_count=2, coarse_method="product")
assert full.distance(5, 0, 5) == 1
assert full.select_mismatch(5, 0, 5, 1) == 0

band = BandedHammingOracle(s, t, width=2, macro=4, stride=2, heavy_count=2)
assert band.distance(1, 3, 6) == 0  # ATTACA versus ATTACA
~~~

The Python classes implement the data layout, match decomposition, table construction and query algorithms. The block-only reference has a packed sliding-window backend and a literal dot-product backend. The full-prefix reference uses literal dot products for individual matrix entries. Its coarse builder accepts `coarse_method="product"` for explicit feature matrices or `"scan"` for an independently constructed diagonal table. The banded wrapper reuses that local oracle. The papers cited in `paper.tex` supply the accelerated matrix kernels used in the theoretical build and thin-entry bounds. The measured checks exercise correctness on small inputs. The scripts use only the Python standard library, apart from the optional plot generator.

## Reproduce the checks

~~~sh
python3 -B verify.py > actual_full.json
python3 -B verify_blocks.py > actual_blocks.json
python3 -B verify_band.py > actual_band.json
python3 -B check_bounds.py > actual_bounds.json
diff verification.json actual_full.json
diff block_verification.json actual_blocks.json
diff band_verification.json actual_band.json
diff bounds.json actual_bounds.json
~~~

`verify.py` exhausts the binary string pairs through length four and adds seeded tests with larger alphabets. `verify_blocks.py` checks block boundaries, packed and literal kernels, query answers and both input orders. `verify_band.py` checks local and cross-block comparisons, including shifts at the band edges. `check_bounds.py` evaluates the rational exponents exactly and checks the numerical inequalities used in the parameter examples.

## Rebuild the paper

Keep `paper.tex` and `tradeoff.pdf` in the same directory. A standard LaTeX distribution with pdfLaTeX can build the manuscript.

~~~sh
pdflatex -halt-on-error paper.tex
pdflatex -halt-on-error paper.tex
~~~

The figure is supplied as a vector PDF. To regenerate it, run `python3 plot_tradeoff.py` with Matplotlib installed before recompiling. The bibliography in the paper links to the primary sources and the pinned ProveIt files.
