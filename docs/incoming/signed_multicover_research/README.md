# Subexponential exact counting of minimal dominating sets and minimal multicovers

Research package, December 1, 2026.

**Status:** a self-contained signed-reduction proof taking the recently claimed bounded-width exact model-counting algorithms as premises. Not a Lean formalization of the new theorem; priority has not been established. No claim that the reference Python DPLL oracle is subexponential.

## Contents

- `paper.tex`, `paper.pdf`: theorem statements, proofs, variable/width and time ledgers, corollaries, limitations and future questions.
- `signed_multicover.py`: actual compiler to two ordinary CNFs (DIMACS export), optional size and prefix restrictions, a reference exact counter, rank/unrank, sampling, source input encoding.
- `test_signed_multicover.py`, `tests.log`: small-instance regression checks with an independent brute-force test of single-deletion minimality.
- `example_even.cnf`, `example_odd.cnf`: an example compiled pair for the triangle graph (3 minimal dominating sets).
- `sources.md`: source theorem provenance and scope.

## Reproduce

Requires Python 3 (standard library) and a LaTeX distribution.

```sh
python test_signed_multicover.py
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

Reference example:

```python
from signed_multicover import *
rows = graph_rows(3, [(1,2),(2,3),(1,3)])
N, even, odd = compile_instance(3, rows, [1]*3)
assert dpll_count(N,even)-dpll_count(N,odd) == 3
assert count(3,rows,[1]*3,size=1) == 3
assert unrank(3,rows,[1]*3,0) == (0,0,1)
```

For a fast implementation supply an oracle of signature `oracle(nvars, clauses) -> exact_integer` to `count`, `rank_of`, `unrank`, or `sample`. The function `anthropic_encoding` produces the normalized source bit list and free-variable factor for the source theorem's input format; it does not implement its counting machine. Both counts must be exact. `dpll_count` is provided solely for reproducibility on small instances.

`rows` contains subsets of `{1,...,n}`; demands are positive integers. Graph rows are closed neighborhoods. Zero-demand rows may be dropped. The sampler returns a selection bitstring or `None` if there are no solutions.
