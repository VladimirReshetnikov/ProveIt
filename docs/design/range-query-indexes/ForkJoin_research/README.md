# ForkJoin — persistent range joins

Research package, 3 December 2026. `paper.pdf` is the compiled research paper; `paper.tex` is its complete LaTeX source. The paper proves unconditional online update/query/space bounds for a fully persistent (logically immutable) fixed-position array index and conditional improvements to history import, bulk updates and static query workloads using the supplied matrix multiplication exponents.

## Files

- `paper.tex`, `paper.pdf`: definitions, algorithms, proofs, complexity comparisons, model and limitations.
- `forkjoin.py`: exact Python reference; signed Euler-event compiler, block Gram, block splits, rectangle sums, heavy/light construction, equality/dominance and selection.
- `test_forkjoin.py`, `verification.txt`: deterministic differential and exhaustive small-instance tests and recorded output.
- `verify_exponents.py`, `exponents.csv`, `exponent_verification.txt`: independently executable numerical checks of the derived formulas and a workload table.
- `SOURCES.md`: source audit and distinction between imported and new results.

## Reproduce

Python 3.10+ (standard library only):

```sh
python test_forkjoin.py
python verify_exponents.py
```

A standard TeX Live installation with Latin Modern, AMS packages, microtype, geometry, booktabs, fancyhdr and hyperref suffices:

```sh
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

Minimal example (half-open ranges; zero-based positions and version handles):

```python
from forkjoin import ForkJoin
F = ForkJoin([(2,1), (1,1), (2,1), (3,1)], bits=3)
v = F.assign(0, 1, (2,1))
assert F.join(0, 0, 2, v, 1, 4) == 2
assert F.join(v, 0, 2, 0, 0, 4, dominance=True) == 2
```

The reference uses simple Python lists, a schoolbook heavy-product kernel, and a reconstructed Fenwick matrix after block splits. It verifies the mathematical identities and persistence semantics, not the asymptotic production implementation. It does not provide lock-free access, arbitrary position insertion/deletion, confluent merges, or history reclamation. The production theorem uses a known combined history budget and a shared mutable acceleration index with logically persistent versions. Nonnegative weights are required for rank selection. The fast multiplication upper bounds are assumed as instructed; no claim is made that the research has been peer reviewed or that the new structure beats all existing algorithms.
