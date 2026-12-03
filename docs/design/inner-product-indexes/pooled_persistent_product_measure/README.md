# Pooled Persistent Product-Measure Index (PPMI)

Research manuscript for ProveIt / Durable7, 3 December 2026.

## Main result

Given any two historical snapshots of a fixed-dimensional nonnegative integer vector, answer prefix/range sums of their coordinatewise product, select by mass, find a successor, and report the positive coordinates. A binary specialization supports every Boolean combination of two persistent sets. Equal-width aligned dyadic blocks from different offsets may also be compared.

Let `D` be a power of two, `N` the known version capacity (including the zero root), `h = ceil(D^0.437)` and `L = 1 + floor((N-1)/h)`. Assuming the ProveIt web catalog's AF-F14 thin-product theorem with `L >= D^18`, the exact deterministic bounds are:

| Operation | Bound |
|---|---|
| Initialization | O(D log D) |
| Point assignment | O(N / D^0.437 * log D), globally amortized |
| Point read | O(log D) worst case |
| Total product mass | O(D^0.437) worst case |
| Rank, interval mass, select, successor | O(D^0.437 log D) worst case |
| Report k positive coordinates | O(min(D, (k+1) D^0.437 log D)) worst case |
| Retained/peak words and complete bulk build | O(N^2 / D^0.937 * log D) |

The new ingredient is the level-pooling invariant, which uses one scalar arena at each coordinate-tree depth instead of a separate high-capacity arena for each block. Each global edit adds exactly one local version per depth. The scalar midpoint/bridge/freeze mechanism is explicitly credited to the existing Landmark Gram index and re-proved in the paper. The compressed kernel is the assumed theorem of Alman and Vassilevska Williams.

The space improvement is polynomial compared to explicit raw-residual landmark tables; the paper proves a restricted representation barrier, not a general cell-probe lower bound. In a polynomial horizon, query time is also polynomially below a direct scan. This is a high-redundancy structure and not a universal improvement in every resource. The thin regime is extremely restrictive. The updates are amortized, not worst case.

## Files

- `paper.tex` — complete LaTeX source, definitions, proofs, comparison, and references.
- `paper.pdf` — compiled manuscript.
- `reference.py` — exact Python reference: level pooling, persistent vectors, retroactive landmarks, bridge rows, freeze scheduling, weighted and Boolean queries, aligned blocks, support reporting, bulk build.
- `verify.py` — deterministic semantic and invariant checks.
- `verification.txt` — actual output of the executed tests (106,611 counted assertions, plus invariants).
- `sources.md` — source provenance, actual review scope and limitations.
- `Makefile` — repeat tests and compile the paper.
- `SHA256SUMS` — file integrity manifest.

## Reproduce

```sh
python3 verify.py
latexmk -pdf -interaction=nonstopmode -halt-on-error paper.tex
sha256sum -c SHA256SUMS  # before rebuilding if checking delivered bytes
```

Python 3.10+ is required, with only the standard library. LaTeX requires standard AMS, lmodern, TikZ, hyperref, booktabs and tabularx packages.

Example:

```python
from reference import PPMI
p = PPMI(8, capacity=100, h=2, freeze_every=3, binary=True)
a = p.set(p.set(0, 2, 1), 5, 1)
b = p.set(p.set(0, 5, 1), 7, 1)
assert p.total(a, b) == 1
assert p.select(a, b, 1) == 5
assert p.report(a, b, mask=14) == [2, 5, 7]  # union
assert p.get(0, 5) == 0
```

All positions and block offsets are zero-based, intervals are half-open, and selection ranks are one-based. The default predicate is product mass. In binary mode, mask bit `2*a+b` chooses whether membership pair `(a,b)` is accepted. For example intersection=8, union=14, XOR=6, left-minus-right=4. Aligned queries accept `start_u`, `start_v`, and `size`, with starts multiples of the same power-of-two size; outputs use relative offsets. Invalid rank raises `ValueError`.

## Evidence and limits

The prototype uses explicit triangular tables to substitute for the static oracle. It exercises both the pending and sealed paths but **does not implement AF-F14**, does not realize the compressed theoretical storage bound, and is not a runtime benchmark. Python's dictionaries and arbitrary precision integers are also not a literal word-RAM implementation. The proofs are conventional mathematical proofs, not a machine-checked formalization. The imported theorem is accepted under the research task's assumption; its correctness was not independently established. No general publication-priority or unrestricted optimality claim is made. No changes were pushed to either repository.
