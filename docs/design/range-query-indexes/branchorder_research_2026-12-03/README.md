# BranchOrder

Research package, December 3, 2026. A fully persistent fixed-length weighted array supporting range inversions and exact cross-version pairwise dominance/equality, with an atomic bulk-patch algorithm and optional compact-history mode.

## Files

- `paper.tex`, `paper.pdf`: self-contained research paper (proofs, model, complexity bounds, comparisons, limitations, references).
- `branchorder.py`: executable Python reference, including standard and compact modes; no external dependencies.
- `test_branchorder.py`, `test_compact.py`: fixed-seed differential and invariant tests.
- `test-output.txt`, `compact-output.txt`: actual recorded outputs.
- `verify_exponents.py`, `exponents.csv`, `exponent-output.txt`: numerical verification and recorded values of the analytic exponent curve.
- `SOURCES.md`: inspected repository paths and exact imported theorem dependency.
- `SHA256SUMS`: checksums for the archive contents.

## Reproduce

Requires Python 3.10+ for slotted dataclasses, and a standard TeX Live installation for the paper. Run in this directory:

```sh
sha256sum -c SHA256SUMS  # before rebuilding any files
python test_branchorder.py
python test_compact.py
python verify_exponents.py
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

## Example

```python
from branchorder import BranchOrder, CompactBranchOrder

# (ordered key, signed weight), with integer keys in [0, 16)
index = BranchOrder([(7, 1), (3, 1), (6, 1), (3, 1)], U=16)
a = index.root
b = index.patch(a, [(0, (2, 1)), (2, (9, 1))], bulk=True)
c = index.set(a, 1, (1, 2))  # branch from old version, not b
print(index.inv(a, (0, 4)))  # 4
print(index.inv(b, (0, 4)))  # 1
print(index.greater(a, c, (0, 2), (2, 4)))
print(index.equal(a, b, (0, 4), (0, 4)))

small = CompactBranchOrder([(7, 1), (3, 1), (6, 1)], U=16, spacing=2)
x = small.set(small.root, 0, (1, 1))
print(small.inv(x, (0, 3)))  # 0
```

All ranges are zero-based half-open. `greater(u,v,I,J)` counts the weighted ordered Cartesian product with the first key strictly greater than the second. Equality includes self-pairs when ranges overlap. `inv(v,I)` counts only pairs of distinct ordered positions `i<j` in the same interval. Pass unit weights for ordinary counts. `patch` takes distinct position assignments; `bulk=False` uses sequential point edits. `bucket` is an optional regular bucket capacity, not a complexity-tuned default. The compact class accepts point updates only. Version handles must belong to the index that created them. The prototype is not a production concurrent library.

## Status of claims

The backend-independent algebraic identities and persistence reductions are proved in the paper. Numerical rectangular-multiplication exponents are conditional on the accepted OpenAI family 379 / local rectangular exponent law. The Python backend uses classical exact integer multiplication and Python dictionary interning (exact keys, expected lookup time), not the hypothetical fast asymptotic product or deterministic balanced dictionary. The compact mode has amortized, not worst-case, update bounds. Tests do not verify the imported result or establish priority. No Lean proof of the new construction is supplied. The paper compares specified alternatives, not a verified global record.
