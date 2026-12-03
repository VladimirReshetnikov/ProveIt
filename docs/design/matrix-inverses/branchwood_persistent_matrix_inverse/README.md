# BranchWood — a two-scale fully persistent matrix inverse index

Research note, 3 December 2026.

## Main claim

In the exact field-arithmetic model, conditional on the full rectangular matrix-multiplication upper bounds recorded in ProveIt's OpenAI 379 Lean scope, BranchWood supports arbitrary online branching histories of nonsingular matrices with:

- amortized single-entry updates O_eps(n^(131/100 + eps));
- worst-case inverse-entry queries O(n^(12991/9920));
- worst-case determinant queries O(1);
- space O(n^2 + U n^(37/31)), retaining all U accepted updates.

The new design uses replay-safe midpoint checkpoints, immutable differences of inverse matrices, and shared bordered LDU records. Its weaker-input variant (square and dual upper bounds only) has balanced exponent 43/32. The paper proves the guarantees, compares with a same-model single-scale design, and describes a DAG path-sum application.

The work does not claim an unconditional world record, a worst-case update guarantee, or a proof of the imported exponent theorem. The reference uses classical kernels, not the assumed asymptotically fast ones. This is a research design, not a shipping Durable7 port. All operations are exact over a fixed prime field in the prototype; no floating-point or bit-complexity claims for arbitrary rational matrices are made. No GitHub repository was modified.

## Contents

| File | Description |
|---|---|
| `paper.tex` / `paper.pdf` | LaTeX source and compiled research paper |
| `branchwood.py` | Standalone Python reference implementation |
| `verify.py` | Deterministic seeded tests and exact exponent checks |
| `verification.txt` | Recorded successful test run |
| `sources.md` | Reviewed repository files, pinned upstream references, and prior work |
| `Makefile` | Rebuild the PDF and rerun the tests |
| `SHA256SUMS` | Checksums of the distributed files (except itself) |

## Reproduce

Requires Python 3.10+ and a normal TeX Live distribution with `latexmk`, `pdflatex`, AMS, TikZ, and Latin Modern. The verification program uses only the Python standard library.

```sh
python3 verify.py
latexmk -pdf -interaction=nonstopmode -halt-on-error paper.tex
```

Example:

```python
from branchwood import BranchWood

# All arithmetic modulo the fixed prime 101.
ds = BranchWood([[1, 0], [0, 1]], p=101, b=1, B=2)
a = ds.update(0, 0, 1, 7)
b = ds.update(0, 1, 0, 3)  # independent branch from root
assert ds.query(a, 0, 1) == 94
assert ds.query(b, 1, 0) == 98
assert ds.query(0, 0, 1) == 0
assert ds.determinant(a) == ds.determinant(b) == 1
```

`update` adds an increment, not an assignment. Coordinates are zero-based. A singular update raises `ValueError` without adding a version. The constructor assumes the modulus is prime. Version handles remain valid; internal metadata is append-only in the logical sense, not a thread-safe concurrent implementation.
