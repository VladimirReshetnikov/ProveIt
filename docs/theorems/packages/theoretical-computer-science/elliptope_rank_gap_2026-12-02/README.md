# The two–three rank barrier in rational correlation matrices

Research package, 2 December 2026.

**Main result:** an unconditional effective reduction from rational polynomial solvability to the rational minimum rank of a compact linearly constrained correlation-matrix set. Every output has rank 2 or 3 over Q, rank 2 over R, an explicit integral rank-3 witness, three quadratic-field rank-2 certificates, and rational strictly feasible positive definite points arbitrarily close to the identity. The undecidability and Turing-degree conclusions assume the rational Hilbert-tenth result in ProveIt's web catalog, OpenAI family 004. The sign inequalities are part of the model; the p-adic statement concerns the equalities only.

Files:

- `paper.tex`, `paper.pdf` — self-contained proof of the reduction and consequences (8 pages).
- `compiler.py` — exact Python 3 compiler and independent certificate checker, standard library only.
- `test_compiler.py` — deterministic tests of the Laurent identity at arbitrary rational assignments and witness checks.
- `no_root.json` — polynomial 1, rank 3 over Q, rank 2 over the three quadratic fields.
- `has_root.json` — polynomial x²−9, additional rank-2 certificate over Q.
- `verification.txt` — observed test results.
- `sources.md` — source provenance and comparison.
- `SHA256SUMS` — integrity hashes.

## Reproduce

```sh
pdflatex -halt-on-error -interaction=nonstopmode paper.tex
pdflatex -halt-on-error -interaction=nonstopmode paper.tex
python3 test_compiler.py
python3 compiler.py '1' -o no_root.json
python3 compiler.py 'x*x-9' --root '{"x":3}' -o has_root.json
python3 compiler.py --verify no_root.json
python3 compiler.py --verify has_root.json
sha256sum -c SHA256SUMS
```

The input grammar is integer literals, identifiers, addition, subtraction, multiplication, and nonnegative integer powers. The optional `--root` takes a dictionary mapping polynomial variable names to exact rational numbers (strings such as `"1/3"` are supported). No solution search or floating-point rank estimation is used. The known no-root example is justified by the theorem, not by failed search. The certificate file is sparse: a term `[i,j,k]` denotes `k*C[i,j]`; `eq` means sum equals zero, `ge` means sum is nonnegative; the diagonal is one, and the matrix is PSD. All indices are zero-based. A field coordinate `[a,b]` means `a+b*sqrt(d)` with exact rational strings. The trace-average interior is `(I + (C+C^sigma)/2)/2` for any supplied quadratic Gram certificate. The tests verify the linear constraints and strict signs; positive definiteness follows from the proved convex-combination formula.

**Limitations:** not formalized in Lean; no independent referee review; not a proof of the source arithmetic premise or a historical-priority certification. No claim about partial-entry-only completion or equality-only correlation slices. The construction is illustrative, not optimized for matrix order or certificate bit length.
