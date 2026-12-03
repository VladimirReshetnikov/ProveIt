# A certified improvement for zero-free intervals of square frequencies

Research note, 2 December 2026. Read `paper.pdf` for the full proof.

## Main result

Writing `M(A)` for the maximal zero-free interval length (circle units) for nonzero real trigonometric polynomials supported on frequencies ±A, we prove

```
limsup_N N sup_{K>=0} M({N^2, ..., (N+K)^2}) <= 0.23621.
```

The previous ProveIt bound is 0.2388259804569; its reported lower constant is sqrt(3)-3/2 = 0.2320508075689. The new bound closes about 38.6% of the remaining gap. The more general transfer theorem applies to every strictly increasing positive integer sequence a_n ~ c n^d, d>1, under its explicit covering hypothesis. The supplied certificate proves the same bound for c N M_N whenever a_n ~ c n^2.

The upper bound is self-contained apart from a finite computational certificate; the exact verifier uses only the Python standard library. The historical lower bound is accepted from the catalog for comparison. The result is neither a proof of existence of the limit nor an optimality or priority claim.

## Files

- `paper.tex`, `paper.pdf`: complete six-page mathematical manuscript.
- `certificate.json`: exact rational covering densities; 2,280 rows.
- `verify_certificate.py`: standalone rational checker for the certificate.
- `verification.txt`: actual output of the verifier.
- `search_certificate.py`: optional floating-point LP used to find candidates. The solver is not part of the proof.
- `SOURCES.md`: source selection, provenance and scope.
- `Makefile`: compile and verify.
- `SHA256SUMS`: integrity hashes.

## Reproduce

```
sha256sum -c SHA256SUMS
python3 verify_certificate.py
make pdf
```

Python 3.9+ is sufficient for the verifier. A TeX Live installation with pdfLaTeX, AMS packages, Latin Modern, microtype, booktabs, xcolor, geometry and hyperref suffices for the PDF.

Optional LP search (NumPy and SciPy):

```
python3 search_certificate.py
python3 -c 'from verify_certificate import verify; verify("candidate.json")'
```

This may produce a different candidate depending on solver version; it never overwrites the certified data. It is not guaranteed to pass the bound if the solver returns a different feasible solution. The delivered exact certificate does pass. The PDF has been compiled and visually inspected. No repository changes were made.
