# The exact cost of structured Moore–Penrose inversion

Research extension dated 3 December 2026, based on the ProveIt theorem collection, including its `web` catalog.

**Start with `paper.pdf`** (10 pages); `paper.tex` is its complete source.

## Main results

For a real m-by-n Cauchy-like matrix A specified by displacement generators G,H of width r, the paper gives a deterministic algorithm for computing reverse generators L,R of width at most 3r for the Moore–Penrose pseudoinverse. The cost is soft-O((m+n) r^(omega_0-1)) for every feasible square multiplication exponent omega_0>2, at every ordinary rank of A. It also computes balanced batches of least-squares solutions and residuals. No random preconditioning, generic leading minors, or rank promise is needed.

Under the catalogued exact rectangular exponent and low-displacement-width lower bounds, the sharp square-matrix arithmetic exponents for r=n^(alpha+o(1)) are:

| Target | Exponent |
|---|---|
| Reverse generator of width O(r) | 1+5 alpha/4 |
| r simultaneous minimum-norm least-squares solutions | 1+5 alpha/4 |
| One scalar pairing of such a batch | 1+5 alpha/4 |
| Full dense pseudoinverse | 2 if alpha<=1/2; 1+alpha+1/(4 alpha) otherwise |

The lower exponents already hold with ordinary rank fixed to 2 floor(n/4). The compressed-output lower bound concerns actual Sylvester generators of width O(r), not arbitrary implicit encodings. The model counts exact scalar arithmetic, comparisons and input/output accesses; no bit-time or numerical-stability statement is implied.

The central algorithmic step uses the deterministic compressed nullspace theorem of Khichane–Neiger (arXiv:2603.02425v2, October 30, 2026). The present proof constructs a reconstructible block Cauchy transform of a singular augmented system and extracts only a thin subset of the returned nullspace basis. The generator identity and reductions are proved in the manuscript. The catalog claims are accepted as requested. The external nullspace theorem is cited and used, not re-proved. No worldwide novelty, independent peer review, or new Lean verification is claimed. No repository changes were made.

## Files

- `paper.tex`, `paper.pdf`: full mathematical manuscript, dependency boundary, proof and references.
- `verify.py`, `verification.json`: exact rational regression tests and actual passing output (43 matrix cases, 8,475 assertions). The imported structured nullspace algorithm is replaced by an independent dense exact reference computation in this code. No asymptotic implementation or benchmark is claimed.
- `SOURCES.md`: retrieved repository locations, blob IDs, external references and targeted novelty screen.
- `PROOF_AUDIT.md`: key proof checks, assumptions, edge cases and limitations.
- `Makefile`, `requirements.txt`: rebuild and verification instructions.
- `SHA256SUMS`: integrity hashes of the delivered files (excludes itself).

## Reproduction

Python 3 and SymPy 1.14.0, and pdfLaTeX with standard AMS, Latin Modern, geometry, microtype, booktabs, tabularx, fancyhdr, enumitem, xcolor and hyperref packages.

```sh
sha256sum -c SHA256SUMS
python -m pip install -r requirements.txt
python verify.py
make pdf
```

The numerical assertions are exact (rational matrices and rational exponent arithmetic). Rebuilding the PDF can change its bytes due to TeX metadata. Run the checksum check before modifying the files.
