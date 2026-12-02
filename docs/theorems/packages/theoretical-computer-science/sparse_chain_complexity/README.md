# The exact complexity of output-sparse matrix chains

Research note, December 2, 2026.

Given a fixed chain of dense rational matrices with at most O(n^s) nonzero entries in the final product, with unknown support, the paper proves the exact worst-case arithmetic exponent under the catalogued rectangular matrix multiplication equality and a deterministic sparse recovery theorem.

For square n-by-n matrices:

- Two factors: exponent 2 for s <= 3/2; s + 1/(4(s-1)) above that threshold.
- Three or more factors: exponent 2 for s <= 1; 1+s/2+1/(2s) above that threshold.
- At s=3/2, the exponents are 2 and 25/12, respectively. This is a strict matching upper/lower separation, not a claim of faster practical code.

The general theorem covers arbitrary fixed heterogeneous matrix dimensions, reduces the exponent computation to at most five profiles, and extends to a fixed sum of independent matrix chains, even if the summands are dense and only the sum is sparse.

## Files

- `paper.tex` and `paper.pdf`: 11-page proof, computational model, further questions, and source references.
- `phase_diagram.pdf`: vector figure included by the LaTeX source.
- `exponents.py`: exact rational exponent evaluator, formula and grid checks, optional plot generation.
- `exponent_checks.txt`: actual output (2,892 phase-formula checks, 13,000 profile-grid checks, 400 endpoint checks).
- `verify.py`: exact small-instance checks of minimum-dimension fan contraction, cyclic triangle restriction, padding, two-sided recovery, and cancellation in sums of chains.
- `verification.txt`: actual output (715 algebraic identity checks; 121 recovery cases and 333 nonempty recovery rounds, including 55 incorrect tentative updates corrected by subsequent rounds).
- `sources.md`: repository paths and blob SHAs, external literature, dependency audit.
- `Makefile`: rebuild instructions.
- `SHA256SUMS`: integrity manifest.

## Reproduce

Python 3 standard library suffices for the exact finite tests:

```
python3 exponents.py
python3 verify.py
```

The compiled paper uses standard pdfLaTeX with AMS packages, Latin Modern, microtype, graphicx, and hyperref. Rebuild with `make pdf` (the included vector figure is already generated). To regenerate it as well, install Matplotlib and run `python3 exponents.py --plot`. Verify archive payloads with `sha256sum -c SHA256SUMS`.

The reference tests deliberately do not implement the asymptotically fast rectangular algorithm or Graia's efficient sparse recovery scheme. They check algebraic reductions and the nested recovery invariant with exact fractions, elementary matrix multiplication and slow Vandermonde-based exhaustive decoding. The human-readable proof is not a new Lean formalization. Claims are conditional on the imported theorems and scoped to the exact arithmetic model over Q; no bit-complexity or publication priority claim is made.
