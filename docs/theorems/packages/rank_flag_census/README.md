# Exact rank census of multiquadratic fields and their twists

Read `paper.pdf` for the complete proof, or edit `paper.tex`. The Boolean theorem computes all-dimensional linear and affine weight histograms and rank-constrained flag counts of `c XOR Q(x) XOR f(Lx+b)` in fixed-parameter polynomial time in dimension, with parameter the number of marks. With three marks and the accepted ProveIt classification, it gives the same census for ranks over intermediate fields and inherited twists in the minimal-constituent regime.

The proof also supplies an exact conditional uniform sampling algorithm. The Python reference code implements the histogram and weight-constrained complete-flag counting (including adjacent-pair constraints), but not the sampler or a separate partial-flag API. It intentionally uses a noncanonical bounded-core key; large parameter-dependent constants are possible. The input is a succinct Boolean pattern, not a Weierstrass equation and number field from which actual ranks are determined. The new finite geometry theorem is unconditional; arithmetic applications are deductions from the accepted sources. No actual realizing curve or field is computed here, and no Lean formalization or worldwide novelty certification is claimed.

## Files

- `paper.tex`, `paper.pdf`: complete standalone manuscript.
- `census.py`: exact counting reference implementation, standard library only.
- `verify.py`, `verify_edges.py`, `verification.json`, `verification.log`, `edge_checks.log`: independent finite enumeration and closed-form checks, with recorded outcomes.
- `SOURCES.md`: dependency and comparison ledger, including the `web` subdirectory.
- `VALIDATION.md`: build and test scope.
- `SHA256SUMS`: content-integrity checks.

## Reproduce

From this directory, use Python 3.10+ and standard TeX Live:

```sh
sha256sum -c SHA256SUMS
python3 verify.py
python3 verify_edges.py
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

Verify checksums before rebuilding; rebuilt PDFs may differ in metadata. `verify.py` writes `verification_rerun.json`, leaving the delivered evidence unchanged. The tests are not a proof of the infinite theorems; that proof is in the manuscript.
