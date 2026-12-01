# Quantitative sparse Szemerédi and weighted random Erdős recurrence

Research note, December 1, 2026.

- `main.tex`: complete LaTeX manuscript, with proofs, dependencies, comparison to prior work, and further research questions.
- `main.pdf`: compiled nine-page manuscript.
- `verify.py`: independent standard-library finite consistency checks (not a formal proof).
- `verification.json`: actual output of `python3 verify.py`.
- `sources.md`: source provenance and status of the imported result.
- `SHA256SUMS`: checksums of delivered files.

Rebuild with `pdflatex -interaction=nonstopmode -halt-on-error main.tex` twice; run `python3 verify.py` to reproduce the recorded checks.

## Principal results

With k fixed, let L = p N^(1/(k-1)) and sample each vertex of [N] independently with probability p.

1. Assuming the new quasipolynomial dense Szemerédi estimate, every subset of the sample of size at least exp(-a (log(2+L))^beta) pN contains more than L^(-gamma) p^k N^2 progressions, for each fixed 0 < gamma <= 1 and all sufficiently large L, except with exponentially small probability.
2. Without that input, the sample contains a progression-free subset of size at least exp(-B sqrt(log(2+L))) pN with the stated probability bound. The construction uses residues modulo a modulus comparable to max(1,L^(k-1)).
3. Sparse enumeration: an exp(-c m (log(2+L))^beta) fraction bound on m-subsets with few progressions.
4. Almost-sure weighted reciprocal-sum recurrence after suitable dyadic thinning; a complementary counterexample under arbitrary fixed polylogarithmic oversampling.

The main upper result is conditional on the supplied premise that the quantitative OpenAI theorem is correct. The published Lean documentation explicitly distinguishes the selected formalized reciprocal-sum consequence from the quantitative density estimate. This manuscript is not machine-formalized. The results are candidate research extensions, not a verified priority claim or a solution of the remaining intermediate weighted threshold.
