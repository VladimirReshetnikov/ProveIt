# Polynomial-scale prime certificates for Frobenius identities

Research note dated 30 November 2026.

## Contents
- `frobenius_moments.tex`: complete mathematical argument, references, explicit constants and research questions.
- `frobenius_moments.pdf`: compiled 13-page article.
- `check_moments.py`: Python standard-library verification of finite combinatorial identities and a worked prime-sampling example.
- `verification.json`, `verification.log`: results of executing the verification script.

## Reproduction
Run `make` (or run `pdflatex -interaction=nonstopmode -halt-on-error frobenius_moments.tex` twice). LaTeX needs the packages listed in the preamble. Run `python3 check_moments.py` to regenerate the verification JSON and print the verification summary.

The mathematical results use the AxiomMath totally real/CM norm-twist ERH theorems as assumed inputs, as requested. The optional prime-field factorization algorithm from OpenAI family 142 is not necessary to compute fixed-degree root counts. The Anthropic catalogue was consulted but none of its listed results is required. The new proof is human-readable, not Lean-certified. The numerical checks verify finite identities and the illustrative quadratic-field example, not the analytic argument or the very large universal sampling cutoff. The claimed contribution is a proposed general extension of existing moment methods; publication priority and independent review have not been established.
