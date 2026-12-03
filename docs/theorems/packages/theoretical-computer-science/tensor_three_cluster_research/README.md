# The three-cluster principle for planar tensor spectra

Research note, 3 December 2026.

## Files

- `paper.tex`: complete manuscript, including statements, proofs, scope, source references, and further research questions.
- `paper.pdf`: compiled manuscript.
- `verify.py`: Python 3 standard-library checks; exact rational arithmetic for partition formulas, the approximation algorithm and the labeled pentagon decomposition certificate; floating arithmetic for the explicit triangle checks.
- `verification_output.txt`: output of the actual verification run.
- `SOURCE_AUDIT.md`: precise source paths, blob SHAs, and dependency map.

## Reproduce

```sh
python3 verify.py
latexmk -pdf -interaction=nonstopmode -halt-on-error paper.tex
```

The main geometry proof is independent of the spectral conjectures. The tensor consequences assume the catalogued OpenAI and ProveIt spectral-price theorems as instructed. This resolves the planar version of the odd-order circumradius question, not the unrestricted higher-dimensional question. No independent novelty certification, explicit hard tensors, or Lean formalization is claimed.
