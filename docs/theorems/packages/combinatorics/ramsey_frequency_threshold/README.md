# Exact Euclidean Ramsey thresholds for sampled trigonometric moment curves

Research note, 30 November 2026.

## Contents

- `ramsey_frequency_threshold.tex`: complete mathematical proof, including hypotheses, prior art, and further research questions.
- `ramsey_frequency_threshold.pdf`: compiled nine-page manuscript.
- `verify.py`: independent finite checks of the sumset formulas, confluent evaluation ranks, baseline second jet, and correction jets; Python standard library only.
- `verification.log`: actual output of the verification script.
- `sources.md`: provenance, prior-art notes and limits of the check.

## Reproduce

```sh
pdflatex -interaction=nonstopmode -halt-on-error ramsey_frequency_threshold.tex
pdflatex -interaction=nonstopmode -halt-on-error ramsey_frequency_threshold.tex
python3 verify.py
```

## Status

The only nonclassical imported theorem is OpenAI Math family 172's tensor-field characterization of finite Euclidean Ramsey sets. It is assumed correct as requested. The new theorem has a written proof for every finite integer sampling set, every finite positive integer frequency set, and all positive algebraic weights. The computational checks specialize x=2, using exact rational or finite-field arithmetic; they are not a formal proof. No new Lean verification or independent review is claimed. The literature check identified related special cases but not the complete frequency-sumset threshold; novelty is provisional.
