# An anisotropic Gaussian propeller law

Research report, 2 December 2026. Derived from the Gaussian propeller theorem (OpenAI family 096) in the ProveIt theorem collection, including its `web` subdirectory.

## Contents

- `anisotropic_propeller.tex`: complete LaTeX manuscript and proofs.
- `anisotropic_propeller.pdf`: compiled 10-page manuscript.
- `phase_diagram.pdf`: vector figure used in the manuscript.
- `verify_and_plot.py`: exact symbolic identity checks, reproducible random-angle sanity checks, Gaussian sector Hermite quadrature, and figure generator.
- `verification.txt`: output of the executed verification script.
- `requirements.txt`: Python dependencies.

## Build

The manuscript can be compiled directly because its figure is included:

```sh
pdflatex -interaction=nonstopmode -halt-on-error anisotropic_propeller.tex
pdflatex -interaction=nonstopmode -halt-on-error anisotropic_propeller.tex
```

To regenerate the figure and verification output (Python 3):

```sh
python -m pip install -r requirements.txt
python verify_and_plot.py
```

## Status and limitations

The rank-two sharp spectral formula, equality classification, trace envelope for trace at most twice the largest eigenvalue, and second-order expansion have direct mathematical proofs in the manuscript. For larger trace the sharp envelope imports the all-dimensional Gaussian propeller bound, accepted as stipulated. The comparison with every binary partition in the cubic-gain theorem uses classical Borell Gaussian noise stability. The cubic coefficient is a proved lower bound for the optimal value, not a matching upper bound; the precise positive-correlation transition remains open here. No new Lean verification is claimed. Symbolic checks establish algebraic identities only, while random-angle tests and numerical quadrature are sanity checks, not proofs or certified numerical bounds.

A targeted search of the ProveIt catalog and external literature was conducted; no identical anisotropic result was located, but this is not an exhaustive novelty certification. The source statement and its pinned upstream manuscript are linked in the references; the report records the blob SHA of the catalog statement. No repository writes were made.
