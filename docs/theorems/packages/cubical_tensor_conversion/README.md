# The square-root law for switched tensor networks

Research note, 2026-12-01. All source results are treated as correct, as requested. The new arguments are human-readable mathematical proofs conditional on those inputs, not new Lean-verified results.

## Contents

- `paper.pdf`: compiled 10-page manuscript.
- `paper.tex`: complete LaTeX manuscript; `table.tex` is a generated table fragment.
- `checks.py`: standard-library Python 3 regression checks (Python 3.11+ recommended), plus reproducible table generation.
- `checks.txt`: output of the executed checks.
- `sources.md`: source provenance and dependency map.
- `Makefile`: reproduction commands.

## Reproduce

Run `make` (requires `python3`, `pdflatex`, and standard AMS/Latin Modern/Hyperref/Booktabs LaTeX packages). Alternatively:

```sh
python3 checks.py
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

The Python checks do not enumerate the asymptotic spectrum or construct the existential local maps. They test the finite geometric inequalities, verify the cut-rate optimum for all cuts in dimensions 2, 3 and 4 using integer arithmetic, and numerically evaluate the Euclidean upper witness for the entropy coefficient. The proofs are in the manuscript.

## Principal results

- Sharp large-alphabet capacity for switched individual edge wires on a Boolean cube to any translation-invariant demand product, with anisotropic edge exponents.
- Exact order-1/log(q) entropy correction when the full antipodal displacement occurs, and convergence of all leading-optimal normalized wire metrics to an orthotope.
- An explicit binary-demand family: all flattening-rank inequalities allow a one-for-one rate, but the exact asymptotic local-restriction rate is asymptotic to 1/sqrt(d) for 2^d parties. The specified branch-selecting routing baseline is 1/d.

The source is a coherent direct sum, not the product of cube-edge wires. No deterministic LOCC, efficient algorithm, success-probability, or exact finite-q equality is claimed. The large-alphabet limit is separate from the tensor-power limit. The literature search was targeted rather than exhaustive, so priority is not certified.
