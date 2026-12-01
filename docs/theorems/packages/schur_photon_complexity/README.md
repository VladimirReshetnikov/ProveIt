# Symmetry, entanglement depth, and the cost of a photon coincidence

Read **main.pdf** for the 13-page research note. The mathematical proofs and references are in the PDF and the corresponding TeX sources. The source revisions for both upstream permanent bounds are linked in the bibliography.

## Contents

| File | Subject |
| --- | --- |
| main.tex | Main LaTeX file, abstract, notation and introduction |
| dimension.tex | Exact dimension-dependent minimum, equality cases and effective one-mode population |
| depth.tex | Entanglement-partition bounds, optimal guaranteed order and a joint two-slot formula |
| classification.tex | Schur-sector vertex and face classification, entanglement depth and strong NP-completeness |
| optics.tex | Coincidence probability, arithmetic restriction and repository bounds |
| physical.tex | Lossless interpolation, deterministic subset selection, precision and finite rational input encoding |
| context.tex | Scope, prior art, further research questions and bibliography |
| verification/ | Five exact-arithmetic checks and their recorded output |

## Rebuild

From the archive directory, run the following with a standard TeX Live installation.

```sh
pdflatex -interaction=nonstopmode -halt-on-error main.tex
pdflatex -interaction=nonstopmode -halt-on-error main.tex
```

## Reproduce the finite checks

Use Python 3.10 or newer, with the five scripts in the same directory. They use the Python standard library.

```sh
python3 -B verification/check_symmetry_floor.py
python3 -B verification/verify_depth.py
python3 -B verification/verify_optics.py
python3 -B verification/verify_sectors.py
python3 -B verification/verify_selection.py
```

The optical checks include a fully antisymmetric input, complex entangled states, a mixed input and independent product states. The selection test compares exact Fourier interpolation against direct symmetric-projector sums. The sector checker compares row-wise partition addition against column packing. The scripts give finite checks of the formulas. They are independent of the upstream Lean projects. See the manuscript for the general proofs and the precise formalization status of the two upstream bounds.
