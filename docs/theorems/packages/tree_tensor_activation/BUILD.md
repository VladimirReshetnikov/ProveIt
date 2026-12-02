# Reproduce the package

Run commands from this directory.

## Exact checks

Python 3.10 or later, standard library only:

```bash
python3 code/exact_checks.py --output data/checks.json
```

The result should report all checks passed. The script verifies explicit restrictions and arithmetic; it does not numerically search for optimal tensor subrank.

## Figures

Requires NumPy, SciPy, and Matplotlib:

```bash
python3 code/make_figures.py
```

## PDF

Requires a standard TeX installation with pdfLaTeX, latexmk, AMS packages, Latin Modern (including its font maps), TikZ, microtype, geometry, fancyhdr, hyperref, xurl, mathtools, graphicx, booktabs, array, longtable, xcolor, and enumitem:

```bash
latexmk -pdf -halt-on-error -interaction=nonstopmode paper.tex
```

The bibliography is contained in `paper.tex`; BibTeX is not required. The manuscript loads its section files and the two PDF figures. Intermediate LaTeX files are not included in the delivered archive.

## Checksums

On systems with GNU coreutils:

```bash
sha256sum -c MANIFEST.sha256
```

Checksums describe the delivered snapshot. Rebuilding figures, the PDF, or the JSON report can change file bytes or metadata even when the mathematics and check outcomes are unchanged.
