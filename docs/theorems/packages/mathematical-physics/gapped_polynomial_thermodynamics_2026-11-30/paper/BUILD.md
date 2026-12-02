# Rebuilding the PDF

The source uses standard LaTeX packages and Latin Modern fonts. On a fully
configured TeX Live or MiKTeX installation, run `pdflatex` three times from this
directory:

```sh
pdflatex -interaction=nonstopmode -halt-on-error noncomputable_equilibrium.tex
pdflatex -interaction=nonstopmode -halt-on-error noncomputable_equilibrium.tex
pdflatex -interaction=nonstopmode -halt-on-error noncomputable_equilibrium.tex
```

The bibliography is embedded in the source; no BibTeX step is needed.

## Offline fallback used for this archive

```sh
bash build_pdf.sh
```

The script first checks whether the format, LaTeX source, and font map are
available to kpathsea. If those generated resources are missing, but the
installed source/font files are present, it creates an isolated temporary
configuration. It searches the installed trees without database-only `!!`
prefixes, generates a `pdflatex` format with English hyphenation, and builds a
font map from the installed Latin Modern and AMS map files. It then runs three
document passes. It changes no system files and makes no network requests.

The default source locations are `/usr/share/texlive/texmf-dist` and
`/usr/share/texmf`. Override them with `TEX_DIST_ROOT` and `TEX_EXTRA_ROOT` if
necessary. `TEXBUILD_WORK` can name a directory in which to retain generated
format files and logs; otherwise the script prints its temporary directory.

The shipped PDF was built with pdfTeX 1.40.26, LaTeX2e 2024-11-01 patch level 2,
and the installed Latin Modern/AMS Type 1 fonts. The final compilation had no
undefined references, overfull boxes, or other LaTeX warnings. Font maps,
formats, and intermediate auxiliary files are build products and need not be
included in the archive.
