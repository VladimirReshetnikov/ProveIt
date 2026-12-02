# Offline TeX runtime preparation

The installed pdfTeX engine and LaTeX sources were complete, but the
container had no generated `pdflatex.fmt` or `pdftex.map`. The local build
script fixes those omissions without changing system configuration or
downloading dependencies.

From the package root:

```bash
bash code/build_pdf.sh
```

The script initializes the format using the installed `pdflatex.ini` and
`latex.ltx`, combines the installed Latin Modern, Computer Modern, and
AMS-symbol map fragments, and points pdfLaTeX at those generated files.
Shell escape is disabled. The script runs three manuscript passes and
keeps their logs in its local build directory.

The runtime was tested with pdfTeX 1.40.26 (TeX Live 2025/dev/Debian),
LaTeX2e 2024-11-01 patch level 2, and L3 programming layer 2025-01-18.
The final Ewens section compiled as an isolated five-page document with
the manuscript's matching font, mathematics, and page geometry settings.
Its log had no overfull or underfull boxes and no font-map errors; the
only remaining warnings referred to citations and cross-references
defined outside the isolated section. All five rendered pages were
visually inspected. The final combined manuscript is compiled and
checked separately in the main build workflow.

The source archive need not include generated TeX formats or maps; the
script reproduces them from an installed TeX distribution. With a fully
configured TeX Live installation, ordinary `pdflatex` commands also work.
