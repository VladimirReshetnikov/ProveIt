# Three local shortenings of the Dirichlet GRH development

Read **report.pdf**. The recommended first change is the bordered Selmer twisting polynomial in section 1. Sections 2 and 3 give independent alternatives for Hecke continuation and for the marked-prime Frobenius estimate.

The source tree for the paper consists of report.tex and the three files in sections/. Run `latexmk -pdf report.tex` in this directory with a standard TeX Live installation. All mathematical arguments and source-scope conclusions are contained in the paper.

Two standalone Lean files prove the bordered determinant identity, the elementary kernel inclusion and injection, and the corrected single-edge cyclic weight identity. They import the pinned Mathlib and work without the project's private declarations. Read verification.txt for reproduction and the scope of the checks. The project-level Selmer adapter, Hecke continuation and full Frobenius substitution estimate are proposed mathematical replacements.

The evidence directory gives pinned source ranges, the proposal-directory comparison, and the individual Lean axiom reports. The checks directory contains executable symbolic, finite-arithmetic, and source-audit programs.
