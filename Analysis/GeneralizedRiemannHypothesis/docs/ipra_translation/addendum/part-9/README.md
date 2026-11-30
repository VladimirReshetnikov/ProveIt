# Dirichlet GRH in intuitionistic primitive recursive arithmetic

**Translation Addendum X** · 30 November 2026

Read **report.pdf**. Its editable master source is **report.tex**, with the sections in the topic folders. The report uses the Dirichlet proof and the arithmetic definitions at ProveIt revision [2d326cea3c0e8a023c41e25b119ba6a80709e55d](https://github.com/VladimirReshetnikov/ProveIt/tree/2d326cea3c0e8a023c41e25b119ba6a80709e55d). At this revision the repository stores Addenda VIII and IX in the folders named part-7 and part-8.

The new closed exact-window equivalence concerns the literal sentence with its original degree and cutoff offsets. The compiled prime product and its binary floor are proved monotone at all cutoffs in the object calculus. A finite Selberg sieve gives the paper bound 111²(m+1)⁷L⁴ < 4y for any failed input. The boundary verifier proves explicit finite-height margins on the right of the critical line, including at the heights of 35 simple zeros counted across thirteen character tables. Two further sections treat extension-field witnesses for local theta jets and evaluation of real Bessel periods and correlations. The uniform determinant comparison on the true marked columns in a conservative theory and the unrestricted derivation of GRH in iPRA remain open.

| Contents | Role |
|---|---|
| arithmetic/ | Object proofs for the exact interval, cutoff monotonicity, the sieve receiver and the polynomial cofactor. Paper sieve and exact rational replay. |
| boundary/ | Dyadic polynomial models, rigorous edge bounds, winding verification, and the complete record of the 416 rectangles. |
| local/ | Field-degree and precision bounds, a forced ramification example, and finite-ring replays. |
| period/ | Source normalization, compact moments, tail bounds, arithmetic proof terms, and exact tests. |
| determinant/ | Codimension bound for the same marked columns, frame change and complementary-minor checks. |
| provenance/ | Pinned primary sources, object-module import inventory, finite and Lean replay transcripts, and upstream license. |
| assembly.tex | Connection to the main inequality and status of the 21 translation obligations. |

## Reproduce the finite computations

Use Python 3.10 or later with assertions enabled. The six calculations here use the standard library.

~~~sh
python3 -B verify.py
~~~

The boundary check regenerates the Euler–Maclaurin models and all segment subdivisions and compares their windings, margins and edge counts with the saved JSON. In each row, cells are ordered by the nonnegative height interval. Each pair comprises the central rectangle and the right rectangle. Its three integer entries are the winding, number of edges, and a lower bound on the boundary modulus multiplied by 65,536 and rounded down. Negative heights follow by conjugating the character.

## Reproduce the object proofs

Use a clean ProveIt checkout at the commit linked above with the root project's pinned Lake dependencies and Lean 4.32.0. From this extracted folder run

~~~sh
python3 -B verify_lean.py /absolute/path/to/ProveIt
~~~

Use the optional argument --lake to name an explicit matching Lake executable. The script checks the root commit and dependency revisions, builds the root arithmetic prerequisites, applies the repository's own supplemental import adapter, and recompiles the supplemental and new modules in a fresh directory. The final replay covers seven delivered modules, 30 advertised declarations and 44 supplemental imports. The transcript identifies every audited declaration. Its host axiom inventory is restricted to propext, Classical.choice and Quot.sound. The result type of each declaration determines the claim established inside the object calculus. Root project artifacts may be cached; all listed supplemental imports and new modules are compiled afresh. The analytic Lean 4.35.0 project was inspected at source level.

## Rebuild the paper and check the distribution

With standard TeX Live and pdfLaTeX, run the following in the extracted folder.

~~~sh
pdflatex -halt-on-error report.tex
pdflatex -halt-on-error report.tex
pdflatex -halt-on-error report.tex
~~~

Verify the originally distributed bytes with the following command before rebuilding the PDF.

~~~sh
sha256sum -c SHA256SUMS
~~~

The final PDF was compiled from the included source. Different TeX installations and build dates can change its byte hash.
