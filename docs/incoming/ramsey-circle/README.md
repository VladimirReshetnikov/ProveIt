# Quadratic images and sharp thresholds for Ramsey sets on a circle

Open **ramsey-circle.pdf** for the paper. Its full LaTeX source is in **ramsey-circle.tex**.

Theorem 1.1 gives a counterexample to Strinz's conjecture SR-C6. The parameters are the squares of rational translates of one transcendental real. Theorem 3.1 classifies translates of rational functions in every degree, including real algebraic coefficients and shifts. Sections 2 and 4 give the quadratic rational map construction, its dense-set extension, and the optimal five-wise algebraic independence bound.

## Reproduce the checks

Use Python 3 with SymPy (tested with SymPy 1.14.0).

    python check_examples.py
    python check_resultant.py

The first script checks the shifted-square and cross-ratio identities, the eight-point cubic certificate, and the order-five zero of the nine-point cubic determinant. It also checks the diagonal minors for a nonpolynomial rational function of degree three. The second checks binary quadratic resultant identities and rational interpolation at five points. Both work with exact numbers or symbolic polynomials. Run with Python assertions enabled. The reference output is in **verification.txt**.

## Compile the manuscript

Use a standard TeX Live installation with pdfLaTeX and Latin Modern fonts.

    pdflatex -halt-on-error ramsey-circle.tex
    pdflatex -halt-on-error ramsey-circle.tex

The PDF contains clickable references to the source theorem, its Lean scope, the conjecture, and the prior work. The accompanying proofs are mathematical arguments with exact computational checks. The archive contains no new Lean formalization.
