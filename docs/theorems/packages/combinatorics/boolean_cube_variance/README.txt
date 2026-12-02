Prescribing Hamming weights in Boolean cube cells
Exact realization and sharp variance asymptotics
Research note, November 28, 2026

Read cube_variance.pdf. The complete editable source is cube_variance.tex.
The paper solves the cube-cell realization question in the ProveIt
Boolean-functions collection. Repository links and the earlier manuscript
are identified in the bibliography. The main construction uses parity
blocks and complementary coordinates. The refinement of the remainder
from O(log N/N^2) to O(1/N^2) invokes Keevash's existence theorem.

Build the paper with a conventional TeX Live installation
    pdflatex -halt-on-error cube_variance.tex
    pdflatex -halt-on-error cube_variance.tex

Reproduce the finite checks using Python 3.10 or later
    python3 verify.py
    python3 check_extremizers.py

Both programs use the standard library. Run with assertions enabled
(the default Python setting). Their combined output is verification.txt.

verify.py checks all 131072 Walsh coefficients in a 17-bit instance of
the general lift. It also checks finite sparse extremizing sequences
at orders 4 through 10 and exact formulas for five-point laws.

check_extremizers.py enumerates all vertices of the moment polytope on
{0,...,D} for 4 <= D <= 16. It independently checks the high Fourier
levels, attained degree and variance of the 22- and 25-bit examples
by enumerating their points. The exact finite-dimensional minimum over
every subset of these two cubes is not an output of those checks.
