PROVEIT GEOMETRY RESEARCH NOTES
November 28, 2026

Start with plane/flat_square.pdf. The paper constructs a C^1 isometric
embedding of the Euclidean square into a real Hilbert space for which
every translated Hilbert-Schmidt ellipsoid meets the surface in area
zero. This answers the question on p. 872 of Shklyaev (2025). The paper
also computes the dimension dependence of the enclosing cost.

ellipsoid/harmonic_ellipsoid.pdf concerns the complementary curve
problem. Its construction places every curve of length one in R^d in
one fixed ellipsoid with semiaxes 1/(2j), j=1,...,d. It extends the
alternating support and projection argument in ProveIt's space-worm notes.

squares/universal_square_packings.pdf gives an independent result from
ProveIt's Duijvestijn dissection. One specified set of rational tile
sizes realizes every infinite compact metrizable zero-dimensional space
as the set left uncovered by the tiles.

REPRODUCING THE FINITE CHECKS
From the extracted archive directory, with Python 3.8 or later, run

  python3 plane/check_spectrum.py
  python3 ellipsoid/verify_staircase.py
  python3 squares/verify_packings.py --levels 24

Each script uses the Python standard library. Run without the -O option
so Python assertions remain enabled. The spectral checks use floating
point. The staircase and packing certificates use exact arithmetic;
the displayed staircase volume comparisons are rounded for readability.

BUILDING THE PAPERS
Each PDF is accompanied by its self-contained LaTeX source. In the
directory of the corresponding paper, run the following command twice,
substituting its file name for NAME.tex, with an ordinary TeX Live
installation.

  pdflatex -halt-on-error NAME.tex

The three papers give mathematical proofs. The scripts check finite
instances, and the new theorems have not been formalized in a proof
assistant. Repository inputs and related research are cited in each paper.
