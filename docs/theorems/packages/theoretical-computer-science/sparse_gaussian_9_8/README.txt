SPARSE GAUSSIAN DETERMINANTS: THE EXACT 9/8 EXPONENT
Research package prepared for Vladimir Reshetnikov, December 1, 2026

Start with paper.pdf. The complete mathematical source is paper.tex.

MAIN RESULT
An explicit family of simple graphs J_m of maximum degree three, with
N = 12 m^2 - 3 m vertices and M = 15 m^2 - 6 m edges, has the following
property. For any fixed eta > 0, exact evaluation of
    det(I + eta L_J(c)),  1 < c_e < 2,
has arithmetic exponent 9/8. The lower bound is
    (m^(9/4) - 2)/6
nonscalar multiplication/division gates; the upper bound is
O_epsilon(N^(9/8 + epsilon)) for every epsilon > 0, on dyadic m.
Every matrix has at most four nonzeros per row and spectrum in
[1, 1 + 12 eta]. The same exponent holds for a specified m-by-m block
of inverse entries. A weighted rooted-forest partition function is
exactly the determinant, so the scalar result has a counting interpretation.

IMPORTED PREMISE
As requested, the catalogued matrix-multiplication theorem is assumed
correct: geometric border rank(MM_m) >= m^(9/4), and matrix multiplication
has exponent 9/4. The new graph construction, transfer, upper algorithm,
and approximation contrast are proved in the paper. This package does
not independently verify the imported theorem.

SCOPE
The model is exact real rational arithmetic. The lower bound permits
arbitrary real constants and free affine operations. It is not an
unrestricted bit-complexity lower bound or an approximation lower bound.
The exponent is an infimum of achievable powers: the upper statement
allows every fixed positive power loss, not a proved leading-order
Theta(N^(9/8)) running time.

CONTENTS
  paper.tex, paper.pdf        Full statements, proofs, algorithm, citations
  code/                      Explicit constructions and verification programs
  figures/                   Reproducible mathematical illustrations
  verification/              Actual check outputs and proof-review notes
  provenance/                Pinned sources and comparison with earlier work
  FORMALIZATION.txt          Finite lemma and formalization roadmap
  Makefile                   Build and verification commands
  requirements.txt           Python dependencies
  SHA256SUMS.txt              Integrity hashes for the packaged files

REPRODUCIBILITY
  python3 -m pip install -r requirements.txt
  make verify
  make paper

Building the PDF also requires an installed pdfTeX/LaTeX distribution
with the packages used in paper.tex. The Python build helper can repair
a missing local pdflatex format using the installed offline LaTeX tree.

The reference elimination uses ordinary exact arithmetic at small sizes.
It does not implement the imported asymptotically fast matrix multiplication
algorithm. Its role is to check the finite graph and Schur-complement
construction, not to benchmark the exponent.

The work is a proposed new consequence of the supplied collection. The
source catalog and a targeted primary-literature review were checked for
overlap. No exhaustive priority certification or Lean verification is claimed.
