Ramsey multiplicity from the Sidorenko exponent
Research manuscript, November 30, 2026

Read paper.pdf for the complete proof. The source is paper.tex together
with regularity.tex and examples.tex. All three belong in the same directory.

To rebuild with a standard TeX Live installation
    latexmk -pdf paper.tex

To reproduce the finite checks using Python 3
    python3 verify.py

verification.txt contains the expected output. The checks verify incidence
data and small exact probability calculations. The general transfer theorem
is proved in the manuscript. Its application to the 35-vertex graph uses
Theorem 1.1 of the OpenAI Sidorenko manuscript at the pinned revision in the
bibliography. The expanded-simplex and triforce results use the published
one-colour theorems cited in the paper.
