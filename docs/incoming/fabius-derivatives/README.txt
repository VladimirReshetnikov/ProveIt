Three universal derivatives and an obstruction at the fourth
Research note, November 2026

Read fabius.pdf for the statements and proofs. The standalone source
fabius.tex uses standard LaTeX packages. Rebuild with

    pdflatex fabius.tex
    pdflatex fabius.tex

Run the exact-rational examples and the certified bound for the
equal-triple prediction with

    python3 verify.py

Python 3.9 or later is sufficient. The script uses the standard
library. Exact wall heights are rounded only for display. The phase
asymptotics are proved in the paper, independently of the examples.

The starting cell identity and probability representation are linked in
the paper to the ProveIt snapshot b7d97c7142f09a3501704515d62473386c9e8f84.
The new theorems have mathematical proofs in the paper.
