How often does a prime see a prescribed quadratic preimage tree?
November 30, 2026

arboreal.pdf is the nine-page research note. arboreal.tex is its
self-contained LaTeX source, including the two arithmetic tree diagrams.

The manuscript assumes the AxiomMath theorem on Dedekind zeta functions
of totally real fields. It gives proofs of the new arithmetic statements.
The Python checks below cover finite identities and examples. The new
theorems have not been formalized in a proof assistant.

Rebuild the manuscript in a standard TeX Live installation:

    pdflatex arboreal.tex
    pdflatex arboreal.tex

Run the checks from the checks directory with Python 3.9 or later.
They use the Python standard library and should run with assertions enabled.

    python3 verify.py
    python3 least_witnesses.py --audit-all

example-output.txt and least-witnesses-output.txt record those two runs.
The first program checks exact tree probabilities, finite automorphisms,
leaf character weights and a sample of modular roots. The second searches
all primes in order, even at primes of bad reduction, for the first
occurrence of each of the 14 full unordered shapes with at most five
splits. The audit compares two independent traversals at every prime.
