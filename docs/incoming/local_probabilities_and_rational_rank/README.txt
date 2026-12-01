LOCAL PROBABILITIES AND RATIONAL RANK
Research archive prepared for Vladimir Reshetnikov
November 30, 2026

This archive contains two independently readable mathematical papers,
their LaTeX sources, and exact computational checks.

PAPERS

optics/local_optical_probability.pdf
optics/local_optical_probability.tex

Local optical probabilities require superpolynomial smooth and
algebraic computation.

Accepting the permanent lower bounds in anthropics/formal-math, one
prescribed n-photon, 2n-mode transition probability requires
n^{Omega((log n)^{1/3})} scalar operations for uniform pointwise
multiplicative estimation on every neighborhood of the identity.
The proof handles randomization, finite branching, and bounded-arity
C^{2n} gates regular on forced paths. A second theorem allows arbitrary
arithmetic divisions through a border-complexity argument.

orthogonality/rational_orthogonal_rank.pdf
orthogonality/rational_orthogonal_rank.tex

Undecidable Rational Orthogonal Rank with Complete Local Realizability.

Accepting Hilbert-tenth undecidability over Q from openai/math, deciding
whether a graph has faithful rational orthogonal dimension three or
four is impossible on the stated certified input class. Every input
includes exact 3D witnesses over Q(sqrt(2)), Q(sqrt(17)), Q(sqrt(34))
and a 4D rational witness. The three quadratic witnesses certify 3D
realizability over every completion of Q. The graphs are connected,
bipartite, four-cycle-free Levi graphs with diameter at most four.
The paper also proves symmetric and positive-semidefinite minimum-rank
corollaries, an exact rational projector-synthesis corollary, and the
absence of a computable universal coordinate-height bound.

SCOPE AND RESEARCH STATUS

The accepted repository inputs and classical ingredients are identified
by theorem name, source path, and revision. The new transfers are proved
in the papers. The finite verification scripts check their indicated
identities and examples. Formalization of the new theorems in a proof
assistant remains a further verification task.

The literature comparison found close predecessors and credits them in
both papers. The combined refinements are proposed contributions.
Publication priority remains subject to specialist review.

The 33-vertex worked graph demonstrates the rational 3-versus-4
phenomenon. The everywhere-local assertion is proved for the general
construction using (t^2-2)(t^2-17)(t^2-34), as explained in the paper.

REPRODUCING THE COMPUTATIONS

Use Python 3.10 or newer. The optical check uses the standard library.
The graph check uses SymPy. The version used here was 1.14.0.

    python3 optics/bosoncheck.py
    python3 orthogonality/graphcheck.py
    python3 orthogonality/graphcheck.py --verify orthogonality/graph_example.json

To regenerate the exact graph certificates, run

    python3 orthogonality/graphcheck.py --export regenerated_graph.json

The graph constructor uses a fixed pseudorandom seed to select finite
generic-coordinate candidates. Every candidate is checked by exact
algebraic arithmetic. The general mathematical construction is proved
effective by enumeration in the paper.

BUILDING THE PDFS

A standard TeX Live or MiKTeX installation with pdflatex and the common
packages named in the preambles is sufficient. Bibliographies are
included in the TeX files. From this directory, run

    python3 build.py

The script performs three pdflatex passes for each paper. It leaves
compilation intermediates in each paper's directory.

OTHER FILES

sources.json records the precise repository inputs and sources inspected.
verification.txt records the checks performed for this archive.
requirements.txt records the tested Python dependency.
MANIFEST.sha256 lists the archive files' cryptographic hashes.
