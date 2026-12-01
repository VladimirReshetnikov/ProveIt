# Four theorems from recent mathematical proof repositories

Open **research_notes.pdf** for the complete volume. Its contents page and bookmarks open the four papers. Each paper is also supplied as a standalone PDF next to its LaTeX source.

| Folder under sources/ | Paper | Main imported input |
|---|---|---|
| ramsey | The exponent of many-color Ramsey multiplicity | OpenAI family 161 for the concrete bipartite application. The exponent identity is proved independently. |
| diophantine | Infinitely many integral points on smooth quartics and orbit intersections with Veronese varieties | OpenAI family 242 for the universal single-fold Diophantine representation. Poonen supplies the fixed automorphism orbit. |
| lucas | Which splitting laws are independent of Lucas ranks? | Classical algebraic number theory for finite tests. Dedekind RH on the indicated totally real fields for arbitrary sets of exact indices. Axiom Math's formal deduction uses three external literature statements. |
| gaussian | A degree-three threshold for connected correlations of stationary Gaussian squares | Anthropic's quantitative Hamiltonian-cycle circuit bound. A separate stronger bound uses OpenAI family 379 at manuscript level. |

The papers identify the steps contributed here, related work, and further questions. The new proofs are written in ordinary mathematics. Upstream Lean projects are referenced by theorem or repository location and were not rebuilt for this archive. None of the finite computations certify those upstream projects or establish historical priority.

## Reproduce the finite checks

From the extracted archive root, run the following commands using Python 3.10 or later. They require only the standard library.

~~~
python sources/ramsey/check_multiplicity.py
python sources/diophantine/check_examples.py
python sources/lucas/check_lucas.py --limit 1000000
python sources/gaussian/check_cumulants.py
~~~

Each paper directory includes the output from a completed run. The Ramsey script also accepts an explicit finite graph as JSON to evaluate the 35-vertex pattern by integer arithmetic. The Gaussian directory includes the constructor imported by its checker. The Diophantine script uses concrete sample systems. The existence theorem for the universal system uses a fixed single-fold polynomial and does not list its expanded coefficients.

## Rebuild the documents

Each article compiles independently with two pdfLaTeX passes on an ordinary TeX Live installation. To rebuild the articles and the collected PDF together, install PyMuPDF and run:

~~~
python sources/build_volume.py
~~~

The script locates the files relative to itself and regenerates research_notes.pdf at the archive root.
