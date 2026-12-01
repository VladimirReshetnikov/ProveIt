Rational-point universality on nearly round algebraic spheres
===========================================================

Main source: near_round_undecidability.tex
Main output: near_round_undecidability.pdf (compile the source)

Compile the paper, from this directory:
  pdflatex -interaction=nonstopmode -halt-on-error near_round_undecidability.tex
  pdflatex -interaction=nonstopmode -halt-on-error near_round_undecidability.tex

Exact implementation checks (Python 3.10+ and SymPy):
  python3 code/verify_exact.py
The script writes verification_results.json in this directory.

Compile the supplied arithmetic circuit:
  python3 code/convex_sphere.py code/example_circuit.json --output example_compiled.json

The example encodes x^2-2=0. Its final degree-eight hypersurface is a smooth
strictly convex real sphere, but its only rational point is the known north pole.
The compiler does not solve arbitrary rational equations. It supplies a formula
and exact rational certificates for the geometric estimates in the paper.

Proof status:
* The construction, rational-point bijection, and geometric bounds are proved in
  the manuscript; the code checks identities and examples.
* The undecidability and Turing-degree corollaries accept OpenAI family 004 at
  commit 3344da59991ed94f9ba711217b29c1d760badfa6, as requested.
* There is no complete Lean formalization here.
* Ambient dimension varies. Real smoothness is not a claim of complex smoothness.
* A literature search found no exact earlier degree-eight near-sphere statement,
  but novelty and priority are not certified by that search.
