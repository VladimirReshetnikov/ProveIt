# Undecidable rational product ground states on planar subcubic quantum systems

Research package, 1 December 2026.

* `paper.pdf`: 11-page research manuscript with complete mathematical derivations, assuming the supplied H10(Q) result for the computability consequence.
* `paper.tex`: standalone LaTeX source.
* `verify.py`: arithmetic-circuit and planar graph compiler, exact witness and projector checks. The `Circuit` and `Compiler` classes can be used for arbitrary division-free circuits with integer constants, with `Circuit.selector(f)` adding the local-solubility gadget. The default run checks x^2-4 and x^2-2. The sample instances use explicit integer bilinear forms in lieu of dense matrices; the row-space projector formula in the paper specifies their exact conversion.
* `yes_instance.json`, `no_instance.json`: generated examples with graph, row libraries and local dimension.
* `verification.json`, `verification.log`: actual exact checks, graph sizes and tested moduli.
* `SOURCES.md`: repository source audit and related-work check.
* `requirements.txt`, `Makefile`: reproduction commands.

The claimed theorem concerns real rational local amplitudes, not the ordinary complex quantum satisfiability problem. All constructed Hamiltonians are frustration free, with a known real product state over Q(sqrt(2)); rational product exact attainment is the only undecidable question. All formal statements are conditional on the supplied rational Hilbert tenth theorem where indicated. The construction itself is unconditional. No priority, refereeing, or Lean validation is claimed. The sample code does not decide H10(Q).

## Reproduce

With Python 3.10+, install `pip install -r requirements.txt` and run `python verify.py`. The code uses exact rational or quadratic-algebraic arithmetic and modular arithmetic, not floating-point tolerances. To compile the manuscript, run `pdflatex -interaction=nonstopmode -halt-on-error paper.tex` twice (or `make pdf`).
