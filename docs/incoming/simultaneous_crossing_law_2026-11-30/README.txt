SIMULTANEOUS CROSSING DECOMPOSITIONS OVER EVERY FIELD
A restricted Fock construction and a sharp weighted rank law
Research synthesis dated November 30, 2026

Start with paper.pdf. The complete mathematical source is paper.tex plus
the seven section files. No upstream repository checkout is needed to
read, compile, or run the included finite verifiers.

RESULT
======
For C(i,j,k,l)=[i=l][j=k], let r and c denote matrix ranks across
(i,j)|(k,l) and (i,k)|(j,l). We construct polynomially many pieces in
logarithmic dimension, over every fixed field, controlling both ranks
of every same piece. If the alphabet sizes are 2^(an+o(n)), 2^(bn+o(n)),
the geometric-mean cost has upper exponent sqrt(a^2+b^2); the full
weighted cost profile is given in Theorem 1.2 of the paper (the theorem
number follows automatic LaTeX numbering).

Using the explicitly stated Euclidean-price package EP from the pinned
OpenAI manuscript, every decomposition obeys

  sum_t sqrt(r_t c_t) >= 2^sqrt((log_2 N)^2+(log_2 M)^2).

The finite lower bound extends to all weights and prescribed border
rank budgets. Under EP the upper and lower asymptotic exponents agree.

STATUS AND DEPENDENCIES
=======================
The upper construction, local operator identities, unit pairing, and
partition entropy argument are proved in the paper. The lower/optimality
claims use EP as an external theorem package. Its exact needed properties
are listed explicitly; the entire source theorem was not independently
rebuilt. No complete Lean formalization of this extension is included.

The restricted Heisenberg quotient is established work of Li and Mu.
The locality mechanism and characteristic-zero simultaneous crossing
construction originate in Anthropic's paper. OpenAI provides the price
and spectral framework. Related all-field separate-cut constructions and
known sqrt(2) exponents are credited. A bounded literature search did not
locate this exact simultaneous weighted statement. Global novelty,
priority, expert acceptance, and a named open-problem breakthrough are
not certified by this archive.

FILES
=====
paper.pdf                         Complete research note
paper.tex                         Main LaTeX source and bibliography
sections/*.tex                    Full proofs and reproduction appendix
figures/weighted_profile.pdf       Vector figure used by LaTeX
figures/weighted_profile.png       Raster preview of the same figure
code/make_figures.py               Regenerate the analytic figure
code/verify_recursive.py           Recursive exact mode implementation
code/verify_direct.py              Independent direct normal-order modes
verification/*_results.json        Per-piece exact rank results
verification/summary.json          Reproduction status and run counts
verification/proof_review.txt      Internal model-assisted proof review
formalization_plan.txt             Concrete remaining Lean obligations
provenance/sources.json            Pinned source paths and hashes
provenance/novelty_scope.txt        Attribution and novelty boundary
SHA256SUMS.txt                     Integrity hashes for packaged files

REPRODUCTION
============
From this directory, using Python 3:

  python3 code/verify_recursive.py
  python3 code/verify_direct.py

These two scripts need only the Python standard library. They assert the
crossing identity, two operator orders, appropriate support/grade checks,
and both exact rank bounds. They write their results to verification/.
The recorded total is thirteen runs: six exact-energy and seven cumulative
cases, in characteristics 2, 3, and 5. The largest case has 33 pieces of
an 8-by-9 crossing and two 72-by-72 flattenings per piece. Finite checks
supplement the proofs; they do not establish an infinite theorem.

To regenerate the scientific figure (NumPy and Matplotlib required):

  python3 code/make_figures.py

To compile the paper (standard TeX Live with latexmk/pdfLaTeX):

  latexmk -pdf -interaction=nonstopmode -halt-on-error paper.tex

The prebuilt vector figure is included, so compiling the document does
not require running the plotting script. Alternatively run pdflatex on
paper.tex twice, or until all cross-references settle.

Neither the scripts nor the manuscript claim a new SAT running time,
matrix multiplication exponent, or a formal verification of the complete
upstream repositories. The optimality statement concerns the specified
simultaneous local decomposition resource, conditional on EP.
