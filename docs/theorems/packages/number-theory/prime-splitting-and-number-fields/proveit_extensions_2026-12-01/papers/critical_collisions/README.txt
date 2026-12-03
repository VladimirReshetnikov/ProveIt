THE CRITICAL COLLISION LAW FOR RANDOM ARITHMETIC MEASURES
December 1, 2026

Read paper.pdf for the complete statements and proofs.
paper.tex is its editable LaTeX source.

Main conclusions
----------------
1. Collision mass is controlled by a Poisson running maximum with only
   logarithmic error, including the exact L2 threshold.
2. Critical logarithmic fluctuations have a Brownian-running-maximum process
   limit and a half-normal one-time law. A drifted maximum describes the
   entire inverse-square-root critical window.
3. The critical measure has no L2 density. Singularity is not asserted.
4. Above the threshold, epsilon times the logarithm of density energy tends
   to an exponential distribution of rate 2, with a uniform Kolmogorov bound
   of order epsilon log(1/epsilon) for a fixed finite alphabet.
5. An explicit weighted-divisor version follows from the accepted theorem
   on prime-predecessor prime-factor partitions in the ProveIt web catalog.

Assumptions and scope
---------------------
The probability arguments are supplied with complete proofs, using standard
Poisson functional CLT/LIL, Sperner's inequality, and elementary measure
theory. Arithmetic uses the accepted OpenAI 011.2 theorem. Its prime-size
limit is taken before the shrinking collision-scale limit.

The Brownian-maximum and queueing mechanisms are classical. The candidate
contribution is their quantitative transfer to these collision probabilities
and density energies. Worldwide historical priority and Lean formalization
are not claimed.

Reproduction
------------
python3 code/verify_and_plot.py
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex

Python requirements: numpy, scipy, matplotlib.
LaTeX requires the standard packages named in paper.tex.

The script performs exact rational finite-series checks, scalar formula
checks, and fixed-seed simulations of the environmental Poisson maximum.
It writes results/verification.json and figures/critical_laws.pdf/.png.
It does not pretend to simulate the infinite near-critical density energy.

source_manifest.json records pinned repository source identities and roles.
results/pdf_quality.json records the PDF rendering check.
