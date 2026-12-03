ASYMPTOTIC COMPLEXITY: GRAPH MINORS AND SCALAR ATTENTION LOSSES
Research prepared with AI assistance
2 December 2026

WHAT IS IN THIS ARCHIVE

papers/expander_gaussian_hardness.pdf and .tex
  Every Expander Is Hard for Exact Gaussian Normalization.
  Complete proof of a graph-minor transfer for smooth scalar computation,
  an Omega(N^(9/8)) exact lower bound on every bounded-degree expander,
  rectangular and direct-sum refinements, Gaussian likelihood and rooted-
  forest consequences, and a deterministic fixed-accuracy approximation.

papers/attention_loss_complexity.pdf and .tex
  One scalar attention loss retains the full rectangular matrix
  multiplication exponent. Complete proof of the sharp exponent curve
  psi(rho)=2 for 0<=rho<=1/2 and psi(rho)=1+rho+1/(4rho) for 1/2<=rho<=1,
  when the head dimension is n^rho and positive stochastic labels are
  supplied as inputs. Includes gradient/Hessian-vector and batching results.

verification/
  check_minor_jet.py             Exact symbolic graph-minor identity checks.
  minor_jet_results.json         Recorded successful run.
  check_logdet_approximation.py  Closed-walk trace and forest reference code.
  logdet_approximation_results.json  Recorded successful run.
  verify_attention.py            Exact scalar-loss derivative checks.
  attention_verification.json    Recorded successful run.

metadata/
  sources.json                  Pinned source paths, hashes, theorem inputs.
  contribution_and_scope.txt    Prior work and the exact novelty claim.
  independent_review.txt       Separate AI mathematical review and checks.
  verification_summary.json     Consolidated check outcomes.

build.sh                        Rebuild both papers with Tectonic or LaTeX.
run_checks.py                   Run all three verification scripts.
requirements.txt               Python dependencies for the reference checks.
SHA256SUMS.txt                  Integrity hashes for the delivered files.

MAIN RESULT IN PLAIN LANGUAGE

Take any bounded-degree expander topology on N vertices. Give each edge
its own independently variable weight c_e in (1,2), and form
Q(c)=I+eta L_G(c). Set eta=delta/(4 Delta), where Delta bounds the degree.
Then I <= Q(c) <= (1+delta) I, so the matrices can be arbitrarily close to
the identity. Under the catalogued matrix-multiplication border-rank input,
exactly evaluating even one Gaussian normalization/entropy scalar requires
Omega(N^(9/8)) bounded-arity C^3 scalar operations. Comparisons, arbitrary
real constants, and free affine operations do not remove the obstruction.

The new step is a transfer through graph minors. On a small open execution
region, the third differential has low rank if the program is small. Its
entries are rational functions, so the algebraic low-rank constraints
continue to graph-contraction limits even if the smooth program does not.
At such a limit, the differential becomes matrix multiplication. A published
clique-minor theorem for expanders supplies a product dimension of order
sqrt(N), and (sqrt(N))^(9/4)=N^(9/8).

For the attention result, differentiating the scalar loss once with respect
to variable labels, once with respect to queries, and once with respect to
keys directly exposes the rectangular multiplication tensor. The upper
bound forms the score matrix and then spends O(n^2) further operations.

ASSUMPTIONS AND SCOPE

The ProveIt source snapshot is:
  e02689573120d7813977bf5340083e43ad3a3af8

As requested, the catalog's claimed results are assumed correct. In
particular the papers use the finite matrix-multiplication border-rank
lower bound m^(9/4), and the attention/rectangular refinements also use
the claimed exact rectangular exponent and asymptotic sum formula.
The source proofs are not independently verified here.

The general graph-minor transfer and scalar-loss derivative reduction are
proved independently of those recent inputs. The input determines their
numerical exponents. The expander application also uses the published
Krivelevich--Nenadov clique-minor theorem. Its exact hypotheses are stated
in the paper, and they give sqrt(N) without a logarithmic loss.

These are exact real scalar-operation lower bounds. They are not lower
bounds for arbitrary Boolean/bit algorithms or fixed-accuracy approximation.
The expander theorem is not a matching upper-and-lower exponent theorem for
arbitrary expander graphs. The attention upper exponent is nonuniform
circuit existence; no uniform implementation of the imported fast matrix
multiplication backend is supplied. Its labels are variable positive
stochastic arrays, not fixed one-hot targets.

The attention theorem is compared explicitly with prior exact Transformer
lower bounds. Neither paper asserts globally certified historical priority.
There is no Lean/Rocq kernel proof. Verification scripts check finite exact
identities and numerical error bounds, not the imported asymptotic theorem.

REPRODUCING THE DELIVERABLE

Python 3.10 or newer is recommended. Install the dependencies in
requirements.txt, then run:
  python3 run_checks.py

To rebuild PDFs, install Tectonic (tested here) or a working pdflatex/latexmk
installation, then run:
  bash build.sh

The scripts operate relative to their own locations, so the archive may be
unpacked anywhere. The source references are linked in the papers and
metadata; upstream manuscripts are not duplicated in this archive.
