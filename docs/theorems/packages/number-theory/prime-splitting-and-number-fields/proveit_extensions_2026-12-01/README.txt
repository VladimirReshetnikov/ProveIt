THREE EXTENSIONS OF THE PROVEIT THEOREM COLLECTION
Prepared December 1, 2026

START HERE
==========
overview.pdf gives a six-page account of the results, their significance,
the main proof ideas, and their dependencies. The three full papers contain
complete statements and proofs. All four documents have editable TeX sources.

PAPERS
======
papers/critical_collisions/paper.pdf (13 pages)
  The critical collision law for random arithmetic measures.
  A quantitative reflection envelope, a Brownian-maximum critical window,
  absence of an L2 density at equality, a uniform exponential law for the
  logarithm of density energy, and a prime-predecessor divisor application.

papers/rank_fluctuations/paper.pdf (11 pages)
  Elliptic rank fluctuations with two limiting laws and one moment sequence.
  A quantitative coupling for random multiquadratic subfield flags, a signed
  Markov law, and two arithmetic limiting laws with identical moments of
  every order but different supports and different atoms at zero.

papers/odd_trace_bounds/paper.pdf (10 pages)
  Removing the parity restriction in numerical-range trace formulas.
  The previously missing odd-order Hilbert-Schmidt trace estimate, with
  constant 4 independent of dimension and order; boundary measures and
  regularized Fredholm determinant estimates at every order.

Each paper directory contains paper.tex, its README, executable verification
code, recorded verification results, and a pinned source manifest. The two
probabilistic papers also contain vector PDF and PNG figures.

ACCEPTED INPUTS AND THE CLAIM OF EXTENSION
========================================
Repository: https://github.com/VladimirReshetnikov/ProveIt
Snapshot:   54e62a54e3b73b6327180eac349e94d11398c9e8

The relevant claimed repository theorems, including web-catalog inputs, are
accepted as correct as requested. The paper statements specify exactly which
inputs are used. SOURCE_MANIFEST.json collects their paths and identities.
Source texts remain in the original repository; this archive contains the
new work and pinned references to those texts.

The probability core has direct proofs using standard probability tools;
its divisor application uses the accepted prime-predecessor theorem. The
elliptic realization and BSD conclusions use the accepted rank-pattern
theorem; the new finite-field and probabilistic arguments are proved here.
The odd-order trace proof uses the accepted common positive representation
and open-chain bound, and retains the predecessor's sharper even constant.

The trace paper closes an explicit gap in its immediate predecessor. The
rank paper develops the asymptotics requested by the finite-census paper.
The collision paper treats the endpoint and varying-parameter regimes
beyond the predecessor's strict subcritical fluctuation theorem.

Classical Brownian, queueing, finite-field, and spectral-shift ingredients
are attributed. The stated extension claims are relative to the inspected
collection. Exhaustive historical priority, independent peer review, and
Lean formalization are not asserted.

REPRODUCING THE DOCUMENTS AND CHECKS
==================================
Requirements:
  * Python 3.10 or newer.
  * A complete ordinary TeX Live or MiKTeX installation with pdflatex.
    The packages named in the four .tex preambles must be installed.
  * For all numerical checks and figure regeneration: numpy, scipy,
    matplotlib, and sympy (see requirements.txt).

From this archive's top-level directory:

  python3 -m pip install -r requirements.txt
  python3 build.py --pdfs
  python3 build.py --checks
  python3 build.py --figures

Or rebuild everything, including all auxiliary checks:

  python3 build.py --all

With no flags, build.py rebuilds the four PDFs. Existing figures are bundled,
so rebuilding the documents alone does not require the Python dependencies.
The rank verification script itself uses only the Python standard library.
The critical-collision checking script also regenerates its figures; the
top-level runner avoids invoking it twice when --all is used.

All checks are finite exact algebra/enumeration or explicitly identified
simulation diagnostics. They support the written proofs and do not replace
the analytic, arithmetic, or asymptotic arguments. The simulation figures
concern environmental maxima, not a direct simulation of infinite density
energy. The proofs also received separate internal mathematical reviews.
See verification/review_summary.txt for the checked proof steps and scope.

The original deliverable file identities are listed in SHA256SUMS.txt.
Rebuilding a PDF may change its metadata and file hash. Regenerating plots
with different library versions may change their appearance slightly.

READING ORDER
=============
For the most direct resolution of a stated predecessor question, start with
the trace paper. For explicit and surprising arithmetic consequences, start
with the rank paper. For critical phenomena and quantitative limit theorems,
start with the collision paper. The papers are independent of one another.
