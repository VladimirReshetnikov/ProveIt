TWO RESEARCH EXTENSIONS: RENEWAL FLUCTUATIONS AND SHARP CONVEXITY STABILITY
Prepared for Vladimir Reshetnikov | December 1, 2026

START HERE
==========

This archive contains two complete research manuscripts, their LaTeX sources,
figures, reproducible diagnostic programs, and source/proof-review records.
The source claims in the four repositories named in the request are accepted
as correct. All new mathematical deductions are proved in the manuscripts.

The results are candidate new extensions relative to the sources and primary
literature inspected. Worldwide priority and the field-wide description
"breakthrough" are not certified. Neither manuscript resolves an additional
named longstanding conjecture. No new Lean verification is claimed.

PAPER 1: A COMMON RENEWAL CLOCK FOR OVERLAPPING RANDOM SERIES
==========================================================

Read probability/renewal_small_balls.pdf.
Source: probability/renewal_small_balls.tex.

Let U_j be iid contractions in (0,1), Y_j=-log U_j, S_n=sum_{j<=n}Y_j,
and N(t)=max{n:S_n<=t}. Set B_j=(1-U_j)prod_{i<j}U_i. Independently mark
the fragments with iid finite-valued vectors A_j, with P(A_j=0)=a in (0,1).
Write h=-log a and M=max ||A_j||_infinity. The conditional small-ball mass is

  F_U(t)=P_A(||sum_j B_j A_j||_infinity < M exp(-t) | U).

Assume sup_x P(U in [x,x+r]) <= C r^beta for 0<r<=1, and
h < beta E[-log U]. With mu=E Y and sigma^2=Var Y, the main theorem is

  -h <= log F_U(t) + h N(t) <= C_U + C log(2+t), for every real t>=0,

almost surely. This quantitative comparison holds with arbitrary overlaps
between digit images. It gives a common Brownian fluctuation process for any
fixed finite family of admissible digit laws on the same environment:

  (log F_i(Tu) + h_i Tu/mu)/sqrt(T)
       => -(h_i sigma/mu^(3/2)) W(u).

The limiting Gaussian vector has rank-one covariance. There are also explicit
laws of the iterated logarithm and an exact threshold, including divergence at
the endpoint, for negative moments under the limiting conditional digit law.

When U is uniform, the admissible range is a>exp(-1), and N is Poisson of rate
one. For EVERY real q>0,

  lim_{t->infinity} log E[F_U(t)^q]/t = a^q - 1.

The proof supplies two-sided bounds with at most a polynomial factor. For
finitely many laws on one environment and all p_i>0, it also gives

  lim log E[prod_i F_i(t)^p_i]/t = prod_i a_i^p_i - 1.

For Z_t=-log F_U(t)/t and I(r)=r log r-r+1, the exact deviation laws are

  lim log P(Z_t<=x)/t = -I(x/h),   0<x<h;
  lim log P(Z_t>=x)/t = -I(x/h),   h<x<1.

No full large-deviation principle outside the stated range is asserted.

Arithmetic application
----------------------
The accepted OpenAI family 011 theorem supplies the Poisson--Dirichlet limit
of the normalized prime factors of p-1. This transfers the results to the
fractions of divisor tuples satisfying approximate logarithmic relations.
Two examples are closeness of d1/d2 to 1 on the normalized logarithmic scale
and closeness of d1*d2/(d3*d4) to 1 on that scale. Their zero-digit masses are
1/2 and 3/8. Their standardized logarithms converge jointly to (Z,Z), with
Z standard normal, and their moment exponents are 2^(-q)-1 and (3/8)^q-1.

All prime statements take the prime cutoff X to infinity FIRST, followed by
the small-ball parameter t to infinity. No rate or explicit simultaneous
schedule t=t(X) is supplied. Limiting-environment pathwise statements are not
almost-sure statements along the ordered primes. Finite-prime distributions
have exact zero atoms, so their raw inverse moments are not finite; the
negative-moment threshold concerns the infinite limiting random law only.

Relation to earlier work
------------------------
The ProveIt divisor_relation_laws packet supplies the prior first-order law,
the motivating representation, and useful proof ideas. This paper proves the
stronger logarithmic-error comparison, fluctuations, full positive-moment
spectrum, and specified deviation rates. Random systems with overlaps,
transversality, Poisson--Dirichlet representations, and renewal limit theorems
are established topics; no novelty is claimed for those ingredients.

PAPER 2: SHARP INFORMATION STABILITY FOR THE EVEN L_p MINKOWSKI PROBLEM
====================================================================

Read convexity/convex_inverse_stability.pdf.
Source: convexity/convex_inverse_stability.tex.

For origin-symmetric convex bodies K,L in R^n, n>=2, let

  dS_p K = h_K^(1-p) dS_K,
  dnu_K = h_K dS_K/(n Vol(K)).

Suppose p>=0 and S_p L=f S_p K, with f bounded above and away from zero.
Write delta=essential oscillation of log f, P=nu_K, Q=nu_L, and
dP_f=f dP/E_P f. From the accepted even logarithmic Brunn--Minkowski theorem
(OpenAI family 091), the paper proves the entropy inequality

  KL(P||Q) + KL(Q||P_f) <= KL(P||P_f),

and the sharp universal bounds

  TV(P,Q) <= tanh(delta/4),
  KL(P||Q)+KL(Q||P) <= delta tanh(delta/4),
  KL(P||Q), KL(Q||P) <= H(delta),

  H(delta)=log((exp(delta)-1)/delta)-1+delta/(exp(delta)-1), H(0)=0.

TV is one half the L1 distance; all logarithms are natural. Every displayed
bound is an exact supremum for each fixed p>=0. Sharpness already holds for
smooth centrally symmetric planar bodies arbitrarily close to the disk in
Hausdorff distance, with K equal to the disk. A high-frequency support-function
construction realizes extremal probability likelihoods geometrically.

The paper also proves averaged support-function stability up to dilation,
shows why its 1/p dependence cannot be removed, brackets the volume scale,
and proves an infinitesimal Fisher-type contraction inequality.

The measured input is L_p surface-area data; the main controlled output is
the normalized cone-volume probability, not unrestricted Hausdorff distance
between bodies. Common measure support and bounded likelihood ratio are
essential hypotheses here. The sharpness bodies are close in support C1
and Hausdorff distance, but their curvature oscillations persist, so they
are not a sequence converging in C2.

REPRODUCING THE ARTIFACTS
========================

From the extracted archive directory:

  python3 verify.py
  python3 build.py

verify.py runs the exact finite-prefix renewal diagnostics and the numerical
convex sharpness checks. The first uses Python's standard library; the second
requires NumPy. Existing JSON and CSV outputs are included. These diagnostics
check identities, constants, and examples; they do not replace the analytic
proofs of the asymptotic theorems.

build.py compiles each manuscript three times with pdflatex. A normal LaTeX
installation with AMS packages, Latin Modern, microtype, geometry, graphicx,
hyperref, enumitem, and booktabs suffices. For an incomplete Debian-style TeX
Live installation, the script can bootstrap a local format and font map in
_build without modifying system files. No network access is required.

The pre-rendered PDF figures are included, so plotting is not needed to build.
To regenerate the figures, install requirements.txt and run:

  python3 probability/plot_renewal.py
  python3 convexity/plot_convex_stability.py

The scripts accept optional output paths; see --help. The supplied numerical
values are reproducible up to ordinary floating-point rounding. PDF byte hashes
can differ after recompilation because PDF metadata may include build times.

CONTENTS
========

  probability/       Probability/arithmetic paper, source, plots, and checks.
  convexity/         Convexity paper, source, plots, and checks.
  provenance/        Pinned source revisions, literature and proof-review notes,
                     build receipt, and final delivery checks.
  build.py           Offline LaTeX build driver.
  verify.py          Diagnostic verification driver.
  requirements.txt   Python dependencies for diagnostics and plotting.
  SHA256SUMS         Checksums of the delivered files, excluding this file itself.

SOURCE AND VERIFICATION STATUS
==============================

All four requested repositories were examined. The selected results logically
use OpenAI families 011 and 091 and the earlier ProveIt divisor-relations
packet. Anthropic and Axiom sources are recorded as explored candidates, not
misrepresented as inputs to the final theorems. Source revisions and precise
paths are in provenance/sources.json and the manuscript bibliographies.

Separate AI mathematical review passes checked the proofs. This is not external
peer review. The archive contains complete human-readable proofs, not a proof
assistant certificate. A targeted search of primary literature informs the
novelty discussion; it cannot establish exhaustive historical priority.
