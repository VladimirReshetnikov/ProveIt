TENSOR GEOMETRY: COARSENING HIERARCHIES AND CYCLIC CONVERSION
Prepared in response to the research request — December 1, 2026

START HERE

Read paper/coarsening_hierarchy.pdf for the growing-superparty hierarchy.
Read paper/cyclic_conversion.pdf for the weighted-cycle optimization theorem,
explicit capacities, and the binary-target separation from every bipartite
grouping. Each PDF has its complete editable LaTeX source beside it.

This archive contains two mathematical research notes, reproducible finite
checks, an exact certificate checker, a figure, and pinned source references.
The requested source theorems are assumed correct, as instructed by the user.
The new arguments and their hypotheses are stated in the manuscripts.

RESULT A: AN OBSTRUCTION INVISIBLE TO GROWING-PARTY COARSENINGS

A coarsening groups any partition of the original tensor parties into
superparties; each superparty may apply an arbitrary linear map.

For integers r >= 2 and d >= max(2, ln(r+1)), put
  k = 2 ceil((1/2) sqrt(d/ln(r+1))),  N = k^d,  q = (r+1)^d.

The construction gives explicit N-party tensors S,T over every field such
that S converts to T exactly in one copy after EVERY coarsening into at most
r superparties, while their global amortized exact copy cost satisfies
  (1/20) sqrt(d/ln(r+1)) <= c(S,T) <= 2k <= 6 sqrt(d/ln(r+1)).

Here c(S,T) = inf{m/n : S^(tensor m) restricts exactly to T^(tensor n)}.
The lower bound persists under arbitrary exactly returned nonzero catalysts
and subexponential common-diagonal assistance. The matching-order upper
bound is an explicit routing construction.

Consequences include an unbounded cost hidden from every grouping into
(log N)^A superparties, for each fixed A > 0, and examples hidden from a
positive power of N superparties while forcing any prescribed constant cost.
The manuscript answers question (iv) in the previously collected
tensor_spectrum_conversion_gap packet and quantifies growing r.

The source enumerates up to r^N + 2 matching branches. It is explicit but
does not have a claimed polynomial-size description. Source local dimension
is Lq, where L is the number of matching branches; target local dimension is q.

RESULT B: A PLANAR SDP FOR ARBITRARY WEIGHTED CYCLE DEMANDS

Let E_ij(s) be a dimension-s wire between parties i,j, with trivial factors
elsewhere. A direct sum uses separate blocks at EVERY party and therefore
includes a common branch label.

For n >= 3, positive integer source exponents b_i, nonnegative integer
demands a_ij not all zero, and integer q >= 2, set
  U_q = direct sum over cycle edges i of E_i,i+1(q^b_i),
  T_q = tensor product over i<j of E_ij(q^a_ij).

Let R(U->T) be the supremum of output copies per input copy achievable by
exact local restrictions on all sufficiently large powers. Define
  C(b,a) = max sum_{i<j} a_ij ||x_i-x_j||
subject to ||x_i-x_i+1|| <= 1/b_i and x_0 = 0.

The constant C is the value of the manuscript's finite semidefinite program.
There is always an optimal convex planar polygon, so an optimal Gram matrix
has rank at most two. Over every field,
  1/C <= R(U_q->T_q)
      <= [1 + (1/2)(sum_i 1/b_i) log_q(n)]/C.

Thus the exact limiting rate as q tends to infinity, with n,b,a fixed, is 1/C.
The finite-q bounds are not asserted to coincide. The optimal-rate existence
argument uses spectral comparison; an efficient construction of its local
maps is not supplied.

For unit source exponents and all-pairs unit demands,
  C_n = n/[4 sin^2(pi/(2n))],
  lim_{q->infinity} R = 4 sin^2(pi/(2n))/n ~ pi^2/n^3.

Every bipartite flattening together gives only a rate bound tending to
1/floor(n^2/4). Its ratio to the actual limiting rate is asymptotic to
4n/pi^2. The manuscript also gives every nonnegative circulant demand in
closed form, weighted by the regular polygon's chord lengths.

FIXED BINARY TARGET WIRES

Set b = floor(n^2/4), use source branches E_i,i+1(q^b), and keep the all-pairs
target wires E_ij(q). Every bipartite grouping admits exact ONE-COPY
conversion. Nevertheless, for each fixed q >= 2, the global exact copy cost
is asymptotic to 4n/pi^2 as n tends to infinity.

At q = 2 every demanded wire is binary; each source branch is a bundle of
b binary wires and therefore has dimension 2^b. The result does not assert
bounded source-wire dimension. The switch has exactly n branches.

AN ELEMENTARY SHARP BENCHMARK

For a connected switched-edge source on n parties, let beta be the minimum,
over cuts with positive demand, of maximum crossing source exponent divided
by total crossing target demand. Maximum-weight spanning-tree routing gives
R >= beta/(n-1), and the leading-alphabet ratio between the best flattening
bound and the true rate is at most n-1.

This universal factor is sharp. For a unit-budget path source with n-1
branches and a single endpoint target wire, the exact rate is
  R = 1/(n-1) + log_q(n-1),
while the best flattening bound is log_q(q+n-2). Their ratio tends to n-1
as q tends to infinity. This is an elementary benchmark; it is not presented
as the principal new result. The weighted-cycle theorem and hierarchy
theorem address stronger structural questions.

CONTENTS

  paper/          Two full manuscripts, each as .tex and compiled .pdf.
  code/           Reproduction scripts; see code/README.txt.
  verification/   Saved JSON check reports and a rational SDP certificate.
  figures/        Exportable PDF and PNG illustration for the cycle paper.
  sources/        source_manifest.json with pinned repository commits,
                  file identities, primary references, and their roles.
  requirements.txt
                  Python package versions used for the numerical checks.

REPRODUCE THE CHECKS

Use Python 3.11 or later. From the archive root, install the optional
numerical packages and run:

  python3 -m pip install -r requirements.txt
  python3 code/verify_hierarchy.py
  python3 code/verify_cycles.py
  python3 code/verify_binary_target_gap.py
  python3 code/check_cycle_certificate.py verification/square_certificate.json --output verification/square_certificate_checked.json

The hierarchy and binary-target scripts use only Python's standard library.
The cycle checks need NumPy, SymPy, and Matplotlib. The exact certificate
checker needs SymPy. SciPy and an SDP solver are not required.

Successful runs print PASS or certificate_valid: true and regenerate the
corresponding verification reports. The cycle script also regenerates the
figure. See code/README.txt for per-script scope and certificate fields.

BUILD THE PDFS

The PDFs are included. To rebuild them, use a standard LaTeX installation
with the packages named in the source preambles. Run from the paper folder:

  pdflatex -interaction=nonstopmode -halt-on-error coarsening_hierarchy.tex
  pdflatex -interaction=nonstopmode -halt-on-error coarsening_hierarchy.tex
  pdflatex -interaction=nonstopmode -halt-on-error cyclic_conversion.tex
  pdflatex -interaction=nonstopmode -halt-on-error cyclic_conversion.tex

The cycle manuscript includes ../figures/cycle_geometry.pdf. Regenerate that
figure first only if it has been removed or the plotting script is modified.

PROOF AND VERIFICATION SCOPE

The source Euclidean-price, spectral-curvature, and comparison theorems are
accepted inputs. Classical transport, convexity, polygon-majorization, and
Fourier tools are distinguished from the contributed conclusions.

The manuscripts concern exact algebraic local restriction over every field.
They do not establish deterministic physical LOCC conversion or a lower
bound on a stochastic protocol's success probability.

The finite checks validate constructions, explicit formulas, and certificates.
They do not prove the imported results or replace the analytic arguments.
No new Lean or Rocq kernel verification is claimed.

Novelty is assessed against the inspected ProveIt collection, including its
web subdirectory, the supplied preprint, and relevant primary literature.
The pinned source manifest makes that comparison reviewable; it is not an
exhaustive certification of worldwide priority.

