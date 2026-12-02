THE EXACT COST OF PAULI OBSERVABLES
December 2, 2026 -- research report based on ProveIt

Start with paper.pdf. The complete proofs are in the paper; paper.tex is
the editable source. This package makes a new conditional deduction from
the exact rectangular matrix-multiplication theorem catalogued in ProveIt.
The requested source claims are accepted as premises.

MAIN RESULT

Input: a dense complex amplitude table X of size 2^n by 2^e, and a binary
basis for H <= F_2^(2n). Request ALL Pauli moments tr(P_v X X*) for v in H,
including the identity moment ||X||_F^2. There is no normalization promise.
Write dim H = 2r+s and rank of its commutation form = 2r. Put

  q = n+e,   L = n+e-r-s.

The optimal exact classical arithmetic exponent is

  E = 2r+s                    if L <= r/2;
  E = q + r^2/(4L)            if L > r/2.

For each epsilon > 0 there is a uniform deterministic algorithm using
O_epsilon(2^(E+epsilon*q)) operations. Every exact bounded-arity C^2
computation tree on any nonempty open amplitude domain needs c*2^E
operations. The central unconditional tensor identity is

  T_H = direct sum of 2^s copies of MM(2^r, 2^L, 2^r),

up to invertible linear input/output changes.

CONSEQUENCES

1. A pure vector with N=2^n amplitudes can require exponent 1 or 9/8 for
   N outputs, depending on the commutation structure of the requested
   family. The hard case is the full observable algebra on half the qubits.
2. The universal sharp exponent in input-plus-output size is 9/8.
3. For pure vectors, every family reaches the output-size exponent at
   M=N^(4/3) outputs. Exact finite spectral equality holds for every family
   of dimension h iff h >= ceil((4n-1)/3).
4. A random fixed-dimensional subspace is typically near the hardest one:
   P(radical dimension >= u) <= min(1,16*2^(-u(u-1)/2)). At least 2047/2048
   of all such subspaces have asymptotic rank within sqrt(2) of the maximum.
5. For a general observable algebra direct_sum_j (M_dj tensor I_mj), with
   K purification columns, the exact asymptotic tensor rank is

     max_{0 <= t <= 1} sum_j d_j^(1+t) (K*m_j)^(1-t^2).

   It equals input dimension D*K exactly iff the algebra is commutative,
   and lies between max(input,output) and max(input,output)^(9/8).
   An arbitrary dense change of basis may be expensive; this last result
   is a tensor-rank theorem unless adapted coordinates are supplied.

SCOPE

These are exact classical scalar-operation results for explicit dense
input arrays. They are not quantum query bounds, approximate numerical
bounds, stability claims, or Boolean bit-complexity bounds. Exponent one
allows transform factors and arbitrarily small power slack; it does not
mean a literal O(N) implementation. The normalizer is included deliberately:
normalized-only identity output would otherwise be constant. The upstream
fast multiplication theorem is a premise, not implemented or reverified
here. No complete Lean formalization or external peer review is claimed.

PROVENANCE AND NOVELTY

ProveIt snapshot:
  fd0f1f837d3f58095dd00516cfc3b77aeb063260

The full source paths and SHA-256 hashes are in provenance/sources.json.
The paper uses the web exact-rectangular-exponent scope and the research
package asymptotic_sum_formula. It distinguishes standard Clifford
synthesis, Gram reshaping and full-table Hadamard algorithms from the
new subgroup classification, matching lower bounds, phase diagram,
general-algebra formula, and typical-hardness result. A targeted source
and literature comparison found no matching combined theorem; worldwide
priority is not certified.

CONTENTS

  paper.tex, paper.pdf              complete manuscript and proofs
  code/verify.py                    exact Gaussian-integer reduction checks
  code/verify_distribution.py       independent exact subgroup count checks
  code/make_figure.py               static scientific figure generator
  figures/pure_state_frontier.*     PDF/PNG complexity frontier
  verification/checks.json          actual main-verifier output
  verification/distribution.json    actual independent verifier output
  verification/proof_audit.txt      review scope and resolved issues
  verification/build_review.json    compilation and layout checks
  provenance/sources.json           pinned inputs and primary literature
  Makefile, requirements.txt        rebuild instructions and plotting deps
  SHA256SUMS                        archive integrity manifest

REPRODUCTION

First verify the delivered files before regenerating outputs:

  sha256sum -c SHA256SUMS

Python 3.10 or later, standard library only, suffices for exact checks:

  python3 code/verify.py
  python3 code/verify_distribution.py > verification/distribution.json

The main checker enumerates all 2,897 subspaces of F_2^2, F_2^4, F_2^6.
The independent checker includes the zero-dimensional space, so its total
is 2,898. Both totals are correct. All matrix arithmetic in the main
checker uses pairs of arbitrary-precision integers; exponent arithmetic
uses exact fractions. The finite checks do not establish asymptotic
optimality; the paper supplies the proofs relative to the accepted input.

Compile with a standard pdfLaTeX installation:

  make pdf

Or use Tectonic (the engine used for this delivered PDF):

  make pdf-tectonic

The figure is already included. Optional regeneration requires NumPy and
Matplotlib as listed in requirements.txt:

  python3 code/make_figure.py

The reference multiplication backend is the ordinary dense algorithm.
Its measured runtime is not evidence for the imported fast exponent.
