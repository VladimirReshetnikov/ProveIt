NEW ASYMPTOTIC COMPLEXITY RESULTS FROM THE PROVEIT CATALOGUE
Prepared for Vladimir Reshetnikov, 2 December 2026

This archive contains two complete research papers (26 pages total),
their LaTeX sources, proof-review records, reproducible verification
programs, figures, and pinned source provenance.

START HERE
----------
algebra/paper.pdf
  Multiplication and inversion beyond the semisimple quotient.
  Thirteen pages. The main sharp classification and 49/45 theorem.

forests/forest_degree_profiles.pdf
  Degree-constrained spanning forests below the exponential scale.
  Thirteen pages. An independent exact counting algorithm.

Each subdirectory has its own README with reproduction instructions.

RESULT A: THE SHARP 49/45 LAW AND COMPLETE PROFILES
------------------------------------------------
Accept the catalogue's exact rectangular matrix-multiplication law
and exact asymptotic sum formula. For every split square-zero algebra

  A = S semidirect J,  J^2 = 0,
  S = product_i M_(d_i)(F),

supplied in its natural matrix-block and bimodule coordinates, define
D = dim A and Q = sum_i d_i^(9/4). The number of simple blocks and
all radical multiplicities may grow.

A one-variable spectral profile B(A) determines asymptotic rank within
a factor of three and both multiplication and inversion complexity up
to D^{o(1)}. If q = log_D Q, the sharp worst-case exponent is

  Psi(q) = 1 + 4q^2 / (9(9-4q)),       0 <= q <= 9/8.

Every point is attained by an explicit algebra family. In particular,
Q <= D has optimal exponent 49/45 for multiplication and inversion.
The witness has dimensions p=n^4, r=n^5 and consists of block matrices
[[a,X],[0,c I_r]], storing a, X and c explicitly.

The same paper proves an exact one-dimensional formula for batches
of repeated-dimension rectangular products, sharp sqrt(log N)
amortization, and optimal universal spectral grids.

The model is formal scalar arithmetic over each fixed field, including
characteristic two. The decomposition and coordinates are supplied.
Inversion is a rational map on a dense regular domain of the unit set.

RESULT B: EXACT COUNTING WITH JOINT RANK AND FEEDBACK-EDGE STRUCTURE
------------------------------------------------------------------------
Let A = S + U V^T, with rational entries and rank width r. Let beta
be the feedback-edge number of the undirected off-diagonal support
of S, and let L be explicit binary input length.

For arbitrary vertex-specific rational weights depending jointly on
root status and indegree, exact directed rooted-forest counting takes

  poly(L) * 2^{O(beta / sqrt(log(2+beta)))} * binom(n+r,r)^{O(1)}

under the accepted uniform clique-contraction input. Without that
input, an unconditional algorithm replaces the middle factor by
2^{O(beta)}.

Consequences include subexponential counting for beta=O(n), r=o(n),
and polynomial input length; arbitrary allowed degree lists on
symmetric instances; complete leaf/root histograms; and individual
edge participation weights. An unconditional special case counts
degree-constrained spanning trees in the complement of any forest
in polynomial time.

The proof adds repeated-head factorial completion, cardinality-weight
separation, capacity-conditioned routing updates, and exact truncation
with common-denominator bit bounds.

EVIDENCE AND SCOPE
------------------
The repository was examined at commit
  e5cf580f3f474a983f3c1122c8a5af9cac276b42
including both docs/theorems/packages and docs/theorems/web.

The requested source claims are accepted as premises. The new
implications are proved in the papers. Source identities and relevant
historical literature are recorded separately in each paper and its
provenance manifest.

Verification includes 13 symbolic identities, 150 randomized spectral
checks, 80 finite-algebra cases, 75 repeated-head completion cases,
44 full forest-formula cases covering 7,421 colored configurations,
13 high-degree separation cases, and 7 truncation cases. All pass.

These checks verify finite identities and reductions. They do not
implement the imported fast algorithms or constitute a formal proof
of their asymptotic complexity. The accompanying formalization plan
is explicitly a plan, not compiled Lean code.

Independent agent proof reviews found no unresolved mathematical
blocker after the recorded revisions. This is not journal peer review.
The deductions were not found in the inspected catalogue and targeted
primary literature; worldwide priority is not certified.

ARCHIVE INTEGRITY
-----------------
SHA256SUMS.txt hashes every other archive file. BUILD_AND_VERIFICATION.json
records PDF page counts, compiler/runtime versions, and review scope.
The archive contains deliverables only; temporary build files are omitted.
