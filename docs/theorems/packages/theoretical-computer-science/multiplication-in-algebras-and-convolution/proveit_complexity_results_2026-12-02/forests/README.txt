DEGREE-CONSTRAINED SPANNING FORESTS: RANK AND FEEDBACK EDGES
Research supplement, December 2, 2026

Main result
-----------
For A = S + U V^T with rank width r, let beta be the feedback edge
number of the simple undirected support of S, ignoring diagonal entries.
The exact sum over directed rooted spanning forests with arbitrary
rational local weights w_v(root status, indegree) has bit complexity

  poly(L) * 2^{O(beta / sqrt(log(2+beta)))} * binom(n+r,r)^{O(1)}

under the uniform clique-contraction premise accepted in the ProveIt
catalog. Without that premise the same proof gives beta in place of
beta / sqrt(log(2+beta)). There is no maximum-degree restriction.

For symmetric A this counts degree-constrained spanning trees by fixing
one root and translating undirected degree to indegree + 1 - rootbit.
Complete polynomially bounded local-statistic profiles and all individual
edge participation weights have the same asymptotic bound. Exact sampling
under arbitrary repeated edge conditioning is not claimed.

Files
-----
forest_degree_profiles.tex  Self-contained mathematical paper.
forest_degree_profiles.pdf  Compiled paper.
verify_forest.py            Standard-library exact reference verifier.
verification.json          Recorded exact verification results.
independent_audit.md       Separate adversarial proof review.
source_manifest.json       Pinned source paths and identifiers.

Reproduce
---------
python verify_forest.py
tectonic forest_degree_profiles.tex --keep-logs

A complete standard TeX distribution may instead use pdflatex twice.
No Python packages beyond the standard library are required.

Validation
----------
75 repeated-head factorial completion cases; 44 complete formula versus
direct forest enumeration cases, covering 7,421 colored configurations;
13 high-degree moment separation cases; and 7 truncation cases all pass.
These checks do not implement the imported fast clique solver. The
asymptotic running time follows from the proofs, not from timing the verifier.

Scope and provenance
--------------------
All source claims requested by the user are accepted as premises.
The exact clique-contraction interface is stated in the paper and in
the cited sparse-plus-low-rank Hamiltonian package. The proof adds
unrestricted red indegrees, repeated-head factorial completion,
capacity-conditioned monomer updates, and cardinality-weight separation.
It includes explicit common-denominator and truncation arguments.

This combined theorem was not found in the inspected catalog and targeted
primary-literature search. Worldwide priority is not certified.
In particular, prior polynomial-time decision on bounded clique-width
classes means that complement-of-forest existence is not claimed as new.
No new Lean or Rocq formal proof is supplied.
