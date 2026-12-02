# Formalization roadmap

This is an implementation plan for a future proof-assistant development. No Lean theorem or source assumption has been kernel-checked as part of this package.

## Target statement

For an explicit rational matrix decomposition `A = S + U * V.transpose`, define the undirected simple support of `S` by the disjunction of the two off-diagonal entry-nonzero predicates. Its feedback edge number is `edgeCount - vertexCount + componentCount` as a nonnegative integer.

The mathematical target is the existence of one deterministic bit machine computing the one-cycle permutation polynomial with time bounded by an absolute polynomial in the explicit input length, times `2^(C f beta)`, times `choose (n+r) r ^ c`, conditional only on the specified uniform clique-contraction machine interface. A separate unconditional theorem replaces `f beta` by `beta`.

## Suggested module order

1. **Finite permutation algebra.** Define the one-cycle sum, principal-submatrix permanent, cycle count, and permutation sign. Prove `(-1)^card * sign = (-1)^cycleCount` and the root-based determinant/permanent filter.
2. **Rank expansion.** Prove the sparse/dense determinant expansion with the ordered artificial bijection. Discharge vanishing minors from the rank bound.
3. **Factorial functional.** Define the two-block multivariate polynomial and its coefficient-pairing functional. Prove exact low-rank permanent completion.
4. **Local colored configurations.** Specify sparse arc IDs, artificial arc IDs, per-vertex colors, capacities, monomer weights, and the blue-cycle sign. Prove equivalence with `Q_IJ`.
5. **Boundary routes.** Define a partial injective directed graph with input and output boundary ports. Prove unique decomposition into cycles and boundary paths. Define the finite routing table and its associative gluing operation, including return routes and newly closed circuits.
6. **Tree dynamic program.** Formalize constant capacity states, the bounded external interface, and processing children sequentially. Prove the explicit division-free pendant formula and the polynomial bound on table generation.
7. **Structural graph reduction.** Formalize protected-leaf pruning, branch vertices, cycle anchors, and corridor suppression. Prove every eliminated interior is a tree with at most two boundary bonds and prove the linear bound in `beta + |T|`. Absorb all one-boundary pieces before counting kernel edges.
8. **Dart sign.** Define the permutation on selected directed boundary darts. Prove preservation of cycle count, the block-transpose factorization, and local computability of the incoming sign from target dart IDs and their tail groups.
9. **Kernel algorithms.** First certify exhaustive constant-alphabet evaluation for the unconditional baseline. Then connect the high-degree branching, cluster grouping, and parity enumeration to the accepted clique interface. Keep that interface as an explicit theorem dependency, not a new unexplained axiom hidden in a definition.
10. **Exact bit accounting.** Formalize explicit encoding with `L >= n`; coefficient bounds; small-prime generation; CRT recovery; Newton-simplex interpolation; denominator scaling; and rank compression.
11. **Corollaries.** Prove the rank-one perturbation and dummy-vertex identities, then the polynomial ratios of binomial interpolation dimensions.

## Critical proof obligations

- Opposite directed entries must share one structural support edge, while remaining distinct arc IDs.
- A piece's blue path can return through the same boundary edge; both ends can have returns simultaneously.
- Each blue cycle receives a sign at exactly one stage.
- A compressed loop or two-cycle may represent a long original cycle.
- Unbounded-degree pendant trees require a capped-capacity merge, not enumeration of all edge labels.
- Fixed artificial arcs must remain distinct from sparse arcs with the same endpoints.
- Grouping balances original kernel degree, including fixed incidences.
- The target block sign must not require a remote predecessor unavailable to its evaluator.
- Finite tests establish examples, not a complexity bound or a universal identity.

## Current evidence

The paper gives a mathematical proof of all new steps. The reference verifier checks 286 exact finite cases. `PROOF_REVIEW.md` documents two parallel mathematical review passes and the edge cases they identified. None of these is described as a proof-assistant verification.
