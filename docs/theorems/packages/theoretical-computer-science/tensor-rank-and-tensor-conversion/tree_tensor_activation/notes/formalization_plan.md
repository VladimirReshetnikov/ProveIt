# Formalization plan and proof boundaries

This is a plan, not a completed Lean formalization. The package's proofs are ordinary mathematical proofs and its Python checks verify explicit finite witnesses.

## Core objects

1. A finite party type `V` with at least two elements.
2. A finite tree with edge type `E`, incidence maps, connectedness, and acyclicity.
3. A field `F`; all local spaces have finite explicitly indexed bases.
4. A tensor as a finitely supported coefficient function on the product of local basis types.
5. Restriction by one linear map at each party, direct sum at every party, and grouped tensor product.
6. The diagonal tensor `Delta V h`, subrank, ordinary matrix flattening rank, tensor rank, and partition rank.

## Imported theorem

Naslund's diagonal lemma: the partition rank of `Delta V h` is `h`, over every field. This theorem and restriction monotonicity imply that subrank is bounded by partition rank. It must be a proved dependency, not an axiom silently hidden in a formalized main theorem.

## Exact tree block

Given positive edge dimensions `b[e]`, encode every incident label at a vertex. Define a local basis map that sends a tuple to output label `i` exactly when all incident labels equal `i < min_e b[e]`, and otherwise to zero. Connectedness proves that a surviving labeling has one common value. It has coefficient one. An edge with minimum dimension separates the tree into two components and supplies a partition-rank decomposition with precisely that many terms.

## Mode expansion

Prove the local distributivity isomorphism expanding the `n`th tensor power of a full direct sum into blocks indexed by mode words. Each party must retain the entire word; omitting these tags changes the tensor. Mixed-radix reindexing identifies each block's edge dimension with the product of the corresponding mode dimensions. Combine the block diagonal restrictions and partition-rank decompositions. Finally count words of each multiplicity vector by the multinomial coefficient.

## Asymptotic layer

- Finite-type upper and lower multinomial estimates imply the entropy rate.
- The convex dual can be proved directly from the Gibbs identity and the first-order directional derivative conditions on a simplex.
- The uniform prefactor uses Stirling's formula for fixed offsets, a uniform central-multinomial maximum bound, and dominated convergence over an explicitly summable series.
- The Euclidean placement corollary requires the accepted external price theorem. Keep it as a named imported dependency.
- The arbitrary-tree edge-simplex result uses classical Strassen subrank duality and compactness, separately from the finite theorem.

## Catalysis layer

Define an exact catalytic restriction by the existence of a nonzero finite tensor returned as an identical tensor factor. Prove composition with repeated reuse. Prove `PR(A tensor K) <= PR(A) * R(K)` by expanding `K` into ordinary simple tensors; partition rank alone is not assumed multiplicative. A nonzero coefficient supplies `K >= 1`. These facts exclude the capacity endpoint when `PR(X^n)/C^n` tends to zero. The telescoping direct-sum catalyst proves every integer strictly below the capacity is attainable.

## Required distinctions

- Exact restriction is different from degeneration, numerical approximation, and approximate return of a catalyst.
- The finite theorem does not require a topology on the field.
- All copies of each original party are grouped; no assertion concerns arbitrary cuts of ungrouped copy legs.
- Numerical verification of examples does not replace the partition-rank upper-bound theorem.
