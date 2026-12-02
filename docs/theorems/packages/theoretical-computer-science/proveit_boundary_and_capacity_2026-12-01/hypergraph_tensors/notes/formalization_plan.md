# Formalization plan

This is a plan, not a machine-checked Lean proof. The numerical checker is not
a substitute for formalization.

## Definitions

For a finite party type `V` and field `F`, model a tensor as a coefficient
function on the finite product of local basis types. Local restriction is the
usual product action of linear maps. Define global diagonal tensors, GHZ shares
on subsets, grouped tensor product, and the fully tagged direct sum.

Define subrank through existence of a restriction to a diagonal. Define
partition rank as an infimum over finite sums factoring across a nontrivial
bipartition. Establish functoriality, subadditivity, and its behavior under a
tensor product with a rank-one tensor.

## Modules

1. **Polynomial coefficient restrictions.** For fixed local polynomial maps,
   prove that the coefficient of their tensor product is a finite sum indexed
   by degree tuples. Realize the sum by an all-party direct-sum tag. Bound the
   number of tuples by the product of the first `k-1` degree bounds. This module
   should be purely algebraic and use no characteristic assumption.
2. **Hypergraph fibers.** Import or formalize the integer orthogonal
   representation theorem. Prove the fiber-size pigeonhole bound, assignment
   of quadratic cross terms to incident parties, and coordinate injectivity of
   a fiber at every party. Construct the formal monomial degeneration exactly.
3. **Asymptotic rate.** Establish supermultiplicativity of subrank, absorption
   of polynomial diagonal tags, the weighted minimum-cut theorem, the
   partition-rank type upper bound, and the fixed-rational-type lower bound.
4. **Finite convex duality.** Formalize the Gibbs variational identity and the
   first-order optimality proof on the cut polytope. This can be done separately
   from tensor definitions.
5. **Minimal spectral boundary.** Import precise Strassen subrank duality and
   spectrum compactness. Prove the active-inequality positive-normal lemma,
   strict-convex exposing sum with integer multiplicities, rational density,
   and laminar uncrossing.
6. **Algorithm.** Prove the log-sum-exp Hessian covariance bound and the
   conditional-gradient recurrence. Keep the real-arithmetic convergence proof
   separate from rational approximation and max-flow implementation.
7. **Activation and catalysis.** Formalize minimum connected spanning families,
   zero-one label-equality restrictions, the exponential-tilt identity, the
   elementary cut-difference bound, and the telescoping catalyst. The endpoint
   proof additionally imports a central limit theorem for finite-support
   variables; an elementary concentration-function proof could replace it.

## Source boundary

The heavy inputs are the integer orthogonal-representation theorem, diagonal
partition rank, and Strassen duality. The paper states them explicitly. A formal
development should not introduce the final assertions as axioms under theorem
names, and should clearly expose any remaining imported assumptions.
