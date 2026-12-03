# Proof and build audit

## Proof-critical points

1. In the general budget theorem, the LP is feasible and bounded, including zero scaling exponents. Its multiplicity-variable constraint in the dual forces the sum of multipliers to be at least one. The normalized Hölder step is therefore valid even for zero multipliers (omitted) and real nonnegative row exponents.
2. The dual is solved separately for each spectral parameter. No min-max exchange is asserted. The support function and direct-sum formula are explicitly accepted inputs.
3. Integer rounding preserves all budgets because every monomial is coordinatewise nondecreasing. Equal-shaped batches have asymptotic rank exactly multiplicity times the single shape by the imported sum formula. The constant-factor losses use the bound `sum c(a) <= 9/4`. Zero logarithmic dimensions cause no problem.
4. The degree-two consolidation step consumes at most the previous multiplicity budget by adding half the log multiplicity to all three log dimensions. The lower bound `sum c(a)>=2` on outer-boundary prices guarantees no objective loss. The higher-degree example shows this hypothesis is substantive.
5. The uniform arithmetic upper bound uses a fixed finite exponent grid with arbitrary slack, not a uniform endpoint claim. A dyadic shape argument controls total individual ranks by a polylogarithmic multiple of joint asymptotic rank. The lower bound bilinearizes a formal division-free circuit over any field without division by characteristic-dependent constants.
6. In a truncated quiver, a path of length a+b has a unique decomposition at position a, even with repeated vertices or edges. The middle-vertex batches are disjoint on every active leg. This is why the output budget is the actual output dimension, not the cardinality of a larger dense intermediate.
7. For symmetric budgets, monotonicity moves (x,z) to x+z=tau; convexity and symmetry select a segment endpoint. Convexity in y on each linear piece then selects the largest allowed y. Boundaries and zero index cases are explicitly included in the formula.
8. The extremizer quiver has two disjoint families of arrows and no additional paths of length two. Its degree-one product realizes the rectangular multiplication even when restricting both inputs to the radical; its semisimple dimension differs from the middle square by only two. At exponent zero the constant-factor convention is stated.
9. For full multiplication, each homogeneous product is a restriction, and their ordinary sum is the full tensor. Asymptotic rank subadditivity is proved via a binomial expansion rather than assumed to be additive. The cutoff factor is retained; a dimension-only statement for arbitrary large cutoff is not claimed.
10. Scalar reverse differentiation is valid formally over every field. Unitality implies dependence on all input coordinates, so output overhead is absorbed in the scalar-circuit lower bound.

## Execution and visual validation

`verify.py` passed 441 exact phase equalities, 95 exact consolidation checks, the higher-degree multiplicity example, and 1,413 homogeneous products in 50 quivers over three prime fields. It checked 88,629 output coordinates and 150 full product/associativity cases. `budget_solver.py` was run on the delivered example. The PDF was compiled twice with pdfLaTeX and all ten pages were rendered and reviewed in a montage. Compilation emitted no overfull/underfull box or reference warnings on the second pass.

## Boundaries

This is a written proof conditional on recent catalogued results. The finite checks do not validate the imported matrix exponent or the asymptotic rank formula, nor do they benchmark the complexity. There is no Lean/Rocq formalization and no independent referee review. The source comparison was selective; worldwide novelty is not certified. The already-known square-zero specialization is distinguished from the extension. No repo files were altered. The model is nonuniform formal scalar arithmetic in supplied coordinates, not bit time or numerical stability.
