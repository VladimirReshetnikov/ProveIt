# Mathematical review record

The manuscript received two separate AI review passes against its final
mathematical statements. This is a record of scrutiny, not human peer review
or verification by a proof assistant. The argument in `paper.tex` is the
mathematical justification; the recorded computations test finite examples.

## Dependencies and checks

1. **Numerical-range premise.** All new deductions use only the scalar
   inequality `||g(T)|| <= C max_{W(T)} |g|` for finite matrices. The stipulated
   repository theorem supplies `C = 2`. The classical Crouzeix–Palencia theorem
   supplies `C = 1 + sqrt(2)` independently of that premise.
2. **Tensor formula.** The simplex has volume `1/k!`. Its monomial integrals
   reproduce every noncommutative resolvent-chain coefficient. Convexity
   places the numerical range of each amplified convex sum inside the desired
   hull. Polynomial approximation extends the identity to holomorphic inputs.
3. **Contraction.** Ordinary transposes, input vectors, and output linear
   functionals have the correct complex conjugations. Their norms are
   Hilbert–Schmidt norms, with no hidden dimension multiplier. Odd chains have
   two remaining output indices; even chains have one input and one output.
4. **Derivatives and Taylor coefficients.** Summing `k!` ordered chains
   cancels the simplex factor. Taylor integration then contributes exactly
   `1/k!` to the remainder estimate.
5. **Trace identity.** Cyclic differentiation turns an even derivative into
   an odd derivative of `f'` paired with one Hilbert–Schmidt direction. There
   is no additional factor of `k` or missing permutation count.
6. **Trace class.** The exact remainder is a contour integral of
   `R_B (E R_A)^k`. Two Hilbert–Schmidt factors suffice for trace class when
   `k >= 2`; no trace of an individual non-trace-class summand is taken.
7. **Infinite dimensions.** Scalar-complement finite compressions keep the
   numerical ranges in the original closed hull. Strong-adjoint resolvent
   convergence and convergence in the Hilbert–Schmidt ideal imply convergence
   of the remainders in trace norm. A separable reducing subspace handles an
   initially nonseparable Hilbert space.
8. **One boundary measure.** Holomorphic functions near a compact convex set
   have primitives on a smaller convex neighborhood. The trace functional is
   well-defined on boundary restrictions. Maximum modulus, complex
   Hahn–Banach, and Riesz representation produce one measure for all test
   functions, with the stated total variation. The mass follows from
   `f(z) = z^k/k!`.
9. **Determinants.** The measure's Cauchy integral first defines a
   single-valued holomorphic logarithm candidate. Its exponential agrees
   with the regularized determinant near infinity, then on the connected
   exterior by the identity theorem. The proof does not assume that the
   exterior is simply connected. Normalization at infinity gives uniqueness.
10. **Obstructions and geometry.** The two explicit counterexamples, their
    constants, and the ellipse in the figure were checked independently.
    The example compares one specified norm disk, without a claim about all
    translated disks.

## Scope retained in the final statements

- Trace estimates and measures are asserted for even orders only.
- The bounded-operator trace theorem assumes a Hilbert–Schmidt perturbation;
  it does not assert the analogous result for every Schatten `S_k` direction.
- The derivative and relative determinant theorems are stated for finite
  matrices. Infinite dimensions are proved for the trace-remainder theorem.
- Measures may be complex and nonunique. Positivity, absolute continuity,
  and canonical selection are not asserted.
- The factor `2` is not asserted to be optimal for the new inequalities.
- The novelty comparison concerns the inspected repository and cited primary
  literature. It does not certify worldwide priority.

Both reviews found the stated deductions justified under their declared
premises, with no outstanding substantive proof objection. The open questions
in the manuscript remain open within this work.
