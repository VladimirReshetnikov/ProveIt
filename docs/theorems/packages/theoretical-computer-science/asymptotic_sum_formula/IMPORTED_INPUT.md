# Imported input R

The paper assumes the following statement and does not prove it.

## As published

Repository: <https://github.com/openai/math>, commit `3344da59991ed94f9ba711217b29c1d760badfa6`
(24 November 2026).

Scope note `lean/docs/107.md`, "Exact square and rectangular matrix multiplication exponents over every field":

> Over every field F, the square matrix multiplication exponent is ω(F;1,1,1) = 9/4. The dual exponent, the
> supremum of t ∈ [0,1] with ω(F;1,1,t) = 2, is α(F) = 1/2. The model counts additions, subtractions, and
> multiplications in division-free programs and requires formal polynomial identities even over finite fields.
>
> Write the positive weights a, b, c in decreasing order as x ≥ y ≥ z > 0. Then
> ω(F;a,b,c) = x + y + [max(0, (x+y)z − xy)]² / (4xyz).

Comparator statement `lean/ComparatorChallenges/MatrixExponent.lean` (lines 121–131):

```lean
/-- The exact rectangular exponent with the nonnegative parts of the weights sorted
in descending order. On coordinate planes the correction term is zero. -/
theorem rectangular_exponent (F : Type*) [Field F] (a b c : ℝ) :
    formalOmega F a b c =
      let A := max a 0
      let B := max b 0
      let C := max c 0
      let x := max A (max B C)
      let z := min A (min B C)
      let y := A + B + C - x - z
      x + y + (max ((x + y) * z - x * y) 0) ^ 2 / (4 * x * y * z) := by
  sorry
```

Here `formalOmega F w12 w23 w31` is the infimum of the admissible exponents τ: for every ε > 0 there is C > 0
such that for every N ≥ 1 a division-free straight-line program of cost at most C·N^(τ+ε) (each addition,
subtraction and multiplication costs 1) computes, as formal polynomial identities, the product of a
⌈N^w31⌉ × ⌈N^w12⌉ matrix with a ⌈N^w12⌉ × ⌈N^w23⌉ matrix. The comparator file is a statement file; the
repository's proof development is linked from the scope note.

The same scope text is reproduced in the ProveIt web catalog:
`docs/theorems/web/openai/theoretical-computer-science/107-matrix-multiplication-with-exponent/lean.md` and
`docs/theorems/web/openai/theoretical-computer-science/379-euclidean-tensor-geometry-and-its/lean.md`.

## Form used in the paper (Theorem 3.2)

For every field F and all positive integers A, B, C,

    ln R~_F <A,B,C> = Omega(ln A, ln B, ln C),

where R~ is asymptotic tensor rank. Appendix A of the paper proves that the two forms are equivalent
(Proposition A.1): programs give rank decompositions (at most two rank-one terms per multiplication gate), and
a rank decomposition of a fixed power gives programs for all sizes by block recursion and zero padding.

## Related printed statements (manuscript 379.6, "The matrix multiplication exponent is nine fourths")

- Theorem `thm:square`: over every field F, ω_F = 9/4.
- Corollary `cor:tight`: the asymptotic rank of `<n,n,n>` over F equals n^(9/4).
- Corollary `cor:rectangular`: the asymptotic rank of `<a,b,c>` is at least max{ab, bc, ca, (abc)^(3/4)}.
- Corollary `cor:extremal-price`: there is a spectral point assigning `<a,b,c>` the value (abc)^(3/4) for all a, b, c.

Remark 5.4 of the paper lists the results that use only these printed statements.
