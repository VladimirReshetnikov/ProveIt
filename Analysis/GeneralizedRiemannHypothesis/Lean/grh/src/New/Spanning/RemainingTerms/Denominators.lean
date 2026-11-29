import New.Spanning.Unfolding.TermStructure

/-!
# Denominators: bases of `A⁺ / I_γ` and `γ A⁺ / I_γ`

Let `γ` be a rational point of the unitary group that has the cell rank `j`. Here `n = ϱ + 1` and
`N = S.N` is the prime of the data `S`. The basis vectors `e_1, …, e_{n-1}` span the isotropic
space `A`, the basis vector `z_N` has the product `-N` with itself, and `A⁺ = A + E z_N` is the
span of the frame `e_• = (e_1, …, e_{n-1}, z_N)`, which the code indexes from `0`. The rank of
`A / I_γ` is `min j (n - 1)`.

Notions from other files:
* `frameImage M` is the matrix whose columns are the frame `M e_•`, and `colSpan` is the span of the
  columns, so `A⁺ = colSpan (frameImage 1)`.
* `commonIsotropic γ` is the space `I_γ = A ∩ γ A`.
* `subframeIndices j` is the set of indices of the first `j` vectors of `e_•` and of `z_N`.
* `S.frameProducts γ` is the matrix of the hermitian products (Gram matrix `S.ratGram`) of `e_•`
  with `γ e_•`, and `δ_j` is its leading minor of order `j`.
* `S.HasCellRank j γ` says: for one `ζ` with `ζ ζ̄ = 1` and every index `l ≥ j`, the flags of `e_•`
  and `γ e_•` share a vector with leading coefficients `ζ` and `1` at `l`; `δ_j ≠ 0`; and `j = n`
  exactly when `𝗀 = S.termDisc γ = |δ_n|² - N² |δ_{n-1}|²` is nonzero.
-/

noncomputable section

open Matrix Fin Function
