import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Geometry.TerminalSourceBorel
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.Data.Finsupp.Interval
import Mathlib.Tactic.Ring

/-!
# Highest coefficients of source Borel semi-invariants

This ports the source degree bound and leading-coefficient reduction in
`Lib.GLn.SchurModule.MinorBasis` to the Lean version used by the object
development. The order and row expansion are those of the coded border
identity.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceBorelDegree

open MvPolynomial Finset Finsupp Algebra MonomialOrder
open TerminalBorderingLeadingTerm (HasLeadingTerm columnOrder rowExpansion)
open TerminalSourceBorel (borelMul nabla mem_nabla)
open scoped BigOperators

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 256

private abbrev MatrixPoly (m R : Type) [CommRing R] := MvPolynomial (m × ℕ) R

private abbrev CoefficientPolynomials (Row R : Type) [CommRing R] (x : Row) :=
  Polynomial (Polynomial (MatrixPoly {a : Row // a ≠ x} R))

private lemma columnOrder_lt_of_eq_above {γ : ℕ →₀ ℕ} (i : ℕ) (δ : ℕ →₀ ℕ)
    (h_eq : ∀ j > i, γ j = δ j) (h_lt : γ i < δ i) : γ ≺[columnOrder] δ :=
  ⟨OrderDual.toDual i, h_eq, h_lt⟩

/-- The map `aevalTower g y` is `eval₂` with the coefficient map `g`. -/
private lemma local_aevalTower_apply {S R A σ : Type*} [CommSemiring S] [CommSemiring R]
    [CommSemiring A] [Algebra S R] [Algebra S A] (g : R →ₐ[S] A) (y : σ → A)
    (p : MvPolynomial σ R) : aevalTower g y p = eval₂ (g : R →+* A) y p :=
  rfl

/-- Let the exponents `n` and `γ` agree outside the columns `i` and `i + 1` and have the same sum
`n i + n (i + 1) = γ i + γ (i + 1)`, in the pointwise form that a comparison of coefficients
gives. If `n i ≤ γ i` and `n ≠ γ`, then `γ` is below `n` for `columnOrder`. -/
private lemma columnOrder_lt_of_forall_add_ite_eq {γ n : ℕ →₀ ℕ} {i : ℕ}
    (h_eq : ∀ a : ℕ, (if i + 1 = a then n i else 0) + ((if i = a then n (i + 1) else 0) + n a) =
      (if i + 1 = a then γ i else 0) + ((if i = a then γ (i + 1) else 0) + γ a))
    (h_le : n i ≤ γ i) (h_ne : n ≠ γ) : γ ≺[columnOrder] n := by
  have h_sum : n (i + 1) + n i = γ (i + 1) + γ i := by simpa using h_eq i
  have h_off (a : ℕ) (ha : a ≠ i) (ha' : a ≠ i + 1) : n a = γ a := by
    simpa [Ne.symm ha, Ne.symm ha'] using h_eq a
  -- `n i = γ i` would force `n = γ`, so `n i < γ i` and hence `γ (i + 1) < n (i + 1)`.
  have h_lt_i : n i < γ i := by
    refine h_le.lt_of_ne fun h_eq_i ↦ h_ne (Finsupp.ext fun a ↦ ?_)
    rcases eq_or_ne a i with rfl | ha
    · exact h_eq_i
    rcases eq_or_ne a (i + 1) with rfl | ha'
    · omega
    exact h_off a ha ha'
  have h_lt_succ : γ (i + 1) < n (i + 1) := by omega
  exact columnOrder_lt_of_eq_above (i + 1) n (fun a ha ↦ (h_off a (by omega) (by omega)).symm) h_lt_succ

variable {Φ m : Type} [DecidableEq m] {R : Type} [CommRing R]
  {c : m → Φ} {x : m} {l : Φ × ℕ →₀ ℕ} {f : MatrixPoly m R}

/-- Let `f` be a Borel semi-invariant of weight `l` for the row colouring `c` (`f ∈ nabla R c l`),
and let `γ` be the leading exponent of `f` in the variables `X (x, i)` of the row `x`, for the order
`columnOrder` (which compares the highest column first). Then `γ i ≤ l (c x, i) - l (c x, i + 1)`
for every column `i`, with truncated subtraction: `γ` lies in `interlacing` of the weight at the
colour of `x`. -/
theorem degree_rowExpansion_le_difference (hf : f ∈ nabla R c l) (i : ℕ) :
    columnOrder.degree (rowExpansion x f) i ≤ l (c x, i) - l (c x, i + 1) := by
  classical
  -- Let `v, v'` be the columns `i, i + 1` of the colour of `x`. Semi-invariance under the block
  -- `!![s, -1; 0, T]` gives `f (s v + s T v', -v) = s ^ l i * T ^ l (i + 1) * f (v + T v', v')`.
  -- On the left `T` enters only as `s T`, so no term has more `T` than `s`. On the right, if
  -- `G X_x ^ γ` is the leading term of `f` in row `x`, then `G` is a coefficient of
  -- `T ^ (l (i + 1) + γ i) * s ^ l i`.
  set γ : ℕ →₀ ℕ := columnOrder.degree (rowExpansion x f)
  by_contra! h_lt : l (c x, i) - l (c x, i + 1) < γ i
  -- As `γ ≠ 0`, the polynomial `rowExpansion x f` is not zero, nor is its leading coefficient `G`.
  have hG : (rowExpansion x f).coeff γ ≠ 0 := by grind [MonomialOrder.degree_zero, coeff_degree_eq_zero_iff]
  -- Coefficients lie in `(CoefficientPolynomials m R x)`, polynomials in `s` and `T`: `T` is `Polynomial.X` and `s` is `.C .X`.
  -- `θ` replaces `v` by `v + T v'` in the rows other than `x`.
  let θ : MatrixPoly {a // a ≠ x} R →ₐ[R] (CoefficientPolynomials m R x) :=
    aeval fun (y : {a : m // a ≠ x} × ℕ) ↦ Polynomial.CC (X y) + (Polynomial.X : (CoefficientPolynomials m R x)) * Polynomial.CC (single (c x, i) (X (y.1, i + 1)) (c y.1, y.2))
  have hθ (p : MatrixPoly {a // a ≠ x} R) : (θ p).coeff 0 = .C p := by
    induction p using MvPolynomial.induction_on with
    | C r => simp [CoefficientPolynomials, θ, Polynomial.algebraMap_apply]
    | add p q hp hq => rw [map_add, Polynomial.coeff_add, hp, hq, map_add]
    | mul_X p y hp =>
      have h_X : (θ (X y)).coeff 0 = .C (X y) := by simp [CoefficientPolynomials, θ]
      rw [map_mul, Polynomial.mul_coeff_zero, hp, h_X, map_mul]
  -- `Ψ` does the same in row `x`, at `v = 0` and `v' = X i * X (i + 1)`.
  let Ψ : MatrixPoly m R →ₐ[R] MvPolynomial ℕ (CoefficientPolynomials m R x) :=
    (aevalTower ((mapAlgHom θ).comp
        (algHom R (MatrixPoly {a // a ≠ x} R) (MvPolynomial ℕ (MatrixPoly {a // a ≠ x} R)))) fun j ↦
        (C Polynomial.X * X (i + 1)) ^ single i 1 j * X i ^ single (i + 1) 1 j * X j).comp
      (rowExpansion x).toAlgHom
  letI : CommRing (CoefficientPolynomials m R x) := Polynomial.commRing
  letI : CommRing (MvPolynomial ℕ (CoefficientPolynomials m R x)) :=
    inferInstanceAs (CommRing (AddMonoidAlgebra (CoefficientPolynomials m R x) (ℕ →₀ ℕ)))
  -- `b` is the identity matrix but for the block `!![s, -1; 0, T]`.
  let b : Φ × ℕ × ℕ → MvPolynomial ℕ (CoefficientPolynomials m R x) := fun (τ, j, k) ↦
    single j (C (σ := ℕ) (R := (CoefficientPolynomials m R x))
      (Polynomial.C Polynomial.X ^ single (c x, i) 1 (τ, j) *
        (Polynomial.X : (CoefficientPolynomials m R x)) ^ single (c x, i + 1) 1 (τ, j))) k -
      single (c x, i) (single (j + 1) (1 : MvPolynomial ℕ (CoefficientPolynomials m R x)) k) (τ, j)
  -- `Ψ` sends `X_x ^ γ` to `T ^ γ i` times the monomial of exponent `δ`.
  let δ : ℕ →₀ ℕ := single (i + 1) (γ i) + (single i (γ (i + 1)) + γ)
  -- Left side: the substitution factors through `scale : T ↦ s T`. An entry of `y b` (`y = Ψ ∘ X`)
  -- is `scale` of the entry of `y` plus the value at `T = 0` of the entry of `y b - y`.
  let scale : (CoefficientPolynomials m R x) →ₐ[R] (CoefficientPolynomials m R x) :=
    .restrictScalars R (Polynomial.aeval (R := Polynomial (MatrixPoly {a // a ≠ x} R)) (.C .X * .X))
  have h_factor : aeval (borelMul c b (Ψ ∘ X)) = (mapAlgHom scale).comp
      (aeval (mapAlgHom (Polynomial.aeval 0) ∘ (borelMul c b (Ψ ∘ X) - Ψ ∘ X) + Ψ ∘ X)) := by
    refine algHom_ext fun ⟨y, j⟩ ↦ ?_
    -- Casework on the row `y` and on the column `j` against `i` and `i + 1`; each case is a ring
    -- identity.
    by_cases hy : y = x
    · simp +zetaDelta [rowExpansion, ite_and, mul_sub, hy, single_apply, algHom, mul_assoc,
        borelMul]
      split_ifs <;> subst_vars <;> simp_all [sub_eq_zero, mul_assoc] <;> ring
    · simp +zetaDelta [rowExpansion, ite_and, mul_sub, hy, single_apply, algHom, mul_assoc,
        borelMul]
      split_ifs <;> subst_vars <;> simp_all
      ring
  -- After `T ↦ s T` the coefficient of `T ^ a` is divisible by `s ^ a`.
  have h_scale (p : (CoefficientPolynomials m R x)) {a k : ℕ} (hk : k < a) : ((scale p).coeff a).coeff k = 0 := by
    simp [CoefficientPolynomials, scale, ← Polynomial.comp_eq_aeval, Polynomial.coeff_mul_X_pow', hk.not_ge]
  have h_left : (((aeval (borelMul c b (Ψ ∘ X)) f).coeff δ).coeff (l (c x, i + 1) + γ i)).coeff
      (l (c x, i)) = 0 := by
    have h_deg_lt : l (c x, i) < l (c x, i + 1) + γ i := by omega
    rw [h_factor, AlgHom.comp_apply, mapAlgHom_apply, coeff_map]
    exact h_scale _ h_deg_lt
  -- Right side: the weight factor, and the coefficient of `T ^ γ i` at `δ` in `Ψ f`.
  have h_weight :
      (l.prod fun p k ↦ b (p.1, p.2, p.2) ^ k) = C (.C .X ^ l (c x, i) * .X ^ l (c x, i + 1)) := by
    -- The flags stop `simp` from splitting the powers `s ^ [p = (c x, i)]` into cases, and from
    -- rewriting `C (a ^ n)` as `C a ^ n`.
    simp [b, prod_mul_distrib, -pow_ite, -Prod.mk.injEq, prod_pow_eq_pow_sum, ↓if_mem_support, prod,
      single_apply, mul_pow, ← pow_mul, -C_pow]
  have h_top : (((Ψ f).coeff δ).coeff (γ i)).coeff 0 = (rowExpansion x f).coeff γ := by
    -- Expand `f` along row `x` and apply `Ψ` term by term; only the term of `γ` contributes.
    have h_expand : (Ψ f).coeff δ = ∑ n ∈ (rowExpansion x f).support,
        θ ((rowExpansion x f).coeff n) *
          (.X ^ n i * (X (i + 1) ^ n i * (X i ^ n (i + 1) * monomial n 1) : MvPolynomial ℕ (CoefficientPolynomials m R x)).coeff
            δ) := by
      rw [AlgHom.comp_apply, local_aevalTower_apply, eval₂_eq]
      -- Flags as in `h_weight`; `-map_aeval` keeps `θ` applied to the coefficients.
      simp [prod_mul_distrib, -pow_ite, prod_pow_eq_pow_sum, -map_aeval, ↓if_mem_support,
        algHom, single_apply, mul_pow, ← map_pow, mul_assoc, ← pow_mul, ← map_prod, -C_pow,
        MvPolynomial.coeff_sum]
    rw [h_expand, Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff, Finset.sum_eq_single γ]
    · simp [CoefficientPolynomials, δ, hθ, X_pow_eq_monomial, Polynomial.coeff_mul_X_pow']
    · -- Another exponent `n` reaching `δ` with `n i ≤ γ i` has `n i < γ i`, hence
      -- `γ (i + 1) < n (i + 1)` and equal entries beyond: it exceeds the leading exponent `γ`.
      intro n hn hne
      have h_not_lt : ¬ γ ≺[columnOrder] n := fun h_lt ↦
        MvPolynomial.mem_support_iff.mp hn (coeff_eq_zero_of_lt h_lt)
      -- The term of `n` is nonzero only if `n` reaches `δ` with `n i ≤ γ i`.
      suffices h_vanish : (∀ a : ℕ,
          (if i + 1 = a then n i else 0) + ((if i = a then n (i + 1) else 0) + n a) =
            (if i + 1 = a then γ i else 0) + ((if i = a then γ (i + 1) else 0) + γ a)) →
          n i ≤ γ i → ((θ ((rowExpansion x f).coeff n)).coeff (γ i - n i)).coeff 0 = 0 by
        simpa [CoefficientPolynomials, δ, X_pow_eq_monomial, Polynomial.coeff_mul_X_pow', Finsupp.ext_iff,
          apply_ite Polynomial.coeff, DFunLike.ite_apply, single_apply, ite_apply] using h_vanish
      intro h_shape h_le
      exact absurd (columnOrder_lt_of_forall_add_ite_eq h_shape h_le hne) h_not_lt
    · intro hγ
      exact absurd (MvPolynomial.mem_support_iff.mpr hG) hγ
  -- By semi-invariance the coefficient in `h_left` is the one in `h_top`, so `G = 0`.
  apply hG
  rw [← h_top, ← h_left, mem_nabla.mp hf (MvPolynomial ℕ (CoefficientPolynomials m R x)) b (Ψ ∘ X), h_weight, ← aeval_unique]
  -- `← map_pow` gathers powers inside `C`, which `C_pow` would undo.
  simp [CoefficientPolynomials, Polynomial.coeff_X_pow_mul', ← map_pow, mul_assoc, -C_pow]


end

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceBorelDegree
