import New.Derivatives.Vacuum.IntegralVacuum
import Lib.General.NumberTheory.PadicLimitsValuation
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots

/-!
# Arithmetic and rescaling of the original rank-one vacuum values

The local condition gives algebraicity of each scaled value. It also
makes ratios of different admissible scales algebraic, since a nonzero
finite vacuum value cancels. Unit phases preserve both source bounds,
so the normalization predicate admits ratios of arbitrarily large degree.
-/

noncomputable section

namespace New.Parameters

open NumberField Space Polynomial

variable {P : Parameters} {s : ℕ} {a b : ℂ}

/-- Every actual scaled finite value is algebraic, already by the
uniform bound at the embeddings over the prime two. -/
theorem IsVacuumScale.isAlgebraic_value (h : P.IsVacuumScale s a)
    (x : Unit → 𝔸f (P.E s)) :
    IsAlgebraic ℚ (a * (stdSpace (P.E s) Unit).vacElem (finVec x)) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  apply isAlgebraic_of_norm_complexToCp_le (ℓ := 2) (c := 1)
  intro ι
  let : PadicPlace 2 := ⟨complexToCp ι⟩
  exact h.norm_le_one 2 x

/-- The raw rank-one vacuum has a nonzero finite adelic value. -/
theorem exists_rankOne_vacElem_finVec_ne_zero (P : Parameters) (s : ℕ) :
    ∃ x : Unit → 𝔸f (P.E s), (stdSpace (P.E s) Unit).vacElem (finVec x) ≠ 0 := by
  obtain ⟨x, hx⟩ := exists_intVacuum_ne_zero (V := stdSpace (P.E s) Unit)
  refine ⟨x, fun hzero => ?_⟩
  exact hx (by simp [intVacuum, hzero])

/-- Ratios of admissible scales are algebraic. No control of the raw
vacuum's own scalar is needed for this conclusion. -/
theorem IsVacuumScale.isAlgebraic_div (ha : P.IsVacuumScale s a) (hb : P.IsVacuumScale s b) :
    IsAlgebraic ℚ (a / b) := by
  obtain ⟨x, hx⟩ := P.exists_rankOne_vacElem_finVec_ne_zero s
  have h := ((ha.isAlgebraic_value x).isIntegral.mul (hb.isAlgebraic_value x).isIntegral.inv).isAlgebraic
  rw [← div_eq_mul_inv, mul_div_mul_right _ _ hx] at h
  exact h

/-- Removing the common vacuum scalar by dividing by a nonzero marked
value gives algebraic finite readbacks for the raw vacuum itself. -/
theorem isAlgebraic_rankOne_vacElem_div (x y : Unit → 𝔸f (P.E s)) :
    IsAlgebraic ℚ ((stdSpace (P.E s) Unit).vacElem (finVec x) /
      (stdSpace (P.E s) Unit).vacElem (finVec y)) := by
  have h := P.isVacuumScale_vacuumScale s
  have hDiv := ((h.isAlgebraic_value x).isIntegral.mul (h.isAlgebraic_value y).isIntegral.inv).isAlgebraic
  rw [← div_eq_mul_inv, mul_div_mul_left _ _ h.ne_zero] at hDiv
  exact hDiv

/-- Root-of-unity changes preserve the same literal archimedean and
local inequalities used for the original scale. -/
theorem IsVacuumScale.mul_phase (h : P.IsVacuumScale s a) {u : ℂ} (hu : IsOfFinOrder u) :
    P.IsVacuumScale s (u * a) := by
  have hne : u ≠ 0 := norm_pos_iff.mp (hu.norm_eq_one.symm ▸ zero_lt_one)
  refine ⟨mul_ne_zero hne h.ne_zero, fun p _ _ x => ?_, fun σ x => ?_⟩
  · have hUnit : ‖ιₚ u‖ = 1 := ((ιₚ : ℂ →* ℂ_[p]).isOfFinOrder hu).norm_eq_one
    rw [mul_assoc, map_mul, norm_mul, hUnit, one_mul]
    exact h.norm_le_one p x
  · have hUnit : ‖σ u‖ = 1 := ((σ : ℂ →* ℂ).isOfFinOrder hu).norm_eq_one
    rw [mul_assoc, map_mul, norm_mul, hUnit, one_mul]
    exact h.norm_gal_le σ x

/-- The original scale predicate permits relative degrees above any
given bound, even when the size and integrality inequalities are fixed. -/
theorem IsVacuumScale.exists_phase_minpoly_degree_gt (h : P.IsVacuumScale s a) (B : ℕ) :
    ∃ b : ℂ, P.IsVacuumScale s b ∧ B < (minpoly ℚ (b / a)).natDegree := by
  obtain ⟨l, hl, hPrime⟩ := Nat.exists_infinite_primes (B + 2)
  let : NeZero l := ⟨hPrime.ne_zero⟩
  let : NeZero (l : ℚ) := ⟨by exact_mod_cast hPrime.ne_zero⟩
  let u := Complex.exp (2 * Real.pi * Complex.I / l)
  have hu : IsPrimitiveRoot u l := Complex.isPrimitiveRoot_exp l hPrime.ne_zero
  refine ⟨u * a, h.mul_phase (isOfFinOrder_iff_pow_eq_one.mpr ⟨l, hPrime.pos, hu.pow_eq_one⟩), ?_⟩
  have hPoly : minpoly ℚ u = cyclotomic l ℚ :=
    (hu.minpoly_eq_cyclotomic_of_irreducible (cyclotomic.irreducible_rat hPrime.pos)).symm
  rw [mul_div_cancel_right₀ _ h.ne_zero, hPoly, natDegree_cyclotomic, Nat.totient_prime hPrime]
  omega

end New.Parameters

end
