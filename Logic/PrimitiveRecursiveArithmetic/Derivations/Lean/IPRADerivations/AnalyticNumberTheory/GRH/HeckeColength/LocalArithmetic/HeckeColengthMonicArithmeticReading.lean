import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.LocalArithmetic.HeckeColengthMonicTensor
import Mathlib.Algebra.Polynomial.Div

/-!
# Read the coefficient arithmetic of the monic tensor

The natural digits of the long-division words are coefficients
over the same finite scalar ring used by the selected determinant.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthMonicArithmeticReading

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms naturalTerms_sound)
open StandardArithmetic (eval_eq eval_eq_single eval_inst2 eval_sumF eval_quo eval_rem eval_pw
  eval_succ eval_add eval_mul eval_monus holds_lt holds_le)
open StandardGaussianFiniteFolds (eval_numeral)
open Polynomial (monomial coeff_monomial coeff_mul)
open scoped BigOperators Polynomial

set_option autoImplicit false
set_option maxHeartbeats 440000

variable {k : ℕ}

private theorem eval_coefficient (q A j : PTm k) (e : Fin k → ℕ) (hq : 0 < termValue q e) :
    termValue (coef q A j) e = (termValue A e / (termValue q e)^termValue j e) % termValue q e := by
  unfold coef
  rw [eval_rem _ _ e hq, eval_quo _ _ e (by rw [eval_pw]; exact pow_pos hq _), eval_pw]

private theorem eval_convolution (q A B j : PTm k) (e : Fin k → ℕ) (hq : 0 < termValue q e) :
    termValue (conv q A B j) e =
      ∑ i ∈ Finset.range (termValue j e + 1),
        ((termValue A e / (termValue q e)^i) % termValue q e) *
          ((termValue B e / (termValue q e)^(termValue j e-i)) % termValue q e) := by
  unfold conv
  rw [eval_sumF, eval_succ]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  conv_lhs => rw [← eval_numeral i e, ← eval_inst2, StandardArithmetic.eval_eq e (conv_term (Γ := []) q A B j (num i))]
  rw [eval_mul, eval_coefficient _ _ _ e hq, eval_coefficient _ _ _ e hq, eval_monus, eval_numeral]

/-- Reading the coded product at a live coefficient gives the
convolution of residues in the same base ring. -/
theorem read_product_coefficient (q N A B j : PTm k) (e : Fin k → ℕ)
    (hq : 0 < termValue q e) (hj : termValue j e < termValue N e) :
    (termValue (coef q (pmul q N A B) j) e : ZMod (termValue q e)) =
      ∑ i ∈ Finset.range (termValue j e+1),
        (((termValue A e / (termValue q e)^i) % termValue q e : ℕ) : ZMod (termValue q e)) *
         (((termValue B e / (termValue q e)^(termValue j e-i)) % termValue q e : ℕ) : ZMod (termValue q e)) := by
  let Δ := [lt j N, le one q]
  have hj' := (holds_lt j N e).2 hj
  have hq' := (holds_le one q e).2 (by rw [show termValue (one : PTm k) e = 1 from eval_numeral 1 e]; exact hq)
  have eq := naturalTerms_sound (pmul_coef (Γ := Δ) q N A B Prf.hyp0.wk Prf.hyp0) e
    (by simp [Δ, hj', hq'])
  change termValue (coef q (pmul q N A B) j) e = termValue (rem (conv q A B j) q) e at eq
  rw [eq, eval_rem _ _ e hq, ZMod.natCast_mod, eval_convolution _ _ _ _ e hq]
  simp only [Nat.cast_sum, Nat.cast_mul]

/-- Reading the coded sum at a live coefficient gives addition
in the same base ring. -/
theorem read_sum_coefficient (q N A B j : PTm k) (e : Fin k → ℕ)
    (hq : 0 < termValue q e) (hj : termValue j e < termValue N e) :
    (termValue (coef q (padd q N A B) j) e : ZMod (termValue q e)) =
      (termValue (coef q A j) e : ZMod (termValue q e)) + (termValue (coef q B j) e : ZMod (termValue q e)) := by
  let Δ := [lt j N, le one q]
  have hj' := (holds_lt j N e).2 hj
  have hq' := (holds_le one q e).2 (by rw [show termValue (one : PTm k) e = 1 from eval_numeral 1 e]; exact hq)
  have eq := naturalTerms_sound (padd_coef (Γ := Δ) q N A B Prf.hyp0.wk Prf.hyp0) e
    (by simp [Δ, hj', hq'])
  change termValue (coef q (padd q N A B) j) e =
    termValue (rem (coef q A j + coef q B j) q) e at eq
  rw [eq, eval_rem _ _ e hq, ZMod.natCast_mod, eval_add, Nat.cast_add]

/-- Interpret a bounded base word as a polynomial over the finite
scalar ring, in the native least-significant-coefficient order. -/
noncomputable def residueWordPolynomial (q N A : ℕ) : (ZMod q)[X] :=
  ∑ i ∈ Finset.range N, monomial i (((A / q^i) % q : ℕ) : ZMod q)

theorem residue_word_polynomial_coeff (q N A i : ℕ) :
    (residueWordPolynomial q N A).coeff i = if i < N then ((A / q^i) % q : ℕ) else 0 := by
  classical
  simp [residueWordPolynomial, coeff_monomial, Finset.sum_ite_eq']

theorem residue_word_polynomial_coeff_of_bound (q N A i : ℕ)
    (hq : 0 < q) (hA : A < q^N) :
    (residueWordPolynomial q N A).coeff i = ((A / q^i) % q : ℕ) := by
  rw [residue_word_polynomial_coeff]
  split_ifs with hi
  · rfl
  · have hd : A < q^i :=
      hA.trans_le (Nat.pow_le_pow_right hq (Nat.le_of_not_gt hi))
    rw [Nat.div_eq_of_lt hd, Nat.zero_mod, Nat.cast_zero]

/-- The read-back coefficient is zero beyond the finite word. -/
theorem residue_word_polynomial_coeff_ge (q N A i : ℕ) (hi : N ≤ i) :
    (residueWordPolynomial q N A).coeff i = 0 := by
  rw [residue_word_polynomial_coeff, if_neg (not_lt_of_ge hi), Nat.cast_zero]

/-- Both sides of the coded convolution are exact at the live
coefficient when the source operands are bounded words. -/
theorem read_product_word_polynomial_at (q N A B j : PTm k) (aWidth bWidth : ℕ) (e : Fin k → ℕ)
    (hq : 0 < termValue q e) (hj : termValue j e < termValue N e)
    (hA : termValue A e < (termValue q e)^aWidth) (hB : termValue B e < (termValue q e)^bWidth) :
    (termValue (coef q (pmul q N A B) j) e : ZMod (termValue q e)) =
      (residueWordPolynomial (termValue q e) aWidth (termValue A e) *
        residueWordPolynomial (termValue q e) bWidth (termValue B e)).coeff (termValue j e) := by
  rw [read_product_coefficient q N A B j e hq hj, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [residue_word_polynomial_coeff_of_bound _ _ _ _ hq hA,
    residue_word_polynomial_coeff_of_bound _ _ _ _ hq hB]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthMonicArithmeticReading
