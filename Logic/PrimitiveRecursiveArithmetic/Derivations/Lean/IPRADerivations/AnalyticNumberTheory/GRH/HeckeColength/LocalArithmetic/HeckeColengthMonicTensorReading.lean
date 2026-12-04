import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.LocalArithmetic.HeckeColengthMonicArithmeticReading

/-!
# Read the generated tensor in a realized power basis

Read the actual quotient and remainder words as a polynomial
decomposition. Evaluating at the generator of the same monic
relation identifies every product used by the determinant.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthMonicTensorReading

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms naturalTerms_sound)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit)
open StandardArithmetic (eval_add eval_pw eval_eq_single holds_lt holds_le)
open StandardGaussianFiniteFolds (eval_numeral)
open HeckeColengthPackedMinor (modulus width read_digit)
open HeckeColengthPackedProducts (productTable)
open HeckeColengthMonicTensor (monicPowerWord monicProductWord monic_product_table_at)
open HeckeColengthMonicArithmeticReading (residueWordPolynomial residue_word_polynomial_coeff
  residue_word_polynomial_coeff_ge residue_word_polynomial_coeff_of_bound read_sum_coefficient
  read_product_coefficient)
open TerminalFiniteAlgebraEmbedding (basisProductEntry)
open Polynomial (coeff_X_pow coeff_add coeff_mul)
open scoped BigOperators Polynomial

set_option autoImplicit false
set_option maxHeartbeats 610000

variable {k : ℕ}

private theorem eval_coef (q A j : PTm k) (e : Fin k → ℕ) (hq : 0 < termValue q e) :
    termValue (coef q A j) e = (termValue A e / (termValue q e)^termValue j e) % termValue q e := by
  change termValue (digit q A j) e = _
  exact read_digit _ _ _ e hq

private theorem eval_one_le (q : PTm k) (e : Fin k → ℕ) (hq : 0 < termValue q e) :
    naturalTerms.Holds (le one q) e := (holds_le one q e).2 (by
      rw [show termValue (one : PTm k) e = 1 from eval_numeral 1 e]
      exact hq)

/-- The monic polynomial described by the lower coefficient word. -/
noncomputable def residueMonicPolynomial (q d F : ℕ) : (ZMod q)[X] :=
  Polynomial.X^d + residueWordPolynomial q d F

theorem read_full_monic_coefficient (q d F : PTm k) (e : Fin k → ℕ)
    (hq : 1 < termValue q e) (hF : termValue F e < termValue (pw q d) e) (j : ℕ) :
    (termValue (coef q (fullWord q d F) (num j)) e : ZMod (termValue q e)) =
      (residueMonicPolynomial (termValue q e) (termValue d e) (termValue F e)).coeff j := by
  let qv := termValue q e
  let dv := termValue d e
  have hPos : naturalTerms.Holds (le one q) e := eval_one_le q e (by omega)
  have hTwo : naturalTerms.Holds (le (num 2) q) e := (holds_le _ _ e).2 (by
    rw [eval_numeral]
    exact hq)
  have hB := (holds_lt F (pw q d) e).2 hF
  unfold residueMonicPolynomial
  rw [coeff_add, coeff_X_pow, residue_word_polynomial_coeff]
  rcases lt_trichotomy j dv with hj | rfl | hj
  · let Δ := [lt (num j) d, le one q]
    have H := naturalTerms_sound
      ((full_coef_below (Γ := Δ) (p := q) (d := d) (D := F) (i := num j) Prf.hyp0.wk Prf.hyp0).eqTrans
        (monic_coef Prf.hyp0.wk Prf.hyp0))
      e (by simp [Δ, hPos, (holds_lt (num j) d e).2 (by simpa only [eval_numeral] using hj)])
    change termValue (coef q (fullWord q d F) (num j)) e = termValue (coef q F (num j)) e at H
    rw [H, eval_coef _ _ _ e (by omega), eval_numeral, if_neg (ne_of_lt hj), if_pos hj]
    simp
  · let Δ := [lt F (pw q d), le (num 2) q]
    have H := naturalTerms_sound ((full_coef_top (Γ := Δ) (p := q) (d := d) (D := F)
      Prf.hyp0.wk Prf.hyp0).eqTrans (monic_top q d F)) e (by simp [Δ, hTwo, hB])
    change termValue (coef q (fullWord q d F) d) e = termValue one e at H
    have coord : termValue (coef q (fullWord q d F) (num dv)) e =
        termValue (coef q (fullWord q d F) d) e := by
      rw [eval_coef _ _ _ e (by omega), eval_coef _ _ _ e (by omega), eval_numeral]
    rw [coord, H, show termValue (one : PTm k) e = 1 from eval_numeral 1 e, if_pos rfl,
      if_neg (Nat.lt_irrefl dv)]
    simp
  · let Δ := [lt d (num j), lt F (pw q d), le (num 2) q]
    have H := naturalTerms_sound
      ((full_coef_above (Γ := Δ) (p := q) (d := d) (D := F) (i := num j)
        Prf.hyp0.wk.wk Prf.hyp0.wk Prf.hyp0).eqTrans (monic_high Prf.hyp0)) e
      (by simp [Δ, hTwo, hB, (holds_lt d (num j) e).2 (by simpa only [eval_numeral] using hj)])
    change termValue (coef q (fullWord q d F) (num j)) e = 0 at H
    rw [H, if_neg (ne_of_gt hj), if_neg (not_lt_of_gt hj)]
    simp

private theorem power_word_polynomial (q d a : ℕ) (hq : 1 < q) (ha : a < d) :
    residueWordPolynomial q d (q^a) = Polynomial.X^a := by
  ext j
  rw [residue_word_polynomial_coeff_of_bound _ _ _ _ (by omega)
    (Nat.pow_lt_pow_right hq ha), coeff_X_pow]
  rcases lt_trichotomy j a with h | rfl | h
  · have rewrite : q^a = q^j * q^(a-j) := by rw [← pow_add]; congr 1; omega
    have cancel : q^j * q^(a-j) / q^j = q^(a-j) := Nat.mul_div_cancel_left _ (pow_pos (by omega) _)
    rw [rewrite, cancel, Nat.mod_eq_zero_of_dvd (dvd_pow_self q (by omega)), if_neg (ne_of_lt h)]
    simp
  · rw [Nat.div_self (pow_pos (by omega) _), Nat.mod_eq_of_lt hq, if_pos rfl]
    simp
  · rw [Nat.div_eq_of_lt (Nat.pow_lt_pow_right hq h), Nat.zero_mod, if_neg (ne_of_gt h)]
    simp

/-- Semantic polynomial decomposition of the exact coded long
division used to compute one product row. -/
theorem monic_power_word_decomposition (q d F : PTm k) (e : Fin k → ℕ)
    (hq : 1 < termValue q e) (hF : termValue F e < (termValue q e)^termValue d e)
    (i j : Fin (termValue d e)) :
    let qv := termValue q e
    let dv := termValue d e
    let A := pw q (num i.val + num j.val)
    let Q := divQuot q d d F A
    let R := monicPowerWord q d F (num i.val) (num j.val)
    residueWordPolynomial qv dv (termValue R e) +
      residueWordPolynomial qv dv (termValue Q e) * residueMonicPolynomial qv dv (termValue F e) =
      Polynomial.X^(i.val+j.val) := by
  dsimp only
  let qv := termValue q e
  let dv := termValue d e
  let A := pw q (num i.val + num j.val)
  let Q := divQuot q d d F A
  let R := monicPowerWord q d F (num i.val) (num j.val)
  let B := fullWord q d F
  have qPos : 0 < qv := by omega
  have hi := i.isLt
  have hj := j.isLt
  have hI := (holds_lt (num i.val) d e).2 (by simpa only [eval_numeral] using i.isLt)
  have hJ := (holds_lt (num j.val) d e).2 (by simpa only [eval_numeral] using j.isLt)
  have hTwo : naturalTerms.Holds (le (num 2) q) e := (holds_le _ _ e).2 (by
    rw [eval_numeral]
    exact hq)
  have hF' : termValue F e < termValue (pw q d) e := by rwa [eval_pw]
  have hA : termValue A e < termValue (pw q (d+d)) e := by
    unfold A
    simp only [eval_pw, eval_add, eval_numeral]
    exact Nat.pow_lt_pow_right hq (by omega)
  have hnA : naturalTerms.Holds (lt A (pw q (d+d))) e := (holds_lt _ _ e).2 hA
  have hAread := (power_word_polynomial qv (dv+dv) (i.val+j.val) hq (by omega))
  have readA : residueWordPolynomial qv (dv+dv) (termValue A e) = Polynomial.X^(i.val+j.val) := by
    simpa only [A, eval_pw, eval_add, eval_numeral] using hAread
  have bA : termValue A e < qv^(dv+dv) := by simpa only [eval_pw, eval_add] using hA
  have bQ : termValue Q e < qv^dv := by
    have h := naturalTerms_sound
      (quot_lt (Γ := [le one q]) q d d F A Prf.hyp0) e (by simp [eval_one_le q e qPos])
    simpa only [eval_pw] using (holds_lt Q (pw q d) e).1 h
  have bR : termValue R e < qv^dv := by
    let Δ := [lt (num j.val) d, lt (num i.val) d, le (num 2) q]
    have h := naturalTerms_sound
      (HeckeColengthMonicTensor.monic_power_word_lt (Γ := Δ) q d F (num i.val) (num j.val)
        Prf.hyp0.wk.wk Prf.hyp0.wk Prf.hyp0) e (by simp [Δ, hI, hJ, hTwo])
    simpa only [eval_pw] using (holds_lt R (pw q d) e).1 h
  have div : termValue (padd q (d+d) R (pmul q (d+d) Q B)) e = termValue A e := by
    let Δ := [lt A (pw q (d+d)), lt F (pw q d), le (num 2) q]
    exact naturalTerms_sound
      (long_division (Γ := Δ) q d d F A Prf.hyp0.wk.wk Prf.hyp0.wk Prf.hyp0) e
      (by simp [Δ, hTwo, hnA, (holds_lt _ _ e).2 hF'])
  change residueWordPolynomial qv dv (termValue R e) +
      residueWordPolynomial qv dv (termValue Q e) * residueMonicPolynomial qv dv (termValue F e) =
      Polynomial.X^(i.val+j.val)
  rw [← readA]
  ext n
  rw [coeff_add]
  by_cases hn : n < dv+dv
  · have hN : termValue (num n : PTm k) e < termValue (d+d) e := by
      simpa only [eval_numeral, eval_add] using hn
    have same := read_sum_coefficient q (d+d) R (pmul q (d+d) Q B) (num n) e qPos hN
    rw [eval_coef _ _ _ e qPos, div, eval_coef _ _ _ e qPos, eval_numeral] at same
    rw [residue_word_polynomial_coeff_of_bound _ _ _ _ qPos bA,
      residue_word_polynomial_coeff_of_bound _ _ _ _ qPos bR]
    have product : (termValue (coef q (pmul q (d+d) Q B) (num n)) e : ZMod qv) =
        (residueWordPolynomial qv dv (termValue Q e) * residueMonicPolynomial qv dv (termValue F e)).coeff n := by
      rw [read_product_coefficient q (d+d) Q B (num n) e qPos hN, eval_numeral, coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [residue_word_polynomial_coeff_of_bound _ _ _ _ qPos bQ]
      have full := read_full_monic_coefficient q d F e hq hF' (n-t)
      rw [eval_coef _ _ _ e qPos, eval_numeral] at full
      exact congrArg (_ * ·) full
    rw [product] at same
    exact same.symm
  · have hR0 : dv ≤ n := by omega
    rw [residue_word_polynomial_coeff_ge _ _ _ _ hR0,
      residue_word_polynomial_coeff_ge _ _ _ _ (by omega), _root_.zero_add, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_eq_zero fun t ht ↦ ?_
    by_cases hlt : t < dv
    · have hHi : dv < n-t := by simp only [Finset.mem_range] at ht; omega
      rw [residueMonicPolynomial, coeff_add, coeff_X_pow, if_neg (ne_of_gt hHi),
        residue_word_polynomial_coeff_ge _ _ _ _ hHi.le]
      simp
    · rw [residue_word_polynomial_coeff_ge _ _ _ _ (Nat.le_of_not_gt hlt)]
      simp

/-- The literal generated tensor gives the correct products of powers
of the shared generator in the realized residue algebra. -/
theorem monic_product_table_reads_powers {K : Type*} [CommRing K] {P : PTm k} {e : Fin k → ℕ}
    (φ : ZMod (termValue (modulus P) e) →+* K) (F : PTm k) (a : K)
    (hq : 1 < termValue (modulus P) e)
    (hF : termValue F e < (termValue (modulus P) e)^termValue (width P) e)
    (hRoot : Polynomial.eval₂ φ a
      (residueMonicPolynomial (termValue (modulus P) e) (termValue (width P) e) (termValue F e)) = 0)
    (i j : Fin (termValue (width P) e)) :
    let C := monicProductWord (modulus P) (width P) F
    a^i.val * a^j.val = ∑ l : Fin (termValue (width P) e),
      φ (termValue (basisProductEntry (productTable P C) (num i.val) (num j.val) (num l.val)) e) * a^l.val := by
  dsimp only
  let q := modulus P
  let d := width P
  let C := monicProductWord q d F
  let R := monicPowerWord q d F (num i.val) (num j.val)
  let f := residueMonicPolynomial (termValue q e) (termValue d e) (termValue F e)
  have split := monic_power_word_decomposition q d F e hq hF i j
  dsimp only at split
  have evaluated := congrArg (Polynomial.eval₂ φ a) split
  have hEval : Polynomial.eval₂ φ a
      (residueWordPolynomial (termValue q e) (termValue d e) (termValue R e)) = a^(i.val+j.val) := by
    change Polynomial.eval₂ φ a
      (residueWordPolynomial (termValue q e) (termValue d e) (termValue R e) + _ * f) = _ at evaluated
    have root : Polynomial.eval₂ φ a f = 0 := hRoot
    simpa [Polynomial.eval₂_add, Polynomial.eval₂_mul, root,
      Polynomial.eval₂_pow] using evaluated
  rw [← pow_add, ← hEval, residueWordPolynomial, Polynomial.eval₂_finsetSum, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Polynomial.eval₂_monomial]
  have hi := (holds_lt (num i.val) d e).2 (by simpa only [eval_numeral] using i.isLt)
  have hj := (holds_lt (num j.val) d e).2 (by simpa only [eval_numeral] using j.isLt)
  have hl := (holds_lt (num l.val) d e).2 (by simpa only [eval_numeral] using l.isLt)
  have hQ : 0 < termValue q e := Nat.zero_lt_of_lt hq
  have hD : 0 < termValue d e := Nat.zero_lt_of_lt l.isLt
  let Δ := [lt (num l.val) d, lt (num j.val) d, lt (num i.val) d, le one d, le one q]
  have digitEq := naturalTerms_sound
    (monic_product_table_at (Γ := Δ) P F (num i.val) (num j.val) (num l.val)
      Prf.hyp0.wk.wk.wk.wk Prf.hyp0.wk.wk.wk Prf.hyp0.wk.wk Prf.hyp0.wk Prf.hyp0) e
    (by simp [Δ, hi, hj, hl, eval_one_le q e hQ, eval_one_le d e hD])
  change termValue (basisProductEntry (productTable P C) (num i.val) (num j.val) (num l.val)) e =
    termValue (digit q R (num l.val)) e at digitEq
  rw [digitEq, read_digit _ _ _ e hQ, eval_numeral]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthMonicTensorReading
