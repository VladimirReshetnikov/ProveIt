import IPRADerivations.AnalyticNumberTheory.GRH.Certificates.Reports.WiderBoxCountedMargin
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.DirichletWiderBoxBounds
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.DirichletRightStripMargin
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Nonprincipal.Bounds.NonprincipalRightGridCompleteness

/-!
# Literal contour grids at the Jensen resolution

The report's zero count replaces the larger Harnack exponent at every
active vertex. The same rational vertex guards and evaluators apply.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WiderBoxCountedGridPrecision

open_ipra
open DirichletCharacter
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms)
open StandardGaussianFiniteFolds (eval_numeral)
open ComplexQuarticBoxCover (InBox)
open NonprincipalExponentCoefficient (TableMatches)
open WiderBoxMargin (InWiderBox majorant majorant_pos)
open WiderBoxCountedMargin (precisionExponent resolution resolution_pos margin_le_two)
open DirichletRightStripMargin (half_le_norm_LFunction_of_two_le
  half_le_norm_regularized_principal_of_two_le)

private theorem precision_pos (q L H : ℕ) : 0 < precisionExponent q L H := by
  unfold precisionExponent
  have hb : 1 < 2*majorant q H := by
    have hm := majorant_pos q H
    omega
  exact Nat.mul_pos (Nat.clog_pos (by decide : 1 < 2) hb) (by omega)

private theorem margin_value (q L H : ℕ) :
    2/(resolution q L H : ℝ) = ((2 : ℝ)^precisionExponent q L H)⁻¹ := by
  rw [resolution,Nat.cast_pow,Nat.cast_ofNat,pow_succ]
  have hp : (2 : ℝ)^precisionExponent q L H ≠ 0 := by positivity
  field_simp

private theorem full_margin (q L H : ℕ) (hL : 0 < L) (f : ℂ → ℂ)
    (hf : Differentiable ℂ f)
    (hupper : ∀ w : ℂ, 1/8 ≤ w.re → ‖w‖ ≤ (H : ℝ)+8 → ‖f w‖ ≤ (majorant q H : ℝ))
    (hEuler : ∀ w : ℂ, 2 ≤ w.re → 1/2 ≤ ‖f w‖)
    (hnz : ∀ w, InWiderBox L H w → f w ≠ 0)
    {z : ℂ} (hz : InBox L H z) : 2/(resolution q L H : ℝ) ≤ ‖f z‖ := by
  rw [margin_value]
  rcases _root_.le_total z.re 2 with h | h
  · exact margin_le_two q L H hL f hf hupper (fun w hw _ => hEuler w hw.ge) hnz hz h
  · refine _root_.le_trans ?_ (hEuler z h)
    rw [← one_div]
    have hb : (2 : ℝ)^1 ≤ (2 : ℝ)^precisionExponent q L H :=
      pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt (precision_pos q L H))
    exact one_div_le_one_div_of_le (by norm_num) (by simpa only [_root_.pow_one] using hb)

/-- The actual principal grid passes at the sharper Jensen resolution. -/
theorem principal_gridCertified (q J L H : ℕ) [NeZero q] (hL : 0 < L) (hHJ : H ≤ J+8)
    (hnz : ∀ z, InWiderBox L H z → LFunctionTrivChar₁ q z ≠ 0) :
    PrincipalRightRationalGrid.GridCertified q J L H (resolution q L H) := by
  refine PrincipalRightGridCompleteness.gridCertified_of_margin q J L H _ hL (resolution_pos q L H) hHJ
    (fun z hz => full_margin q L H hL _ (differentiable_LFunctionTrivChar₁ q) ?_
      (fun _ hw => half_le_norm_regularized_principal_of_two_le q hw) hnz (z := z) hz)
  intro z hz hn
  simpa only [majorant,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] using
    DirichletWiderBoxBounds.norm_principal_le q (Nat.cast_nonneg (α := ℝ) H) hz hn

/-- The arbitrary nonprincipal grid passes for any term that reads as the Jensen resolution. -/
theorem nonprincipal_holds_gridFormula_at_resolution {k : ℕ} (C q h J L H D : PTm k) (e : Fin k → ℕ)
    [NeZero (termValue q e)] (χ : DirichletCharacter ℂ (termValue q e)) (hχ : χ ≠ 1)
    (hh : 0 < termValue h e) (hrows : TableMatches C q h e χ)
    (hL : 0 < termValue L e) (hHJ : termValue H e ≤ termValue J e+8)
    (hd : termValue D e = resolution (termValue q e) (termValue L e) (termValue H e))
    (hnz : ∀ z, InWiderBox (termValue L e) (termValue H e) z → χ.LFunction z ≠ 0) :
    naturalTerms.Holds (NonprincipalExponentGridFormula.gridFormula C q h J L H D) e := by
  let Q := termValue q e
  let L' := termValue L e
  let H' := termValue H e
  have hd' : 0 < termValue D e := by rw [hd]; exact resolution_pos Q L' H'
  have hQ : 0 < Q := Nat.pos_of_ne_zero (NeZero.ne Q)
  apply (NonprincipalExponentGridFormula.holds_gridFormula_iff C q h J L H D e hQ hL hd').2
  refine NonprincipalRightGridCompleteness.gridCertified_of_margin C q h J L H D e χ hχ hh
    hrows hL hd' hHJ ?_
  rw [hd]
  intro z hz
  refine full_margin Q L' H' hL _ (differentiable_LFunction hχ) ?_
    (fun _ hw => half_le_norm_LFunction_of_two_le χ hw) hnz hz
  intro w hw hn
  simpa only [majorant,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] using
    DirichletWiderBoxBounds.norm_nonprincipal_le χ hχ (Nat.cast_nonneg (α := ℝ) H') hw hn

/-- The same grid at the literal numeral for the sharper Jensen resolution. -/
theorem nonprincipal_holds_gridFormula {k : ℕ} (C q h J L H : PTm k) (e : Fin k → ℕ)
    [NeZero (termValue q e)] (χ : DirichletCharacter ℂ (termValue q e)) (hχ : χ ≠ 1)
    (hh : 0 < termValue h e) (hrows : TableMatches C q h e χ)
    (hL : 0 < termValue L e) (hHJ : termValue H e ≤ termValue J e+8)
    (hnz : ∀ z, InWiderBox (termValue L e) (termValue H e) z → χ.LFunction z ≠ 0) :
    naturalTerms.Holds (NonprincipalExponentGridFormula.gridFormula C q h J L H
      (num (resolution (termValue q e) (termValue L e) (termValue H e)))) e :=
  nonprincipal_holds_gridFormula_at_resolution _ _ _ _ _ _ _ e χ hχ hh hrows hL hHJ
    (eval_numeral _ _) hnz

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WiderBoxCountedGridPrecision
