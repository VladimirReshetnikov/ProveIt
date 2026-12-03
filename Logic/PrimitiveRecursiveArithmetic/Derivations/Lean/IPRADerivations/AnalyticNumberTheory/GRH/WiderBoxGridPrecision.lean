import IPRADerivations.AnalyticNumberTheory.GRH.WiderBoxMargin
import IPRADerivations.AnalyticNumberTheory.GRH.DirichletRightStripMargin
import IPRADerivations.AnalyticNumberTheory.GRH.PrincipalApproximantBounds
import IPRADerivations.AnalyticNumberTheory.GRH.NonprincipalRightGridCompleteness

/-!
# An explicit resolution for the literal report grids

The actual principal and nonprincipal character functions satisfy the
upper bound in the wider-box precision estimate. The Euler line pays
for the center of each disk and for the right half of the contour box.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WiderBoxGridPrecision

open_ipra
open DirichletCharacter
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms)
open StandardGaussianFiniteFolds (eval_numeral)
open ComplexQuarticBoxCover (InBox)
open NonprincipalExponentCoefficient (TableMatches)
open WiderBoxMargin (InWiderBox offset majorant majorant_pos precisionExponent resolution resolution_pos margin_le_two)
open DirichletRightStripMargin (half_le_norm_LFunction_of_two_le
  half_le_norm_regularized_principal_of_two_le)

private theorem upper_inputs (L H : ℕ) {z : ℂ} (hz : InWiderBox L H z) :
    (1/4 : ℝ) ≤ z.re ∧ ‖z‖ ≤ (H : ℝ)+8 := by
  have hδ : 0 ≤ WiderBoxMargin.offset L := by unfold WiderBoxMargin.offset; positivity
  have hre : 1/2+WiderBoxMargin.offset L/2 ≤ z.re := hz.1
  have hpos : 0 ≤ z.re := by linarith
  have h := Complex.norm_le_abs_re_add_abs_im z
  rw [abs_of_nonneg hpos] at h
  constructor
  · linarith
  · linarith only [h,hz.2.1,hz.2.2]

/-- The report's common magnitude majorant applies to the actual principal function. -/
theorem principal_norm_le (q L H : ℕ) [NeZero q] {z : ℂ} (hz : InWiderBox L H z) :
    ‖LFunctionTrivChar₁ q z‖ ≤ (majorant q H : ℝ) := by
  let B := (H : ℝ)+8
  have hB : 8 ≤ B := by dsimp [B]; linarith only [Nat.cast_nonneg (α := ℝ) H]
  obtain ⟨hre,hn⟩ := upper_inputs L H hz
  have h := PrincipalApproximantBounds.norm_principal_positive_half_plane q
    (by norm_num : (0 : ℝ) < 1/4) hre hn
  have hh : B+3+(B+1)*B/(1/4) ≤ 256*B^2 := by
    nlinarith [sq_nonneg (B-8)]
  exact h.trans <| calc
    _ ≤ (q : ℝ)*(256*B^2) := mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _)
    _ ≤ ((q : ℝ)+1)*(256*B^2) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by simp only [majorant,Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_one,
      Nat.cast_ofNat]; unfold B; ring

/-- The report's common magnitude majorant applies to every nonprincipal character. -/
theorem nonprincipal_norm_le {q L H : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) {z : ℂ} (hz : InWiderBox L H z) :
    ‖χ.LFunction z‖ ≤ (majorant q H : ℝ) := by
  let B := (H : ℝ)+8
  have hB : 8 ≤ B := by dsimp [B]; linarith only [Nat.cast_nonneg (α := ℝ) H]
  obtain ⟨hre,hn⟩ := upper_inputs L H hz
  have h := NonprincipalApproximantDiskBounds.norm_on_positive_half_plane χ hχ
    (by norm_num : (0 : ℝ) < 1/4) hre hn
  have hh : 1+B/(1/4) ≤ 256*B^2 := by
    nlinarith [sq_nonneg (B-8)]
  exact h.trans <| calc
    _ ≤ (q : ℝ)*(256*B^2) := mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _)
    _ ≤ ((q : ℝ)+1)*(256*B^2) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by simp only [majorant,Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_one,
      Nat.cast_ofNat]; unfold B; ring

private theorem margin_value (q L H : ℕ) :
    2/(resolution q L H : ℝ) = ((2 : ℝ)^precisionExponent q L H)⁻¹ := by
  rw [resolution,Nat.cast_pow,Nat.cast_ofNat,pow_succ]
  have hp : (2 : ℝ)^precisionExponent q L H ≠ 0 := by positivity
  field_simp

private theorem precision_pos (q L H : ℕ) (hL : 0 < L) : 0 < precisionExponent q L H := by
  unfold precisionExponent
  have hb : 1 < 2*majorant q H := by
    have hm := majorant_pos q H
    omega
  have h := Nat.clog_pos (by decide : 1 < 2) hb
  exact Nat.mul_pos (Nat.mul_pos (by decide) hL) h

private theorem full_margin (q L H : ℕ) (hL : 0 < L) (f : ℂ → ℂ)
    (hf : Differentiable ℂ f)
    (hupper : ∀ w, InWiderBox L H w → ‖f w‖ ≤ (majorant q H : ℝ))
    (hEuler : ∀ w : ℂ, 2 ≤ w.re → 1/2 ≤ ‖f w‖)
    (hnz : ∀ w, InWiderBox L H w → f w ≠ 0)
    {z : ℂ} (hz : InBox L H z) : 2/(resolution q L H : ℝ) ≤ ‖f z‖ := by
  rw [margin_value]
  rcases _root_.le_total z.re 2 with h | h
  · exact margin_le_two q L H hL f hf hupper (fun w hw _ => hEuler w hw.ge) hnz hz h
  · refine _root_.le_trans ?_ (hEuler z h)
    rw [← one_div]
    have hb : (2 : ℝ)^1 ≤ (2 : ℝ)^precisionExponent q L H :=
      pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt (precision_pos q L H hL))
    exact one_div_le_one_div_of_le (by norm_num) (by simpa only [_root_.pow_one] using hb)

/-- The principal grid at the explicit report resolution passes every literal vertex test. -/
theorem principal_gridCertified (q J L H : ℕ) [NeZero q] (hL : 0 < L) (hHJ : H ≤ J+8)
    (hnz : ∀ z, InWiderBox L H z → LFunctionTrivChar₁ q z ≠ 0) :
    PrincipalRightRationalGrid.GridCertified q J L H (resolution q L H) :=
  PrincipalRightGridCompleteness.gridCertified_of_margin q J L H _ hL (resolution_pos q L H) hHJ
    (fun z hz => full_margin q L H hL _ (differentiable_LFunctionTrivChar₁ q)
      (fun _ hw => principal_norm_le q L H hw)
      (fun _ hw => half_le_norm_regularized_principal_of_two_le q hw) hnz (z := z) hz)

/-- The arbitrary nonprincipal exponent-table grid passes at the explicit report resolution. -/
theorem nonprincipal_holds_gridFormula {k : ℕ} (C q h J L H : PTm k) (e : Fin k → ℕ)
    [NeZero (termValue q e)] (χ : DirichletCharacter ℂ (termValue q e)) (hχ : χ ≠ 1)
    (hh : 0 < termValue h e) (hrows : TableMatches C q h e χ)
    (hL : 0 < termValue L e) (hHJ : termValue H e ≤ termValue J e+8)
    (hnz : ∀ z, InWiderBox (termValue L e) (termValue H e) z → χ.LFunction z ≠ 0) :
    naturalTerms.Holds (NonprincipalExponentGridFormula.gridFormula C q h J L H
      (num (resolution (termValue q e) (termValue L e) (termValue H e)))) e := by
  let Q := termValue q e
  let L' := termValue L e
  let H' := termValue H e
  let d : PTm k := num (resolution Q L' H')
  have hd : termValue d e = resolution Q L' H' := eval_numeral _ _
  have hd' : 0 < termValue d e := by rw [hd]; exact resolution_pos Q L' H'
  have hQ : 0 < Q := Nat.pos_of_ne_zero (NeZero.ne Q)
  apply (NonprincipalExponentGridFormula.holds_gridFormula_iff C q h J L H d e hQ hL hd').2
  refine NonprincipalRightGridCompleteness.gridCertified_of_margin C q h J L H d e χ hχ hh
    hrows hL hd' hHJ ?_
  rw [hd]
  intro z hz
  exact full_margin Q L' H' hL _ (differentiable_LFunction hχ)
    (fun _ hw => nonprincipal_norm_le χ hχ hw)
    (fun _ hw => half_le_norm_LFunction_of_two_le χ hw) hnz hz

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WiderBoxGridPrecision
