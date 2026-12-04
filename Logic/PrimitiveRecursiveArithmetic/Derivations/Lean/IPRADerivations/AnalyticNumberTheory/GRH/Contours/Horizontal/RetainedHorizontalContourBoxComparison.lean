import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalContourEulerComparison
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Nonprincipal.Taylor.NonprincipalExponentRightBox

/-! # The part of each horizontal edge covered by the original E0 box -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalContourBoxComparison

open_ipra
open Set DirichletCharacter
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open StandardGaussian (readGaussian)
open GeneratedExponentTables (block)
open NonprincipalExponentCoefficient (TableMatches)
open NonprincipalExponentTaylorSplit (roots leading)
open NonprincipalExponentRightBox (GridCertified LFunction_box_margin)
open ComplexQuarticBoxCover (left InBox)
open QuarticTaylorContour (cutoff_lt_two)
open QuarticTaylorApproximation (anchor)
open QuarticSplitLogDerivative (comparisonCost)
open RetainedHorizontalContourPoleQuadrature (kernelCap)
open RetainedHorizontalContourEulerComparison (horizontalIntegral horizontalPoles horizontalLogDerivative
  retained_horizontal_comparison_of_margin)

variable {n : ℕ}

/-- On the part of the selected horizontal edge inside the certified
right box, the original grid supplies the analytic margin. The remaining
Taylor precision condition uses the same comparison cost as on the
certified rectangle. -/
theorem retained_horizontal_comparison_on_box_part (q ordinal J k L H D : PTm n) (e : Fin n → ℕ)
    [NeZero (termValue q e)] (χ : DirichletCharacter ℂ (termValue q e)) (hχ : χ ≠ 1)
    (hrows : let T := entry (block q) ordinal
      0 < termValue (fstT T) e ∧ TableMatches (sndT T) q (fstT T) e χ)
    (hk : 2 ≤ termValue k e) (y h : ℕ) (hy : 0 < y) (hh : 0 < h)
    (hL : 0 < termValue L e) (hD : 0 < termValue D e)
    (hHEIGHT : termValue H e ≤ termValue J e+8)
    (cert : let T := entry (block q) ordinal
      GridCertified (sndT T) q (fstT T) J L H D e)
    (c t η : ℝ) (hc₂ : c ≤ 2) (ht₀ : t ≠ 0) (htH : |t| ≤ termValue H e) (hη : 0 < η)
    (hsep : let T := entry (block q) ordinal
      let R := roots (sndT T) q (fstT T) J k
      ∀ i < termValue (length R) e, η ≤ |t-(readGaussian (entry R (num i)) e).im|)
    (hsmall : (1/2 : ℝ)^(termValue k e) ≤ 1/(4*(termValue D e : ℝ))) :
    let T := entry (block q) ordinal
    let R := roots (sndT T) q (fstT T) J k
    let s := Finset.range (termValue (length R) e)
    let α := fun i => readGaussian (entry R (num i)) e+(anchor (termValue J e) : ℂ)
    let ε := (1/2 : ℝ)^(termValue k e)
    let c' := max c (left (termValue L e))
    ‖horizontalIntegral y h c' t (horizontalPoles s α t)-
      horizontalIntegral y h c' t (horizontalLogDerivative χ t)‖ ≤
      (2-c')*kernelCap y h t*(comparisonCost (termValue q e) (termValue J e) (termValue D e) : ℝ)*ε := by
  let T := entry (block q) ordinal
  let C := sndT T
  let ord := fstT T
  let c' := max c (left (termValue L e))
  let d := termValue D e
  let μ := 1/(2*(d : ℝ))
  let ε := (1/2 : ℝ)^(termValue k e)
  have hd : (0 : ℝ) < d := Nat.cast_pos.2 hD
  have hμ : 0 < μ := by positivity
  have hε : ε ≤ μ/2 := hsmall.trans_eq (by dsimp only [μ,d]; ring)
  have hc' : c' ≤ 2 := max_le hc₂ (cutoff_lt_two _ hL).le
  have hc₀ : 1/32 ≤ c' := by
    have low : (1/2 : ℝ) ≤ left (termValue L e) := by
      unfold left
      exact le_add_of_nonneg_right (by positivity)
    exact (by norm_num : (1/32 : ℝ) ≤ 1/2).trans (low.trans (le_max_right _ _))
  have htJ : |t| ≤ (termValue J e : ℝ)+8 := htH.trans (by exact_mod_cast hHEIGHT)
  have hF (x : ℝ) (hx : x ∈ Icc c' 2) : μ ≤ ‖χ.LFunction ⟨x,t⟩‖ := by
    have hxB : InBox (termValue L e) (termValue H e) ⟨x,t⟩ :=
      ⟨(le_max_right c (left (termValue L e))).trans hx.1,hx.2.trans (by norm_num),htH⟩
    exact LFunction_box_margin C q ord J L H D e χ hχ hrows.1 hrows.2 hL hD hHEIGHT cert hxB
  have err := retained_horizontal_comparison_of_margin q ordinal J k e χ hχ hrows hk
    y h hy hh c' t η μ hc₀ hc' ht₀ htJ hη hsep hμ hε hF
  refine err.trans_eq ?_
  dsimp only [μ,d]
  simp only [comparisonCost,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  field_simp [show (termValue D e : ℝ) ≠ 0 from hd.ne']
  ring

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalContourBoxComparison
