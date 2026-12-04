import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Nonprincipal.Taylor.NonprincipalExponentGridFormula
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.RightLine.PrincipalRightGridCompleteness

/-!
# Standard-model existence of nonprincipal mesh certificates

An explicit analytic margin supplies every comparison of the literal
exponent-based polynomial. For a fixed nonvanishing box, compactness
supplies such a margin at some denominator.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.NonprincipalRightGridCompleteness

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms)
open DirichletCharacter Polynomial
open StandardGaussianFiniteFolds (eval_numeral)
open PrincipalRightBoxGrid (denominator first meshBase vertex)
open PrincipalApproximantBounds (derivativeCap)
open PrincipalRightGridFormula (denominatorT samplingPrecisionT read_denominatorT read_samplingPrecisionT)
open PrincipalRightRationalGrid (samplingPrecision sampling_payment)
open PrincipalRightGridCompleteness (vertex_in_box exists_resolution_of_zero_free)
open NonprincipalExponentRightBox (GridCertified vertexGuard_iff LFunction_box_margin)
open NonprincipalExponentCoefficient (TableMatches)
open NonprincipalExponentTaylorTable (computedApproximant computedApproximant_error)
open NonprincipalExponentGridFormula (gridFormula holds_gridFormula_iff)
open ComplexQuarticBoxCover (InBox)
open QuarticTaylorApproximation (mem_inner_disk_of_rectangle)
open QuadraticRightBoxGrid (re_box_lower)

variable {n : ℕ}

/-- A margin of twice the target precision suffices for every rational test. -/
theorem gridCertified_of_margin (C q h J L H D : PTm n) (e : Fin n → ℕ)
    [NeZero (termValue q e)] (χ : DirichletCharacter ℂ (termValue q e)) (hχ : χ ≠ 1)
    (hh : 0 < termValue h e) (hrows : TableMatches C q h e χ)
    (hL : 0 < termValue L e) (hD : 0 < termValue D e) (hHJ : termValue H e ≤ termValue J e+8)
    (hmargin : ∀ z, InBox (termValue L e) (termValue H e) z →
      2/(termValue D e : ℝ) ≤ ‖χ.LFunction z‖) : GridCertified C q h J L H D e := by
  let Q := termValue q e
  let L' := termValue L e
  let H' := termValue H e
  let D' := termValue D e
  let J' := termValue J e
  let S := denominator Q L' H' D'
  let k := samplingPrecisionT D
  let P := computedApproximant C q h J k e
  have hQ : 0 < Q := Nat.pos_of_ne_zero (NeZero.ne Q)
  have hS : 0 < S := by unfold S denominator meshBase derivativeCap; positivity
  change ∀ i : Fin (4*S+1), ∀ j : Fin (2*H'*S+1), first Q L' H' D' ≤ i.val → _
  intro i j hi
  have hw := vertex_in_box Q L' H' D' hQ hL hD hi (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ j.isLt)
  let w := vertex S H' i.val j.val
  have hheight : |w.im| ≤ (J' : ℝ)+8 := hw.2.2.trans (by exact_mod_cast hHJ)
  have he : ‖P.eval w-χ.LFunction w‖ ≤ 1/(4*(D' : ℝ)) := by
    refine (computedApproximant_error C q h J k e χ hχ hh hrows
      (mem_inner_disk_of_rectangle J' (re_box_lower hw) hw.2.1 hheight)).trans ?_
    rw [show termValue k e = samplingPrecision D' from read_samplingPrecisionT D e]
    exact sampling_payment D' hD
  have hm := hmargin w hw
  have hn := norm_sub_norm_le (χ.LFunction w) (P.eval w)
  rw [norm_sub_rev] at hn
  have hpay : 1/(D' : ℝ) ≤ ‖P.eval w‖ := by
    have h' : (0 : ℝ) ≤ 1/(D' : ℝ) := by positivity
    have hscale : (2 : ℝ)/D' - 1/(4*(D' : ℝ)) ≥ 1/(D' : ℝ) := by
      rw [show (2 : ℝ)/D' - 1/(4*(D' : ℝ)) = (7/4)*(1/(D' : ℝ)) by ring]
      linarith only [h']
    linarith only [hscale,he,hm,hn]
  have hS' : 0 < termValue (denominatorT q L H D) e := by rw [read_denominatorT]; exact hS
  apply (vertexGuard_iff C q h J k D (denominatorT q L H D) H (num i.val) (num j.val) e hD hS').2
  simpa only [P,w,S,Q,L',H',D',eval_numeral,read_denominatorT] using hpay

/-- On a fixed closed box a passing rational certificate exists exactly
when this character's analytic function has no zero on that box. -/
theorem exists_gridFormula_iff_zero_free (C q h J L H : PTm n) (e : Fin n → ℕ)
    [NeZero (termValue q e)] (χ : DirichletCharacter ℂ (termValue q e)) (hχ : χ ≠ 1)
    (hh : 0 < termValue h e) (hrows : TableMatches C q h e χ)
    (hL : 0 < termValue L e) (hHJ : termValue H e ≤ termValue J e+8) :
    (∃ D : ℕ, 0 < D ∧ naturalTerms.Holds (gridFormula C q h J L H (num D)) e) ↔
      ∀ z, InBox (termValue L e) (termValue H e) z → χ.LFunction z ≠ 0 := by
  have hQ : 0 < termValue q e := Nat.pos_of_ne_zero (NeZero.ne _)
  constructor
  · rintro ⟨D,hD,hc⟩ z hz hzero
    have hD' : 0 < termValue (num D : PTm n) e := by rwa [eval_numeral]
    have hg := (holds_gridFormula_iff C q h J L H (num D) e hQ hL hD').1 hc
    have hm := LFunction_box_margin C q h J L H (num D) e χ hχ hh hrows hL hD' hHJ hg hz
    rw [hzero,norm_zero] at hm
    have hD'' : (0 : ℝ) < termValue (num D : PTm n) e := Nat.cast_pos.2 hD'
    exact (not_le_of_gt (by positivity : (0 : ℝ) < 1/(2*(termValue (num D : PTm n) e : ℝ)))) hm
  · intro hzeroFree
    obtain ⟨D,hD,hm⟩ := exists_resolution_of_zero_free (termValue L e) (termValue H e) hL
      χ.LFunction (differentiable_LFunction hχ).continuous hzeroFree
    have hD' : 0 < termValue (num D : PTm n) e := by rwa [eval_numeral]
    refine ⟨D,hD,(holds_gridFormula_iff C q h J L H (num D) e hQ hL hD').2 ?_⟩
    refine gridCertified_of_margin C q h J L H (num D) e χ hχ hh hrows hL hD' hHJ ?_
    simpa only [eval_numeral] using hm

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.NonprincipalRightGridCompleteness
