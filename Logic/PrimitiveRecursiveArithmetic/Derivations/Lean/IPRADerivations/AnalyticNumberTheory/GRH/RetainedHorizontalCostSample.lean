import IPRADerivations.AnalyticNumberTheory.GRH.RetainedSelectedMeshSchedule
import IPRADerivations.AnalyticNumberTheory.GRH.RetainedHorizontalContourFoldReading
import IPRADerivations.AnalyticNumberTheory.GRH.StandardGaussianDistance
import IPRADerivations.AnalyticNumberTheory.GRH.StandardGaussianCoefficientError
import IPRADerivations.Foundations.BoundedSyntax
import IPRADerivations.Core.SearchParameters

/-!
# A rounded certificate for the exact horizontal pole cost

Each sampled pole uses the Euclidean norm and the report's rational truncation
radius. The squared norm comparison allows the upper rounding to be computed
by a bounded search over natural numerators.
-/

set_option autoImplicit false
set_option maxHeartbeats 420000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalCostSample

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BoundedSyntax
  (BFm formula bit bit_subst formula_subst bounded_reflection)
open LeanProofs.IPRA.Search.Finite (mu applyBody search_found)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms naturalTerms_sound)
open GaussianRationalL1 (rawDen rawGaussian raw_den_positive raw_represents subst_rawDen subst_rawGaussian)
open GaussianRationalLowerBounds (lower lower_from_representation)
open GaussianRationalMetric (qsub)
open ComplexLogarithmRemainder (normSq subst_normSq)
open OneSidedPoleAverage (truncatedPole)
open OneSidedHorizontalMesh (height horizontalDivisions)
open OneSidedLeftMesh (safetyRadius)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open RetainedSelectedMeshSchedule (reportHeightDivisions safetyDenominator read_report_divisions)
open RetainedHorizontalContourGeometry (centered)
open RetainedHorizontalContourFoldReading (read_centered_point)
open RetainedHorizontalContourKernelReading (horizontalPoint)
open RetainedRectangleRootSelection (physicalRoot)
open QuarticTaylorApproximation (anchor)
open StandardArithmetic (holds_le eval_mul eval_add eval_zero eval_succ)
open StandardGaussianFiniteFolds (eval_numeral)
open StandardGaussian (readGaussian)
open StandardGaussianCoefficientError (read_qsub)
open StandardGaussianDistance (lower_sound)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def upperSyntax (u G W q : PTm n) : BFm n :=
  let D := rawDen q
  .or (.le (W*G) u) (.le (W*W*(D*D)) (u*u*normSq (rawGaussian q)))

/-- The sample numerator `u` pays either the truncation cap or the inverse
of the exact Euclidean norm of a centered difference. -/
def upper (u G W q : PTm n) : Fm PTm n :=
  le (W*G) u ⋎ le (W*W*(rawDen q*rawDen q)) (u*u*normSq (rawGaussian q))

private def upperTemplate : BFm 4 := upperSyntax (var 0) (var 1) (var 2) (var 3)

private def costBit (u G W q : PTm n) : PTm n := bit upperTemplate ![u,G,W,q]

private theorem upper_reflection (u G W q : PTm n) :
    Γ ⊢[PRAAx] Fm.iff (costBit u G W q ≐ one) (upper u G W q) := by
  have h := bounded_reflection (Γ := Γ) upperTemplate ![u,G,W,q]
  rw [← formula_subst] at h
  have a₁ : (![u,G,W,q] : Fin 4 → PTm n) 1 = G := rfl
  have a₂ : (![u,G,W,q] : Fin 4 → PTm n) 2 = W := rfl
  have a₃ : (![u,G,W,q] : Fin 4 → PTm n) 3 = q := rfl
  simpa only [costBit,upperTemplate,upperSyntax,upper,BFm.subst,BFm.le,formula,PTm.subst_mul,
    subst_rawDen,subst_rawGaussian,subst_normSq,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_succ,PTm.subst_monus,ConciseIPRA.PTm.subst_zero,a₁,a₂,a₃,le] using h

private def searchBody : PTm 4 := monus one (costBit (var 0) (var 1) (var 2) (var 3))

private theorem body_at (u G W q : PTm n) :
    applyBody searchBody u ![G,W,q] = monus one (costBit u G W q) := by
  simp only [applyBody,searchBody,costBit,PTm.subst_monus,one,ConciseIPRA.PTm.subst_succ,
    ConciseIPRA.PTm.subst_zero,bit_subst]
  congr
  funext j
  fin_cases j <;> rfl

private theorem body_zero (u G W q : PTm n) (h : Γ ⊢[PRAAx] upper u G W q) :
    Γ ⊢[PRAAx] applyBody searchBody u ![G,W,q] ≐ zero := by
  rw [body_at]
  exact (congrMonus (.eqRefl _) ((upper_reflection u G W q).iffMpr h)).eqTrans (monus_self one)

private theorem upper_of_body_zero (u G W q : PTm n)
    (h : Γ ⊢[PRAAx] applyBody searchBody u ![G,W,q] ≐ zero) :
    Γ ⊢[PRAAx] upper u G W q := by
  rw [body_at] at h
  refine .orE (LeanProofs.IPRA.Foundations.BoundedSyntax.bit_cases upperTemplate ![u,G,W,q]) ?_
    ((upper_reflection u G W q).wk.iffMp Prf.hyp0)
  have e : (costBit u G W q ≐ zero) :: Γ ⊢[PRAAx] monus one (costBit u G W q) ≐ one :=
    (congrMonus (.eqRefl _) Prf.hyp0).eqTrans (monus_zero one)
  exact succ_ne_zero' _ (e.eqSymm.eqTrans h.wk)

/-- The first certified upper numerator at precision denominator `W`. -/
def roundedNumerator (W G q : PTm n) : PTm n :=
  mu searchBody (succ (W*G)) ![G,W,q]

theorem rounded_numerator_spec (W G q : PTm n) :
    Γ ⊢[PRAAx] upper (roundedNumerator W G q) G W q ⋏ le (roundedNumerator W G q) (W*G) := by
  have cap : Γ ⊢[PRAAx] upper (W*G) G W q := .orI₁ (le_refl _)
  have found := search_found (body_zero (W*G) G W q cap) (le_refl (succ (W*G)))
  exact .andI (upper_of_body_zero (roundedNumerator W G q) G W q found.andE₂.andE₁)
    found.andE₂.andE₂

/-- Reading any accepted numerator bounds the original truncated pole,
at the same truncation radius and in the same Euclidean norm. -/
theorem upper_sound (u G W q : PTm n) (e : Fin n → ℕ)
    (hG : 0 < termValue G e) (hW : 0 < termValue W e)
    (h : naturalTerms.Holds (upper u G W q) e) :
    (max ‖readGaussian q e‖ (1/(termValue G e : ℝ)))⁻¹ ≤
      (termValue u e : ℝ)/termValue W e := by
  let D := rawDen q
  let z := rawGaussian q
  let C := le (W*W*(D*D)) (u*u*normSq z)
  have hg : (0 : ℝ) < termValue G e := Nat.cast_pos.mpr hG
  have hw : (0 : ℝ) < termValue W e := Nat.cast_pos.mpr hW
  have heta : (0 : ℝ) < 1/termValue G e := by positivity
  change naturalTerms.Holds (le (W*G) u) e ∨ naturalTerms.Holds C e at h
  rcases h with cap | hc
  · have hn := (holds_le _ _ e).1 cap
    rw [eval_mul] at hn
    have paid : (termValue G e : ℝ) ≤ (termValue u e : ℝ)/termValue W e := by
      apply (le_div_iff₀ hw).2
      rw [_root_.mul_comm]
      exact_mod_cast hn
    calc
      _ ≤ (1/(termValue G e : ℝ))⁻¹ := inv_anti₀ heta (le_max_right _ _)
      _ = termValue G e := by simp
      _ ≤ _ := paid
  · have hd : 0 < termValue D e := (holds_le one D e).1
      (naturalTerms_sound (raw_den_positive (Γ := []) q) e (by simp))
    have hn := (holds_le _ _ e).1 hc
    simp only [eval_mul] at hn
    have hu : 0 < termValue u e := by
      by_contra hz
      simp only [Nat.eq_zero_of_not_pos hz, Nat.zero_mul] at hn
      exact (Nat.not_lt_zero _) ((Nat.mul_pos (Nat.mul_pos hW hW) (Nat.mul_pos hd hd)).trans_le hn)
    let Δ := [C, le one u]
    have valid : ∀ φ ∈ Δ, naturalTerms.Holds φ e := by
      intro φ hφ
      simp only [Δ,List.mem_cons,List.not_mem_nil,or_false] at hφ
      rcases hφ with rfl | rfl
      · exact hc
      · exact (holds_le one u e).2 hu
    have fromSq : Δ ⊢[PRAAx] lower q W u :=
      lower_from_representation q z D W u (raw_den_positive q) .hyp1 (raw_represents q) .hyp0
    have lowerNorm := lower_sound e valid (.hyp1 : Δ ⊢[PRAAx] le one u) fromSq
    have hu' : (0 : ℝ) < termValue u e := Nat.cast_pos.mpr hu
    have hp : (0 : ℝ) < (termValue W e : ℝ)/termValue u e := div_pos hw hu'
    calc
      _ ≤ ((termValue W e : ℝ)/termValue u e)⁻¹ := inv_anti₀ hp (lowerNorm.trans (le_max_left _ _))
      _ = _ := inv_div _ _

/-- The literal computed sample is an upper rounding of the original pole
cost. Translating both point and root by the real anchor has no effect on it. -/
theorem rounded_pole_sound (W G point r : PTm n) (e : Fin n → ℕ)
    (hG : 0 < termValue G e) (hW : 0 < termValue W e) :
    truncatedPole (readGaussian r e) (1/(termValue G e : ℝ)) (readGaussian point e) ≤
      (termValue (roundedNumerator W G (qsub point r)) e : ℝ)/termValue W e := by
  have h := upper_sound (roundedNumerator W G (qsub point r)) G W (qsub point r) e hG hW
    (naturalTerms_sound (Γ := []) (rounded_numerator_spec W G (qsub point r)).andE₁ e (by simp))
  simpa only [truncatedPole,read_qsub] using h

private theorem rounded_numerator_le (W G q u : PTm n) (h : Γ ⊢[PRAAx] upper u G W q) :
    Γ ⊢[PRAAx] le (roundedNumerator W G q) u := by
  refine .orE (lt_or_le u (succ (W*G))) ?_ ?_
  · exact (search_found (body_zero u G W q h.wk) Prf.hyp0).andE₂.andE₂
  · exact le_trans (rounded_numerator_spec W G q).andE₂
      (le_trans (le_succ_self _) Prf.hyp0)

private theorem upper_complete (u G W q : PTm n) (e : Fin n → ℕ)
    (hG : 0 < termValue G e) (hW : 0 < termValue W e)
    (h : (max ‖readGaussian q e‖ (1/(termValue G e : ℝ)))⁻¹ ≤
      (termValue u e : ℝ)/termValue W e) :
    naturalTerms.Holds (upper u G W q) e := by
  let D := rawDen q
  let z := rawGaussian q
  let C := le (W*W*(D*D)) (u*u*normSq z)
  have hg : (0 : ℝ) < termValue G e := Nat.cast_pos.mpr hG
  have hw : (0 : ℝ) < termValue W e := Nat.cast_pos.mpr hW
  have heta : (0 : ℝ) < 1/termValue G e := by positivity
  change naturalTerms.Holds (le (W*G) u) e ∨ naturalTerms.Holds C e
  by_cases hc : ‖readGaussian q e‖ ≤ 1/(termValue G e : ℝ)
  · left
    have cap : (termValue G e : ℝ) ≤ (termValue u e : ℝ)/termValue W e := by
      rw [max_eq_right hc, one_div, inv_inv] at h
      exact h
    have paid := (le_div_iff₀ hw).1 cap
    apply (holds_le _ _ e).2
    rw [eval_mul, Nat.mul_comm]
    exact_mod_cast paid
  · right
    have hnorm : 0 < ‖readGaussian q e‖ := heta.trans (lt_of_not_ge hc)
    rw [max_eq_left (le_of_not_ge hc)] at h
    have hu : 0 < termValue u e := by
      by_contra hz
      simp only [Nat.eq_zero_of_not_pos hz, Nat.cast_zero, zero_div] at h
      exact (not_le_of_gt (inv_pos.mpr hnorm)) h
    have hu' : (0 : ℝ) < termValue u e := Nat.cast_pos.mpr hu
    have scaled := mul_le_mul_of_nonneg_left ((le_div_iff₀ hw).1 h) hnorm.le
    rw [← _root_.mul_assoc, mul_inv_cancel₀ hnorm.ne', _root_.one_mul] at scaled
    have bound := StandardGaussianDistance.lower_complete q W u e hu ((div_le_iff₀ hu').2 scaled)
    let Δ := [lower q W u, le one u]
    have valid : ∀ φ ∈ Δ, naturalTerms.Holds φ e := by
      intro φ hφ
      simp only [Δ,List.mem_cons,List.not_mem_nil,or_false] at hφ
      rcases hφ with rfl | rfl
      · exact bound
      · exact (holds_le one u e).2 hu
    exact naturalTerms_sound
      (GaussianRationalLowerBounds.lower_to_cleared q z D W u (raw_den_positive q) .hyp1
        (raw_represents q) .hyp0) e valid

/-- The rounding error for one exact pole sample is less than `1/W`. -/
theorem rounded_cost_error (W G q : PTm n) (e : Fin n → ℕ)
    (hG : 0 < termValue G e) (hW : 0 < termValue W e) :
    let cost := (max ‖readGaussian q e‖ (1/(termValue G e : ℝ)))⁻¹
    let rounded := (termValue (roundedNumerator W G q) e : ℝ)/termValue W e
    cost ≤ rounded ∧ rounded < cost + 1/termValue W e := by
  intro cost rounded
  have low := upper_sound (roundedNumerator W G q) G W q e hG hW
    (naturalTerms_sound (Γ := []) (rounded_numerator_spec W G q).andE₁ e (by simp))
  refine ⟨low,?_⟩
  let w : ℝ := termValue W e
  have hw : 0 < w := Nat.cast_pos.mpr hW
  have hcost : 0 ≤ cost := inv_nonneg.mpr ((norm_nonneg _).trans (le_max_left _ _))
  let limit := Nat.ceil (cost*w)
  let u : PTm n := num limit
  have eu : termValue u e = limit := eval_numeral _ _
  have up : naturalTerms.Holds (upper u G W q) e := upper_complete u G W q e hG hW (by
    apply (le_div_iff₀ hw).2
    rw [eu]
    exact Nat.le_ceil _)
  have le_limit := (holds_le (roundedNumerator W G q) u e).1
    (naturalTerms_sound (Γ := [upper u G W q]) (rounded_numerator_le W G q u Prf.hyp0) e (by simpa using up))
  have strict := Nat.ceil_lt_add_one (mul_nonneg hcost hw.le)
  change (limit : ℝ) < cost*w+1 at strict
  change (termValue (roundedNumerator W G q) e : ℝ)/w < cost+1/w
  apply (div_lt_iff₀ hw).2
  have cancel : (cost+1/w)*w = cost*w+1 := by field_simp [hw.ne']
  rw [cancel]
  have le_cast : (termValue (roundedNumerator W G q) e : ℝ) ≤ limit := by
    exact_mod_cast (show termValue (roundedNumerator W G q) e ≤ limit from eu ▸ le_limit)
  exact le_cast.trans_lt strict

/-- Auxiliary left-endpoint quadrature for the report cost at the original
selected height. `Q` refines the cost computation in the real coordinate.
The candidate index still belongs to the original `reportHeightDivisions R`. -/
def reportPoint (J R b Q i : PTm n) (top : Bool) : PTm n :=
  let M := reportHeightDivisions R
  let S := num 4*Q*M
  let U := num 4*Q*(J*M+b)
  centered J ((Q+num 7*i)*M) S (if top then U else zero) (if top then zero else U)

private theorem report_divisions_positive (R : PTm n) (e : Fin n → ℕ) :
    0 < termValue (reportHeightDivisions R) e := by
  rw [(read_report_divisions R zero zero zero e).2.1]
  unfold horizontalDivisions
  positivity

private theorem safety_denominator_positive (R : PTm n) (e : Fin n → ℕ) :
    0 < termValue (safetyDenominator R) e := by
  rw [safetyDenominator,eval_mul,eval_numeral,eval_succ]
  exact Nat.mul_pos (by decide) (Nat.succ_pos _)

/-- Exact geometric reading of the two original height-selection rows. -/
theorem read_report_point (J R b Q i : PTm n) (top : Bool) (e : Fin n → ℕ)
    (hQ : 0 < termValue Q e) :
    let M := termValue (reportHeightDivisions R) e
    let T := height (termValue J e) M (termValue b e)
    let x := 1/4+(7*(termValue i e : ℝ))/(4*termValue Q e)
    readGaussian (reportPoint J R b Q i top) e =
      (⟨x,if top then T else -T⟩ : ℂ)-(anchor (termValue J e) : ℂ) := by
  let M := reportHeightDivisions R
  let S := num 4*Q*M
  let U := num 4*Q*(J*M+b)
  let x := 1/4+(7*(termValue i e : ℝ))/(4*termValue Q e)
  let T := height (termValue J e) (termValue M e) (termValue b e)
  have hM := report_divisions_positive R e
  have hMr : (0 : ℝ) < termValue M e := Nat.cast_pos.mpr hM
  have hQr : (0 : ℝ) < termValue Q e := Nat.cast_pos.mpr hQ
  have hS : 0 < termValue S e := by
    dsimp only [S]
    simp only [eval_mul,eval_numeral]
    exact Nat.mul_pos (Nat.mul_pos (by decide) hQ) hM
  have re_eq : (termValue ((Q+num 7*i)*M) e : ℝ)/termValue S e = x := by
    simp only [S,x,eval_add,eval_mul,eval_numeral,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    field_simp [hQr.ne',hMr.ne']
  have im_eq : (termValue U e : ℝ)/termValue S e = T := by
    simp only [U,S,T,height,eval_add,eval_mul,eval_numeral,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    field_simp [hQr.ne',hMr.ne']
  change readGaussian (centered J ((Q+num 7*i)*M) S (if top then U else zero)
      (if top then zero else U)) e =
    (⟨x,if top then T else -T⟩ : ℂ)-(anchor (termValue J e) : ℂ)
  rw [read_centered_point _ _ _ _ _ e hS]
  congr 1
  apply Complex.ext
  · exact re_eq
  · cases top <;>
      simp only [Bool.false_eq_true,if_false,if_true,horizontalPoint,ComplexQuarticTableReading.imaginaryArgument,eval_zero,Nat.cast_zero,zero_sub,sub_zero,neg_div,im_eq]

/-- Certified sample upper cost and rounding error at the unchanged report safety radius. -/
theorem report_sample_error (J R b Q i W r : PTm n) (top : Bool) (e : Fin n → ℕ)
    (hQ : 0 < termValue Q e) (hW : 0 < termValue W e) :
    let G := safetyDenominator R
    let T := height (termValue J e) (horizontalDivisions (termValue (length R) e)) (termValue b e)
    let x := 1/4+(7*(termValue i e : ℝ))/(4*termValue Q e)
    let cost := truncatedPole (physicalRoot r J e) (safetyRadius (termValue (length R) e))
      ⟨x,if top then T else -T⟩
    let rounded := (termValue (roundedNumerator W G (qsub (reportPoint J R b Q i top) r)) e : ℝ)/termValue W e
    cost ≤ rounded ∧ rounded < cost+1/termValue W e := by
  intro G T x cost rounded
  have h := rounded_cost_error W G (qsub (reportPoint J R b Q i top) r) e
    (safety_denominator_positive R e) hW
  have ep : readGaussian (reportPoint J R b Q i top) e =
      (⟨x,if top then T else -T⟩ : ℂ)-(anchor (termValue J e) : ℂ) := by
    simpa only [x,T,(read_report_divisions R zero zero zero e).2.1] using read_report_point J R b Q i top e hQ
  have diff : readGaussian (reportPoint J R b Q i top) e - readGaussian r e =
      (⟨x,if top then T else -T⟩ : ℂ) - physicalRoot r J e := by
    rw [ep,physicalRoot]
    abel
  simpa only [cost,rounded,G,truncatedPole,read_qsub,diff,(read_report_divisions R zero zero zero e).2.2] using h

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalCostSample
