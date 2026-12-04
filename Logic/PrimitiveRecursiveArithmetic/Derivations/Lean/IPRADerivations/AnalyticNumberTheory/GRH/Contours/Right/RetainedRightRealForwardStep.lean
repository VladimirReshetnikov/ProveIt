import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.RetainedReportVertexAgreement

/-! # A real step on the refined right report mesh -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRightRealForwardStep

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (add scale eval_re_code eval_im_code)
open GaussianDominantPairAlgebra (radiusNumerator radiusPoint radius_represents)
open GaussianRationalHorner (canonical canonical_pair canonical_unique positive_product qadd qadd_canonical
  qadd_represents represents represents_congr represents_rescale ofGaussian_canonical)
open GaussianRationalMetric (bounded qsub)
open GaussianRationalSyntheticDivision (qadd_sub_cancel qsub_congr rescale_to)
open GaussianRootAlgebra (equal equal_of_values re_add im_add re_scale im_scale)
open QuadraticRightBoxGrid (centeredVertex)
open RationalNormalForm (normalize_well_formed)
open RetainedReportVertexAgreement (equivalent_inner_radius)
open RetainedTaylorDegreeBudget (innerNumerator)
open RightGridVertexTranslation (centered_vertex_inner_disk centered_vertex_represents vertexNumerator)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Refining the right mesh by D and advancing its abscissa by S gives
the real increment 1/D and stays inside the original Taylor disk. -/
theorem real_forward_step (J S H j D : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hD : Γ ⊢[PRAAx] le one D)
    (hj : Γ ⊢[PRAAx] le j (two*(S*H))) (hH : Γ ⊢[PRAAx] le H (J+num 8)) :
    let z := centeredVertex J S H (two*S) j
    let T := S*D
    let w := centeredVertex J T H (two*T+S) (j*D)
    Γ ⊢[PRAAx] (canonical w ⋏ bounded w (innerNumerator J) (num 128)) ⋏
      qsub w z ≐ radiusPoint one D := by
  intro z T w
  let i := two*T+S
  let r := radiusPoint one D
  let A := vertexNumerator J S H (two*S) j
  let B := vertexNumerator J T H i (j*D)
  let E := radiusNumerator (one : PTm n)
  have hT : Γ ⊢[PRAAx] le one T := positive_product S D hS hD
  have hST : Γ ⊢[PRAAx] le S T :=
    le_congr (one_mul S) (mul_comm D S) (mul_le_mul_right S hD)
  have hl : Γ ⊢[PRAAx] le T (num 32*i) := by
    dsimp only [i]
    ipra_le 63*sl (zero_le T) + 32*sl (zero_le S)
  have hr : Γ ⊢[PRAAx] le i (num 4*T) := by
    dsimp only [i]
    ipra_le sl hST + sl (zero_le T)
  have hj' : Γ ⊢[PRAAx] le (j*D) (two*(H*T)) :=
    le_congr (.eqRefl _) (by dsimp only [T]; ipra_ring) (mul_le_mul_right D hj)
  have cw : Γ ⊢[PRAAx] canonical w :=
    canonical_pair _ _ (normalize_well_formed _ _ hT) (normalize_well_formed _ _ hT)
  have hw : Γ ⊢[PRAAx] bounded w (innerNumerator J) (num 128) :=
    equivalent_inner_radius J w (centered_vertex_inner_disk J T H i (j*D) hT hl hr hj' hH)
  have az : Γ ⊢[PRAAx] represents z (scale D A) T :=
    represents_rescale z A S D (centered_vertex_represents J S H (two*S) j hS)
  have ar : Γ ⊢[PRAAx] represents r (scale S E) T :=
    rescale_to r E D S T (radius_represents one D hD) (mul_comm D S)
  have en : Γ ⊢[PRAAx] equal (add (scale D A) (scale S E)) B := by
    apply equal_of_values
    · rw [re_add,re_scale,re_scale]
      dsimp only [A,B,E,vertexNumerator,radiusNumerator,i,T]
      rw [eval_re_code,eval_re_code,eval_re_code]
      simp only [ZT.toZ,ZT.ofNat]
      ipra_simps
      ring
    · rw [im_add,im_scale,im_scale]
      dsimp only [A,B,E,vertexNumerator,radiusNumerator,T]
      rw [eval_im_code,eval_im_code,eval_im_code]
      simp only [ZT.toZ,ZT.ofNat]
      ipra_simps
      ring
  have moved : Γ ⊢[PRAAx] qadd z r ≐ w :=
    canonical_unique _ _ B T (qadd_canonical z r) cw hT
      (represents_congr (.eqRefl _) en (.eqRefl _) (qadd_represents _ _ _ _ _ hT az ar))
      (centered_vertex_represents J T H i (j*D) hT)
  exact .andI (.andI cw hw)
    ((qsub_congr moved.eqSymm (.eqRefl z)).eqTrans (qadd_sub_cancel z r (ofGaussian_canonical E D hD)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRightRealForwardStep
