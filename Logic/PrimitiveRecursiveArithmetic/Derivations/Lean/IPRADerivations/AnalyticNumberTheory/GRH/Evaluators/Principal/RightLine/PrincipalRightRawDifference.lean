import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.RightLine.PrincipalRightStripSplitMargin
import IPRADerivations.Analysis.Names.Order.GaussianFastValueCut
import IPRADerivations.Analysis.RationalArithmetic.Directions.GaussianRationalTravelScaling

/-! # Adjacent right-strip samples use the exact original quotient step -/

set_option autoImplicit false
set_option maxHeartbeats 450000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRightRawDifference

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (eval_re_code eval_im_code)
open CountedDiskPrincipalSplitChart (reportSplitStage)
open CountedGridResolutionTerm (resolutionT)
open GaussianCoefficientNameBounds (unit_positive)
open GaussianDominantPairAlgebra (radius_bounded radiusNumerator radiusPoint radius_represents)
open GaussianFastValueCut (distance_difference_same)
open GaussianRationalHorner (canonical_unique evaluate ofGaussian_canonical positive_product qmul represents_congr)
open GaussianRationalMetric (distanceBounded qsub qsub_canonical qsub_represents)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalTravelScaling (inverse_radius)
open GaussianRootAlgebra (equal_of_values re_sub im_sub)
open PrincipalRightStripSplitMargin (activeRightSample strip_evaluator_data)
open PrincipalTaylorSplit (source)
open QuadraticRightBoxGrid (centeredVertex)
open RightGridVertexTranslation (centered_vertex_represents vertexNumerator)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem adjacent_increment (J S H i j : PTm n) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] qsub (centeredVertex J S H (succ i) j) (centeredVertex J S H i j) ≐
      radiusPoint one S := by
  let z := centeredVertex J S H i j
  let w := centeredVertex J S H (succ i) j
  have rep := qsub_represents _ _ _ _ S hS
    (centered_vertex_represents J S H (succ i) j hS) (centered_vertex_represents J S H i j hS)
  have e : Γ ⊢[PRAAx] GaussianRootAlgebra.equal
      (GaussianRootAlgebra.sub (vertexNumerator J S H (succ i) j) (vertexNumerator J S H i j))
      (radiusNumerator one) := by
    apply equal_of_values
    · rw [re_sub]
      simp only [vertexNumerator,radiusNumerator,eval_re_code]
      simp only [ZT.toZ,ZT.ofNat]
      try ipra_simps
      ring
    · rw [im_sub]
      simp only [vertexNumerator,radiusNumerator,eval_im_code]
      simp only [ZT.toZ,ZT.ofNat]
      try ipra_simps
      ring
  exact canonical_unique _ _ _ _ (qsub_canonical w z) (ofGaussian_canonical _ _ hS) hS
    (represents_congr (.eqRefl _) e (.eqRefl _) rep) (radius_represents one S hS)

/-- The original adjacent real step is exactly 1/S, including the
center translation and the fixed rational ordinate. -/
def adjacentQuotient (u v S : PTm n) : PTm n := qmul (radiusPoint S one) (qsub v u)

theorem adjacent_quotient_cancels_increment (J S H i j u v : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] qmul (adjacentQuotient u v S)
      (qsub (centeredVertex J S H (succ i) j) (centeredVertex J S H i j)) ≐ qsub v u := by
  let d := qsub v u
  let x := radiusPoint S one
  let y := radiusPoint one S
  have step := qmul_congr (GaussianRationalPowerAlgebra.qmul_commutative (Γ := Γ) x d)
    (adjacent_increment J S H i j hS)
  exact step.eqTrans ((GaussianReciprocalHorner.qmul_associative d x y).eqTrans
    ((qmul_congr (.eqRefl d) (inverse_radius one S (le_refl one) hS)).eqTrans
      (GaussianReciprocalHorner.qmul_one_right d (qsub_canonical v u))))

/-- At adjacent rational abscissas and the same ordinate, passing from
the two original raw samples to the prescribed polynomial costs exactly
the two value errors times the original inverse real step. -/
theorem raw_adjacent_quotient_error (q J L S H i j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hS : Γ ⊢[PRAAx] le one S) (hleft : Γ ⊢[PRAAx] le (two*S) i)
    (hright : Γ ⊢[PRAAx] le (succ i) (num 4*S))
    (hj : Γ ⊢[PRAAx] le j (two*(S*H))) (hH : Γ ⊢[PRAAx] le H (J+num 8)) :
    let t := reportSplitStage q J L
    let C := source q J (succ t)
    let r := activeRightSample q J L S H i j
    let s := activeRightSample q J L S H (succ i) j
    let u := evaluate C (centeredVertex J S H i j)
    let v := evaluate C (centeredVertex J S H (succ i) j)
    Γ ⊢[PRAAx] distanceBounded (adjacentQuotient r s S) (adjacentQuotient u v S)
      (S*(num 7+num 7)) (num 16*resolutionT q L (J+num 8)) := by
  intro t C r s u v
  let D := num 16*resolutionT q L (J+num 8)
  have hD : Γ ⊢[PRAAx] le one D := positive_product _ _ (Common.one_le_succ (num 15)) (unit_positive _)
  have first := (strip_evaluator_data q J L S H i j hq hL hS hleft
    (le_trans (le_succ_self i) hright) hj hH).andE₁
  have second := (strip_evaluator_data q J L S H (succ i) j hq hL hS
    (le_trans hleft (le_succ_self i)) hright hj hH).andE₁
  exact distance_mul_left_one hD (radius_bounded S one (le_refl one))
    (distance_difference_same s r v u (num 7) (num 7) D hD second first)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRightRawDifference
