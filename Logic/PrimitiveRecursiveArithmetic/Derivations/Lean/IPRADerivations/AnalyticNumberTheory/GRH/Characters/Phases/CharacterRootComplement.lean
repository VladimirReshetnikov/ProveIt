import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.CharacterCyclicRootMultiplication
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.CharacterRootReferenceSeparation
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianBudgets.GaussianRationalRelativeTwoTerm

/-! The actual two complementary samples multiply approximately to one. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CharacterRootComplement

open_ipra
open LeanProofs.IPRA.Analysis
open CharacterRootObservation (rootSample subst_rootSample)
open CharacterRootPhaseCutoffs (phasePrecisionFloor productBudget rootSample_product_nonwrapped_of_order)
open CharacterMachinFullTurnPeriod (full_turn_sample_bound)
open GaussianRationalHorner (qmul)
open GaussianRationalReciprocal (qone)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalDistanceOrder (distance_congr distance_triangle_same)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def complementProductBudget : PTm n := productBudget+(num 3+pw (num 3) (num 8))

theorem complementary_root_product (p h r t : PTm n)
    (hh : Γ ⊢[PRAAx] le one h) (hr : Γ ⊢[PRAAx] le r h)
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor t) p) :
    Γ ⊢[PRAAx] distanceBounded (qmul (rootSample p h r) (rootSample p h (monus h r)))
      qone complementProductBudget (pw two t) := by
  let d := monus h r
  have hd := GaussianMonicResidualRadius.monus_le_left (Γ := Γ) h r
  have he : Γ ⊢[PRAAx] rootSample p h (r+d) ≐ rootSample p h h := by
    ipra_congr (rootSample (var 0) (var 1) (var 2) : PTm 3) with
      [.eqRefl p,.eqRefl h,(eq_add_of_le hr).eqSymm] using [subst_rootSample]
  have product := rootSample_product_nonwrapped_of_order p h r d t hh hr hd hp
  exact distance_triangle_same _ (rootSample p h h) qone _ _ (pw two t)
    (GaussianCoefficientNameBounds.unit_positive t)
    (distance_congr (.eqRefl _) he (.eqRefl _) (.eqRefl _) product)
    (full_turn_sample_bound p h t hh hp)


open GaussianRationalLowerBounds (lower)
open GaussianRationalMetric (qsub qnegative qnormSq subst_qnormSq squaredTolerance)
open GaussianRationalHorner (positive_product)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalSyntheticDivision (qsub_congr)
open RationalIntegerNormalization (normalize subst_normalize)

theorem complement_separation (p h r t B : PTm n)
    (hh : Γ ⊢[PRAAx] le one h) (hr : Γ ⊢[PRAAx] le r h)
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor t) p) (hB : Γ ⊢[PRAAx] le one B)
    (apart : Γ ⊢[PRAAx] lower (qsub (rootSample p h (monus h r)) qone) one B)
    (budget : Γ ⊢[PRAAx] le ((two*B)*complementProductBudget) (pw two t)) :
    Γ ⊢[PRAAx] lower (qsub (rootSample p h r) qone) one ((two*B)*pw (num 3) (num 8)) := by
  let R := rootSample p h r
  let S := rootSample p h (monus h r)
  let M : PTm n := pw (num 3) (num 8)
  let V := (two*B)*(two*B)
  let P := M*M
  have hH : Γ ⊢[PRAAx] le one (two*B) := positive_product _ _ (le_succ_self one) hB
  have hV : Γ ⊢[PRAAx] le one V := positive_product _ _ hH hH
  have hM : Γ ⊢[PRAAx] le one M :=
    GaussianFactorBudget.power_positive _ _ (Common.one_le_succ two)
  have hP : Γ ⊢[PRAAx] le one P := positive_product _ _ hM hM
  have reversed := GaussianRationalDistanceOrder.reversed_difference (Γ := Γ) S qone
  have ns : Γ ⊢[PRAAx] qnormSq (qnegative (qsub S qone)) ≐ qnormSq (qsub qone S) := by
    ipra_congr (qnormSq (var 0) : PTm 1) with [reversed] using [subst_qnormSq]
  have apartRev : Γ ⊢[PRAAx] lower (qsub qone S) one B :=
    RationalArgmin.rationalLE_congr (.eqRefl _)
      ((GaussianRationalRelativeTwoTerm.norm_negative (qsub S qone)).eqSymm.eqTrans ns) apart
  have productMargin := CharacterRootReferenceSeparation.lower_after_reference_error
    (qmul R S) qone S _ _ _ (GaussianCoefficientNameBounds.unit_positive t) hB
    apartRev (complementary_root_product p h r t hh hr hp) budget
  have factor : Γ ⊢[PRAAx] qsub (qmul R S) S ≐ qmul (qsub R qone) S :=
    (qsub_congr (qmul_commutative R S)
      (GaussianReciprocalHorner.qmul_one_right S (CharacterRootObservation.rootSample_canonical _ _ _)).eqSymm).eqTrans
      ((GaussianRationalRoundedPower.multiplication_difference S R qone).eqTrans
        (qmul_commutative S (qsub R qone)))
  have prod := GaussianRationalLowerBounds.lower_congr factor (.eqRefl _) (.eqRefl _) productMargin
  have upper := CharacterRootWrappedProduct.root_sample_bounded p h (monus h r) hh
    (GaussianMonicResidualRadius.monus_le_left h r)
  have cap : Γ ⊢[PRAAx] RationalArgmin.rationalLE (qnormSq S) (normalize (ZT.ofNat P) one) := by
    apply RationalArgmin.rationalLE_congr (.eqRefl _) ?_ upper
    unfold squaredTolerance P
    ipra_congr (normalize (ZT.ofNat (var 0)) (var 1) : PTm 2) with
      [.eqRefl _,one_mul one] using [subst_normalize,ZT.subst,ZT.ofNat]
  have margin := GaussianEulerFactorMargin.margin_of_product (qsub R qone) S (one*one) V P one
    hV hP (le_refl one) prod cap
  apply RationalArgmin.rationalLE_congr ?_ (.eqRefl _) margin
  unfold squaredTolerance V P
  ipra_congr (normalize (ZT.ofNat (var 0)) (var 1) : PTm 2) with
    [Common.mul_one_right _,by ipra_ring] using [subst_normalize,ZT.subst,ZT.ofNat]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CharacterRootComplement
