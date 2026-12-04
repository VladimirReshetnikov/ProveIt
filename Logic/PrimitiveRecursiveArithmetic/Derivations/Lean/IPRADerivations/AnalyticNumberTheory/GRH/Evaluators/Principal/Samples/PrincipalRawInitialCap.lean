import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Samples.PrincipalMeanFreePrefix
import IPRADerivations.Analysis.FiniteOperations.FiniteSums.GaussianUniformFiniteSumBound

/-! An integer upper bound for the initial finite principal prefix at
the same weight and phase clocks used by the later increments. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRawInitialCap

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexQuarticVariation (weight weight_bound weightedPhase)
open CorrectedCharacterScheduledTail (tableData subst_tableData body_at)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono bounded_radius_mono_one)
open GaussianDominantPairAlgebra (radius_bounded radiusPoint)
open GaussianRationalCoefficientScaling (qmul_add)
open GaussianRationalHorner (qmul qadd)
open GaussianRationalMetric (bounded)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalPowerDifference (bounded_sum_one)
open GaussianRationalReciprocal (bounded_product_one bound_congr)
open GaussianRationalSyntheticDivision (qadd_congr)
open GaussianUniformFiniteSumBound (summandsBounded uniform_sum_bound)
open PrincipalMeanFreePrefix (regularizingFactor)
open PrincipalTaylorCommonHead (unitSample unitTable unit_table_at subst_unitTable)
open PrincipalTaylorCommonRowError (rawHead)
open PrincipalTaylorPoleCorrection (mean_bounded mean boundaryValue)
open PrincipalTaylorSharedObservation (rawCorrected)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem weighted_bound (K p a b tpos tneg den N : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le one den) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] bounded (weightedPhase K p a b tpos tneg den N) two one := by
  have h1 : Γ ⊢[PRAAx] bounded (weight K a b N) one one :=
    bounded_radius_mono _ _ _ _ _ (unit_positive K) (le_refl one)
      (le_congr (Common.mul_one_right _).eqSymm (one_mul _).eqSymm (rw_le K a b N)) (weight_bound _ _ _ _)
  have hp' : Γ ⊢[PRAAx] le two (unit p) :=
    le_congr (Common.pw_one two) (.eqRefl _) (pw_le_pw_exp Common.one_le_two hp)
  have f := ComplexPhaseMagnitude.sample_bound p N tpos tneg den (.andI hN hd)
  have h2 : Γ ⊢[PRAAx] bounded (ComplexPhase.sample p N tpos tneg den) two one :=
    bounded_radius_mono _ _ _ _ _ (unit_positive p) (le_refl one)
      (le_congr (Common.mul_one_right _).eqSymm (by ipra_ring)
        (add_le_add_left (unit p) hp')) f
  exact bound_congr (.eqRefl _) (one_mul _) (.eqRefl _) (bounded_product_one h1 h2)

private theorem row_bound (q K p a b tpos tneg den i : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hp : Γ ⊢[PRAAx] le one p) (hd : Γ ⊢[PRAAx] le one den) :
    Γ ⊢[PRAAx] bounded
      (inst2 CorrectedCharacterWeightedTail.body i (tableData (unitTable q) q K p a b tpos tneg den)) two one := by
  let N := succ i
  have e := (body_at (unitTable q) q K p a b tpos tneg den i).eqTrans
    (GaussianRationalSyntheticDivision.qmul_congr (unit_table_at q N (Common.pos_of_one_le hq)) (.eqRefl _))
  have h1 : Γ ⊢[PRAAx] bounded (unitSample q N) one one :=
    bounded_radius_mono_one (Common.eqb_le_one _ _) (radius_bounded _ _ (le_refl one))
  exact bound_congr e.eqSymm (one_mul _) (.eqRefl _)
    (bounded_product_one h1 (weighted_bound K p a b tpos tneg den N (Common.one_le_succ _) hd hp))

theorem head_bound (H q K p a b tpos tneg den : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hp : Γ ⊢[PRAAx] le one p) (hd : Γ ⊢[PRAAx] le one den) :
    Γ ⊢[PRAAx] bounded (rawHead H q K p a b tpos tneg den) (two*H) one := by
  let x := tableData (unitTable q) q K p a b tpos tneg den
  have rows : Γ ⊢[PRAAx] summandsBounded CorrectedCharacterWeightedTail.body H x two one := by
    refine .allI (.impI ?_)
    let sh (u : PTm n) := Syn.shift u
    let Δ := lt (var 0) (sh H) :: Γ.map Fm.shift
    have r := row_bound (Γ := Δ) (sh q) (sh K) (sh p) (sh a) (sh b) (sh tpos) (sh tneg) (sh den) (var 0)
      (Order.shift_one_le hq).wk (Order.shift_one_le hp).wk (Order.shift_one_le hd).wk
    simpa only [Δ, x, sh, Syn.shift, subst_tableData, subst_unitTable, two, one,
      ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] using r
  exact bound_congr (.eqRefl _) (mul_comm _ _) (.eqRefl _)
    (uniform_sum_bound _ _ _ _ _ (le_refl one) rows)

/-- The original raw corrected prefix up to H fits (2H(C+1))
when the literal pole multiplier has magnitude at most C. -/
theorem prefix_cap (H q K p a b tpos tneg den A z C : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hH : Γ ⊢[PRAAx] le one H)
    (hp : Γ ⊢[PRAAx] le one p) (hd : Γ ⊢[PRAAx] le one den)
    (hC : Γ ⊢[PRAAx] bounded (regularizingFactor A z) C one) :
    Γ ⊢[PRAAx] bounded (rawCorrected H q K p a b tpos tneg den A z) (two*H*(C+one)) one := by
  let W := rawHead H q K p a b tpos tneg den
  let F := weightedPhase K p a b tpos tneg den H
  have e : Γ ⊢[PRAAx] rawCorrected H q K p a b tpos tneg den A z ≐
      qadd (qmul (regularizingFactor A z) W) (boundaryValue q H F) := by
    let c := radiusPoint (monus A one) one
    have expand : Γ ⊢[PRAAx] qmul (qadd c z) W ≐ qadd (qmul c W) (qmul z W) :=
      (qmul_commutative _ _).eqTrans ((qmul_add _ _ _).eqTrans
        (qadd_congr (qmul_commutative _ _) (qmul_commutative _ _)))
    exact qadd_congr expand.eqSymm (.eqRefl _)
  have first := bounded_product_one hC (head_bound H q K p a b tpos tneg den hq hp hd)
  have tail := bounded_product_one (mean_bounded q hq)
    (bounded_product_one (radius_bounded H one (le_refl one)) (weighted_bound K p a b tpos tneg den H hH hd hp))
  exact bound_congr e.eqSymm (by ipra_ring) (.eqRefl _) (bounded_sum_one first tail)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRawInitialCap
