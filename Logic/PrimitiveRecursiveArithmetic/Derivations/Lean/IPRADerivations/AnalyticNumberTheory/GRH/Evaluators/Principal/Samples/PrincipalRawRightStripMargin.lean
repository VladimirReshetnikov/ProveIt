import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Taylor.PrincipalTaylorSharedObservation
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.RawCharacterRightStripTail
import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Euler.ChangedLevelPrimeIdentity
import IPRADerivations.Analysis.Names.Rates.Order.GaussianRationalLowerPerturbation
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianRationalLowerWithError

/-! A uniform rational lower bound for the literal pole-corrected
principal prefix in the closed half-plane with real part at least two. -/

set_option autoImplicit false
set_option maxHeartbeats 300000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRawRightStripMargin

open_ipra
open LeanProofs.IPRA.Analysis
open CorrectedCharacterScheduledTail (body_at tableData subst_tableData)
open CorrectedCharacterWeightedTail (body)
open ComplexQuarticVariation (weight weightedPhase weight_bound)
open GaussianCoefficientNameBounds (unit_positive bounded_radius_mono bounded_radius_mono_one)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded radius_congr)
open GaussianRationalCoefficientScaling (qmul_add)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_symmetric distance_triangle_same)
open GaussianRationalFiniteProduct (offset_at)
open GaussianRationalFiniteSum (sum sum_canonical)
open GaussianRationalHorner (qadd qmul qmul_canonical positive_product)
open GaussianRationalLowerBounds (lower lower_congr product_lower)
open GaussianRationalLowerPerturbation (lower_near_unit)
open GaussianRationalLowerWithError (lower_after_error)
open GaussianRationalMetric
  (bounded distanceBounded qsub squaredTolerance comparison_of_cleared squared_tolerance_represents)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalReciprocal (bound_congr bounded_product bounded_product_one_left qone)
open GaussianRationalSyntheticDivision (qadd_sub_cancel qmul_congr qsub_congr qone_canonical)
open GaussianReciprocalHorner (qmul_one_right)
open GaussianScaledReciprocalSquareInterval (rows tail_bound)
open PrincipalTaylorCommonHead (unitSample unitTable subst_unitTable unit_table_at)
open PrincipalTaylorCommonRowError (rawHead)
open PrincipalTaylorPoleCorrection (boundaryValue mean_bounded)
open PrincipalTaylorSharedObservation (rawCorrected)
open RawCharacterRightStripTail (phase_bound square_weight)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem weighted_bound (K p a b tpos tneg den N : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hp : Γ ⊢[PRAAx] le (num 7) p)
    (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] le (two*b) a) (hd : Γ ⊢[PRAAx] le one den) :
    Γ ⊢[PRAAx] bounded (weightedPhase K p a b tpos tneg den N) (num 65) (num 64*(N*N)) := by
  let P := N*N
  have hP : Γ ⊢[PRAAx] le one P := positive_product _ _ hN hN
  have hW : Γ ⊢[PRAAx] bounded (weight K a b N) one P :=
    bounded_radius_mono _ _ _ _ _ (unit_positive K) hP
      (le_congr ((congrMul (Common.pw_two N) (.eqRefl _)).eqTrans (mul_comm _ _))
        (one_mul _).eqSymm (square_weight K a b N hb ha hN)) (weight_bound K a b N)
  exact bound_congr (.eqRefl _) (one_mul _) (mul_comm _ _)
    (bounded_product _ _ _ _ _ _ hP (Common.one_le_succ (num 63)) hW (phase_bound p N tpos tneg den hN hd hp))

private theorem row_readback (q K p a b tpos tneg den i : PTm n) (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) :
    Γ ⊢[PRAAx] inst2 body i (tableData (unitTable q) q K p a b tpos tneg den) ≐
      qmul (unitSample q (succ i)) (weightedPhase K p a b tpos tneg den (succ i)) :=
  (body_at (unitTable q) q K p a b tpos tneg den i).eqTrans (qmul_congr (unit_table_at q (succ i) hq) (.eqRefl _))

private theorem row_bound (q K p a b tpos tneg den i : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hp : Γ ⊢[PRAAx] le (num 7) p)
    (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] le (two*b) a) (hd : Γ ⊢[PRAAx] le one den) :
    Γ ⊢[PRAAx] bounded (inst2 body i (tableData (unitTable q) q K p a b tpos tneg den))
      (num 65) (num 64*(succ i*succ i)) := by
  let N := succ i
  let D := num 64*(N*N)
  have hN : Γ ⊢[PRAAx] le one N := Common.one_le_succ _
  have hD : Γ ⊢[PRAAx] le one D := positive_product _ _ (Common.one_le_succ (num 63)) (positive_product _ _ hN hN)
  have hu : Γ ⊢[PRAAx] bounded (unitSample q N) one one :=
    bounded_radius_mono_one (Common.eqb_le_one _ _) (radius_bounded _ _ (le_refl one))
  exact bound_congr (row_readback q K p a b tpos tneg den i hq).eqSymm (one_mul _) (.eqRefl _)
    (bounded_product_one_left hD hu (weighted_bound K p a b tpos tneg den N hN hp hb ha hd))

private theorem first_row (q K p a b tpos tneg den : PTm n) (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) :
    Γ ⊢[PRAAx] inst2 body zero (tableData (unitTable q) q K p a b tpos tneg den) ≐ qone := by
  have e := AnalyticNumberTheory.PowerResidue.gcd_one_left (Γ := Γ) q
  have read : Γ ⊢[PRAAx] unitSample q one ≐ qone :=
    radius_congr (eqb_of_eq e) (.eqRefl _)
  exact (row_readback q K p a b tpos tneg den zero hq).eqTrans
    ((qmul_congr read (ChangedLevelPrimeIdentity.weighted_phase_one K p a b tpos tneg den)).eqTrans
      (qmul_one_right _ qone_canonical))

private theorem suffix_bound (q K p a b tpos tneg den L : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hp : Γ ⊢[PRAAx] le (num 7) p)
    (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] le (two*b) a) (hd : Γ ⊢[PRAAx] le one den) :
    let x := tableData (unitTable q) q K p a b tpos tneg den
    Γ ⊢[PRAAx] bounded (sum (offB body) L (pairT two x)) (num 65) (num 64*two) := by
  let x := tableData (unitTable q) q K p a b tpos tneg den
  refine tail_bound (offB body) two L (num 65) (num 64) (pairT two x) Common.one_le_two
    (Common.one_le_succ (num 63)) (.allI ?_)
  let sh (v : PTm n) := Syn.shift v
  let Δ := Γ.map Fm.shift
  let i : PTm (n+1) := var 0
  let x' := tableData (unitTable (sh q)) (sh q) (sh K) (sh p) (sh a) (sh b) (sh tpos) (sh tneg) (sh den)
  have hp' : Δ ⊢[PRAAx] le (num 7) (sh p) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,subst_le,PTm.subst_num] using hp.shift
  have ha' : Δ ⊢[PRAAx] le (two*sh b) (sh a) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,subst_le,PTm.subst_mul,two,one,
      ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero] using ha.shift
  have row := row_bound (sh q) (sh K) (sh p) (sh a) (sh b) (sh tpos) (sh tneg) (sh den)
    (two+i) (Common.pos_shift hq) hp' (Order.shift_one_le hb) ha' (Order.shift_one_le hd)
  simpa only [rows,Δ,sh,Syn.shift,i,x,x',subst_tableData,subst_unitTable,subst_pairT,two,one,PTm.subst_num,
    ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero] using
    bound_congr (offset_at (Γ := Δ) body two i x').eqSymm (.eqRefl _) (.eqRefl _) row

/-- The literal coprime-bit prefix remains close to the exact first
term at all positive moduli and all cutoffs containing two terms. -/
theorem head_near_one_sharp (N q K p a b tpos tneg den : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hN : Γ ⊢[PRAAx] le two N) (hp : Γ ⊢[PRAAx] le (num 7) p)
    (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] le (two*b) a) (hd : Γ ⊢[PRAAx] le one den) :
    Γ ⊢[PRAAx] distanceBounded (rawHead N q K p a b tpos tneg den) qone (num 49) (num 64) := by
  let x := tableData (unitTable q) q K p a b tpos tneg den
  let L := monus N two
  let U := sum body one x
  let V := sum body two x
  let W := sum body (two+L) x
  let Y := sum (offB body) L (pairT two x)
  have qpos := Common.pos_of_one_le hq
  have first : Γ ⊢[PRAAx] U ≐ qone :=
    GaussianRationalFiniteSum.sum_singleton body x (first_row q K p a b tpos tneg den qpos) qone_canonical
  have hsplit := GaussianRationalMatrixFiniteSums.sum_split (Γ := Γ) body two L x
  have read : Γ ⊢[PRAAx] qsub W V ≐ Y :=
    (qsub_congr hsplit (.eqRefl V)).eqTrans (qadd_sub_cancel V Y (sum_canonical _ _ _))
  have tail : Γ ⊢[PRAAx] distanceBounded W V (num 65) (num 64*two) :=
    bound_congr read.eqSymm (.eqRefl _) (.eqRefl _) (suffix_bound q K p a b tpos tneg den L qpos hp hb ha hd)
  let v₂ := inst2 body one x
  have hcan : Γ ⊢[PRAAx] GaussianRationalHorner.canonical v₂ :=
    GaussianRationalHorner.canonical_congr (row_readback q K p a b tpos tneg den one qpos)
      (qmul_canonical (unitSample q two) (weightedPhase K p a b tpos tneg den two))
  have step : Γ ⊢[PRAAx] V ≐ qadd U v₂ := GaussianRationalFiniteSum.sum_succ body one x
  have read₂ : Γ ⊢[PRAAx] qsub V U ≐ v₂ :=
    (qsub_congr step (.eqRefl U)).eqTrans (qadd_sub_cancel U v₂ hcan)
  have normDen : Γ ⊢[PRAAx] num 64*(two*two) ≐ (num 256 : PTm n) := by ipra_ring
  have second : Γ ⊢[PRAAx] distanceBounded V U (num 65) (num 256) :=
    bound_congr read₂.eqSymm (.eqRefl _) normDen (row_bound q K p a b tpos tneg den one qpos hp hb ha hd)
  have h256 : Γ ⊢[PRAAx] le one (num 256) := Common.one_le_succ (num 255)
  have h64 : Γ ⊢[PRAAx] le one (num 64) := Common.one_le_succ (num 63)
  have tail' := distance_radius_mono W V _ _ (num 130) (num 256)
    (positive_product _ _ (Common.one_le_succ (num 63)) Common.one_le_two) h256
    (le_congr (by ipra_ring) (by ipra_ring) (le_refl (num 16640))) tail
  have near := distance_triangle_same W V U _ _ _ h256 tail' second
  have budget : Γ ⊢[PRAAx] le ((num 130+num 65)*num 64) (num 49*num 256) :=
    le_of_eq_add (d := num 64) (by ipra_ring)
  have index : Γ ⊢[PRAAx] sum body N x ≐ W :=
    GaussianRationalFiniteSum.sum_index_congr body (eq_add_of_le hN) (.eqRefl _)
  exact distance_congr index.eqSymm first (.eqRefl _) (.eqRefl _)
    (distance_radius_mono W U _ _ _ _ h256 h64 budget near)

theorem head_near_one (N q K p a b tpos tneg den : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hN : Γ ⊢[PRAAx] le two N) (hp : Γ ⊢[PRAAx] le (num 7) p)
    (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] le (two*b) a) (hd : Γ ⊢[PRAAx] le one den) :
    Γ ⊢[PRAAx] distanceBounded (rawHead N q K p a b tpos tneg den) qone (num 13) (num 16) :=
  distance_radius_mono _ _ _ _ _ _ (Common.one_le_succ (num 63)) (Common.one_le_succ (num 15))
    (le_of_eq_add (d := num 48) (by ipra_ring)) (head_near_one_sharp N q K p a b tpos tneg den hq hN hp hb ha hd)

/-- The literal pole correction decays with the original prefix cutoff. -/
theorem boundary_decay (N q K p a b tpos tneg den : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hN : Γ ⊢[PRAAx] le one N) (hp : Γ ⊢[PRAAx] le (num 7) p)
    (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] le (two*b) a) (hd : Γ ⊢[PRAAx] le one den) :
    Γ ⊢[PRAAx] bounded (boundaryValue q N (weightedPhase K p a b tpos tneg den N)) (num 65) (num 64*N) := by
  let D := num 64*(N*N)
  have hD : Γ ⊢[PRAAx] le one D :=
    positive_product _ _ (Common.one_le_succ (num 63)) (positive_product _ _ hN hN)
  have scaled := bounded_product _ _ _ _ _ _ (le_refl one) hD (radius_bounded N one (le_refl one))
    (weighted_bound K p a b tpos tneg den N hN hp hb ha hd)
  have main := bounded_product_one_left (positive_product _ _ (le_refl one) hD) (mean_bounded q hq) scaled
  exact bounded_radius_mono _ _ _ _ _ (positive_product _ _ (le_refl one) hD)
    (positive_product _ _ (Common.one_le_succ (num 63)) hN)
    (le_of_eq_add (d := zero) (by unfold D; ipra_ring)) main

/-- At the minimum report cutoff, the literal pole correction is at most one sixteenth. -/
theorem boundary_bound (N q K p a b tpos tneg den : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hN : Γ ⊢[PRAAx] le (num 17) N) (hp : Γ ⊢[PRAAx] le (num 7) p)
    (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] le (two*b) a) (hd : Γ ⊢[PRAAx] le one den) :
    Γ ⊢[PRAAx] bounded (boundaryValue q N (weightedPhase K p a b tpos tneg den N)) one (num 16) := by
  have h₁ := le_trans (Common.one_le_succ (num 16)) hN
  have enough : Γ ⊢[PRAAx] le (num 1040) (num 64*N) :=
    le_trans (le_of_eq_add (d := num 48) (by ipra_ring)) (mul_le_mul_left (num 64) hN)
  have budget : Γ ⊢[PRAAx] le (num 65*num 16) (one*(num 64*N)) :=
    le_congr (by ipra_ring) (one_mul _).eqSymm enough
  exact bounded_radius_mono _ _ _ _ _
    (positive_product _ _ (Common.one_le_succ (num 63)) h₁) (Common.one_le_succ (num 15)) budget
    (boundary_decay N q K p a b tpos tneg den hq h₁ hp hb ha hd)

/-- A unit lower bound for the physical pole multiplier gives a
uniform eleven-sixty-fourths margin on the literal corrected prefix. -/
theorem corrected_lower_sharp (N q K p a b tpos tneg den A z : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hN : Γ ⊢[PRAAx] le (num 17) N) (hp : Γ ⊢[PRAAx] le (num 7) p)
    (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] le (two*b) a) (hd : Γ ⊢[PRAAx] le one den)
    (hshift : Γ ⊢[PRAAx] lower (qadd (radiusPoint (monus A one) one) z) one one) :
    Γ ⊢[PRAAx] lower (rawCorrected N q K p a b tpos tneg den A z) (num 11) (num 64) := by
  let W := rawHead N q K p a b tpos tneg den
  let u := radiusPoint (monus A one) one
  let M := qadd u z
  let P := qmul M W
  let B := boundaryValue q N (weightedPhase K p a b tpos tneg den N)
  let T := rawCorrected N q K p a b tpos tneg den A z
  have h16 : Γ ⊢[PRAAx] le one (num 16) := Common.one_le_succ (num 15)
  have h64 : Γ ⊢[PRAAx] le one (num 64) := Common.one_le_succ (num 63)
  have h49 : Γ ⊢[PRAAx] le (num 49) (num 64) := le_of_eq_add (d := num 15) (by ipra_ring)
  have hTwo17 : Γ ⊢[PRAAx] le two (num 17 : PTm n) := le_of_eq_add (d := num 15) (by ipra_ring)
  have htwo := le_trans hTwo17 hN
  have head := lower_near_unit W (num 49) (num 64) h64 h49
    (head_near_one_sharp N q K p a b tpos tneg den hq htwo hp hb ha hd)
  have hW : Γ ⊢[PRAAx] lower W (num 11+num 4) (num 64) :=
    lower_congr (.eqRefl _) (Common.monus_of_eq (by ipra_ring)) (.eqRefl _) head
  have hpole : Γ ⊢[PRAAx] lower P (num 11+num 4) (num 64) :=
    lower_congr (.eqRefl _) (one_mul _) (one_mul _) (product_lower M W _ _ _ _ (le_refl one) h64 hshift hW)
  have distrib : Γ ⊢[PRAAx] P ≐ qadd (qmul u W) (qmul z W) :=
    (qmul_commutative _ _).eqTrans ((qmul_add _ _ _).eqTrans
      (GaussianRationalSyntheticDivision.qadd_congr (qmul_commutative _ _) (qmul_commutative _ _)))
  have read : Γ ⊢[PRAAx] qsub T P ≐ B := by
    change Γ ⊢[PRAAx] qsub (qadd (qadd (qmul u W) (qmul z W)) B) P ≐ B
    exact (qsub_congr (.eqRefl _) distrib).eqTrans (qadd_sub_cancel _ _ (qmul_canonical _ _))
  have close : Γ ⊢[PRAAx] distanceBounded T P one (num 16) :=
    bound_congr read.eqSymm (.eqRefl _) (.eqRefl _) (boundary_bound N q K p a b tpos tneg den hq hN hp hb ha hd)
  have paid := distance_radius_mono T P one (num 16) (num 4) (num 64) h16 h64
    (le_of_eq_add (d := zero) (by ipra_ring)) close
  exact lower_after_error P T (num 11) (num 4) (num 64) (Common.one_le_succ (num 3)) h64 hpole
    (distance_symmetric T P (num 4) (num 64) h64 paid)

theorem lower_of_sharp_right_margin (r : PTm n) (h : Γ ⊢[PRAAx] lower r (num 11) (num 64)) :
    Γ ⊢[PRAAx] lower r two (num 16) := by
  have h16 : Γ ⊢[PRAAx] le one (num 16) := Common.one_le_succ (num 15)
  have h64 : Γ ⊢[PRAAx] le one (num 64) := Common.one_le_succ (num 63)
  have compare : Γ ⊢[PRAAx] RationalArgmin.rationalLE
      (squaredTolerance two (num 16)) (squaredTolerance (num 11) (num 64)) :=
    comparison_of_cleared _ _ _ _ _ _ (positive_product _ _ h16 h16) (positive_product _ _ h64 h64)
      (squared_tolerance_represents two (num 16) h16)
      (squared_tolerance_represents (num 11) (num 64) h64)
      (le_of_eq_add (d := num 14592) (by ipra_ring))
  exact RationalArgmin.transitive compare h

theorem corrected_lower (N q K p a b tpos tneg den A z : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hN : Γ ⊢[PRAAx] le (num 17) N) (hp : Γ ⊢[PRAAx] le (num 7) p)
    (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] le (two*b) a) (hd : Γ ⊢[PRAAx] le one den)
    (hshift : Γ ⊢[PRAAx] lower (qadd (radiusPoint (monus A one) one) z) one one) :
    Γ ⊢[PRAAx] lower (rawCorrected N q K p a b tpos tneg den A z) two (num 16) :=
  lower_of_sharp_right_margin _ (corrected_lower_sharp N q K p a b tpos tneg den A z hq hN hp hb ha hd hshift)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRawRightStripMargin
