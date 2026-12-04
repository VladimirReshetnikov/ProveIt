import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Taylor.PrincipalTaylorCenterMultiples
import IPRADerivations.Analysis.Series.ReciprocalSquares.GaussianReciprocalSquareCutoff

/-! The actual principal center observation has an absolute finite
tail bound. It compares unequal cutoffs without changing the
original scheduled evaluator or using any cancellation of rows. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalTaylorCenterCutoff

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.PhiLower (le_mul_mono)
open GaussianRationalHorner (qzero qmul positive_product)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianCoefficientNameBounds (bounded_radius_mono unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded)
open GaussianScaledReciprocalSquareInterval (rows)
open PrincipalTaylorCenterHead (headTerm headBody head head_body_at principal_value_center)
open QuarticTaylorCoefficientProgram (anchor subst_anchor)
open QuarticTaylorBudgets (anchor_positive coefficientPrecisionFor)
open PrincipalTaylorCoefficientProgram (cutoff)
open GeneratedVertexNormSamples (principalValue)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem head_term_bounded (q a m : PTm n)
    (ha : Γ ⊢[PRAAx] le two a) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] bounded (headTerm q a m) one (m*m) := by
  let b := eqb (gcd m q) one
  have hp := pw_one_le hm a
  have hpow := le_congr (Common.pw_two m) (.eqRefl _) (pw_le_pw_exp hm ha)
  exact bounded_radius_mono _ _ _ _ _ hp (positive_product _ _ hm hm)
    (le_mul_mono (Common.eqb_le_one (gcd m q) one) hpow) (radius_bounded b (pw m a) hp)

private theorem head_tail_rows (q a N : PTm n) (ha : Γ ⊢[PRAAx] le two a) :
    Γ ⊢[PRAAx] rows (offB headBody) N one one (pairT N (pairT q a)) := by
  refine .allI ?_
  let sh (t : PTm n) := Syn.shift t
  let i : PTm (n+1) := var 0
  let m := succ (sh N+i)
  let Δ := Γ.map Fm.shift
  have hs : Δ ⊢[PRAAx] le two (sh a) := by
    simpa only [Δ,sh,two,Syn.shift,ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero] using Order.shift_le ha
  have e := (GaussianRationalFiniteProduct.offset_at (Γ := Δ) headBody (sh N) i (pairT (sh q) (sh a))).eqTrans
    (head_body_at (sh q) (sh a) (sh N+i))
  have b := head_term_bounded (sh q) (sh a) m hs (Common.one_le_succ _)
  simpa only [sh,i,m,Δ,Syn.shift,subst_pairT,one,ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero] using
    bound_congr e.eqSymm (.eqRefl _) (one_mul _).eqSymm b

/-- Every added interval of a principal harmonic head changes its value
by at most the reciprocal of the smaller cutoff. -/
theorem head_cutoff_distance (q a N M : PTm n)
    (ha : Γ ⊢[PRAAx] le two a) (hN : Γ ⊢[PRAAx] le one N) (hNM : Γ ⊢[PRAAx] le N M) :
    Γ ⊢[PRAAx] distanceBounded (head M q a) (head N q a) one N :=
  distance_congr (GaussianRationalFiniteSum.sum_index_congr headBody (eq_add_of_le hNM).eqSymm (.eqRefl _))
    (.eqRefl _) (.eqRefl _) (one_mul N)
    (GaussianReciprocalSquareCutoff.cutoff_distance headBody N (monus M N) one one (pairT q a)
      hN (le_refl one) (head_tail_rows q a N ha))

/-- The integer normalization used by the actual principal evaluator
at centered coordinate zero. -/
def regularizedHead (N q a : PTm n) : PTm n :=
  qmul (radiusPoint (monus a one) one) (head N q a)

ipra_subst regularizedHead [GaussianDominantPairAlgebra.subst_radiusPoint,PrincipalTaylorCenterHead.subst_head]

theorem regularized_cutoff_distance (q a N M : PTm n)
    (ha : Γ ⊢[PRAAx] le two a) (hN : Γ ⊢[PRAAx] le one N) (hNM : Γ ⊢[PRAAx] le N M) :
    Γ ⊢[PRAAx] distanceBounded (regularizedHead M q a) (regularizedHead N q a) (monus a one) N :=
  distance_congr (.eqRefl _) (.eqRefl _) (Common.mul_one_right _) (.eqRefl _)
    (distance_mul_left_one hN (radius_bounded (monus a one) one (le_refl _))
      (head_cutoff_distance q a N M ha hN hNM))

private theorem anchor_two (J : PTm n) : Γ ⊢[PRAAx] le two (anchor J) := by
  have hp : Γ ⊢[PRAAx] le two (pw two (num 10)) :=
    le_congr (Common.pw_one two) (.eqRefl _)
      (pw_le_pw_exp Common.one_le_two (Common.one_le_succ (num 9)))
  have hj : Γ ⊢[PRAAx] le one (J+num 12) :=
    le_trans (Common.one_le_succ (num 11)) (le_add_left (num 12) J)
  exact le_congr (Common.mul_one_right two) (.eqRefl _) (le_mul_mono hp (pw_one_le hj two))

/-- The scheduled head cutoff pays both the absolute tail and the exact
regularizing multiplier. This estimate compares to the original
principal scheduled value at the report anchor. -/
theorem scheduled_cutoff_distance (q J k M r : PTm n)
    (hM : Γ ⊢[PRAAx] le (cutoff J (coefficientPrecisionFor q J k)) M)
    (hr : Γ ⊢[PRAAx] le r (coefficientPrecisionFor q J k)) :
    Γ ⊢[PRAAx] distanceBounded (regularizedHead M q (anchor J)) (principalValue q J k qzero)
      one (unit (succ r)) := by
  let a := anchor J
  let s := coefficientPrecisionFor q J k
  let N := cutoff J s
  have hN : Γ ⊢[PRAAx] le one N :=
    positive_product _ _ (le_trans (anchor_positive J) (le_add_right a two)) (unit_positive (succ s))
  have hm : Γ ⊢[PRAAx] le (monus a one) (a+two) :=
    le_trans (Common.monus_le_self _ _) (le_add_right _ _)
  have pay : Γ ⊢[PRAAx] le (monus a one*unit (succ r)) (one*N) :=
    le_congr (.eqRefl _) (one_mul N).eqSymm
      (le_mul_mono hm (pw_le_pw_exp Common.one_le_two (Order.succ_le_succ hr)))
  exact distance_congr (.eqRefl _) (principal_value_center q J k).eqSymm (.eqRefl _) (.eqRefl _)
    (distance_radius_mono _ _ _ _ _ _ hN (unit_positive (succ r)) pay
      (regularized_cutoff_distance q a N M (anchor_two J) hN hM))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalTaylorCenterCutoff
