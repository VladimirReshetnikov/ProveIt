import IPRADerivations.AnalyticNumberTheory.GRH.RetainedHorizontalDiskSelectedRoots
import IPRADerivations.AnalyticNumberTheory.GRH.CountedDiskBlaschkeFactorization
import IPRADerivations.AnalyticNumberTheory.GRH.RetainedHorizontalReportCharge

/-! # The finite outer-chart count from the selected factorization at the center -/

set_option autoImplicit false
set_option maxHeartbeats 480000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalDiskCenterCount

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianRationalHorner (qmul qzero)
open GaussianRationalMetric (qsub bounded qnegative comparison_to_cleared squared_tolerance_represents)
open GaussianRationalLowerBounds (lower)
open GaussianRationalReciprocal (bound_congr bounded_negative bounded_product_one_left)
open GaussianRationalFiniteUpperProduct (factorsBounded uniform_product_bound)
open CountedDiskBlaschkeFactorization (linearBody linearProduct linear_at)
open RetainedHorizontalCostFold (diskCount subst_diskCount)
open RetainedRadiusMark (radiusMark radius_mark_in_range)
open RetainedHorizontalReportCharge (chargeArgument)
open RetainedHorizontalDiskSelectedRoots (selectedRoots subst_selectedRoots selected_entry_bounds)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The selected linear product at the prescribed chart center retains
the full (44/45) factor for every original disk occurrence. -/
theorem selected_center_product_bound (J R a : PTm n) (top : Bool) (ha : Γ ⊢[PRAAx] le a (length R)) :
    let N := diskCount J R a top
    Γ ⊢[PRAAx] bounded (linearProduct (selectedRoots J R a top) N qzero) (pw (num 44) N) (pw (num 45) N) := by
  intro N
  let U := selectedRoots J R a top
  have factors : Γ ⊢[PRAAx] factorsBounded linearBody N (pairT U qzero) (num 44) (num 45) := by
    refine .allI (.impI ?_)
    let s (t : PTm n) := Syn.shift t
    let i : PTm (n+1) := var 0
    let Δ := lt i (s N) :: Γ.map Fm.shift
    let V := selectedRoots (s J) (s R) (s a) top
    let v := entry V i
    have shifted : Δ ⊢[PRAAx] le (s a) (length (s R)) := by
      simpa only [Δ,s,Fm.shift,Syn.shift,subst_le,subst_length] using ha.shift.wk
    have h : Δ ⊢[PRAAx] lt i (diskCount (s J) (s R) (s a) top) := by
      simpa only [Δ,i,s,N,Syn.shift,subst_diskCount] using
        (Prf.hyp0 : Δ ⊢[PRAAx] lt i (s N))
    have e := selected_entry_bounds (s J) (s R) (s a) i top shifted h
    have neg : Δ ⊢[PRAAx] qsub qzero v ≐ qnegative v :=
      (GaussianRationalSyntheticDivision.reverse_difference v qzero).eqTrans
        (by ipra_congr (qnegative (var 0) : PTm 1)
          with [GaussianRationalReconstruction.qsub_zero_right v e.andE₁])
    have cap := bounded_negative v (num 44) (num 45) (Common.one_le_succ (num 44)) e.andE₂
    have bound := bound_congr ((linear_at (Γ := Δ) V qzero i).eqTrans neg).eqSymm
      (.eqRefl _) (.eqRefl _) cap
    simpa only [Δ,i,V,U,s,Syn.shift, subst_pairT, subst_selectedRoots,
      GaussianRationalHorner.subst_qzero, PTm.subst_num] using bound
  exact uniform_product_bound _ _ _ _ _ (Common.one_le_succ (num 44)) factors

/-- The exact selected factorization at the chart center reduces the
count to a power ratio once the reflected remainder cap is available. -/
theorem selected_count_power_of_center (J R a f g M : PTm n) (top : Bool)
    (ha : Γ ⊢[PRAAx] le a (length R))
    (he : Γ ⊢[PRAAx] f ≐ qmul g (linearProduct (selectedRoots J R a top) (diskCount J R a top) qzero))
    (hf : Γ ⊢[PRAAx] lower f one (num 8)) (hg : Γ ⊢[PRAAx] bounded g M one) :
    let N := diskCount J R a top
    Γ ⊢[PRAAx] le (pw (num 45) N) ((num 8*M)*pw (num 44) N) := by
  intro N
  let A := pw (num 44) N
  let B := pw (num 45) N
  let C := M*A
  have hB : Γ ⊢[PRAAx] le one B := pw_one_le (Common.one_le_succ (num 44)) N
  have cap : Γ ⊢[PRAAx] bounded f C B :=
    bound_congr he.eqSymm (.eqRefl _) (.eqRefl _)
      (bounded_product_one_left hB hg (selected_center_product_bound J R a top ha))
  have cleared := comparison_to_cleared _ _ _ _ _ _
    (squared_tolerance_represents one (num 8) (Common.one_le_succ (num 7)))
    (squared_tolerance_represents C B hB) (RationalArgmin.transitive hf cap)
  have squares : Γ ⊢[PRAAx] le (B*B) ((num 8*C)*(num 8*C)) :=
    le_congr (by ipra_ring) (by ipra_ring) cleared
  have result := AnalyticNumberTheory.PowerCleared.pw_le_cancel (k := one)
    (le_congr (Common.pw_two B).eqSymm (Common.pw_two (num 8*C)).eqSymm squares)
  exact le_congr (.eqRefl _) (by dsimp only [C]; ipra_ring) result

/-- The computed original radius and the source center margins give
the exact power comparison at the argument of the report charge. -/
theorem computed_count_power_of_center (q J R f g : PTm n) (top : Bool) :
    let a := radiusMark J R top
    let N := diskCount J R a top
    (Γ ⊢[PRAAx] f ≐ qmul g (linearProduct (selectedRoots J R a top) N qzero)) →
    (Γ ⊢[PRAAx] lower f one (num 8)) →
    (Γ ⊢[PRAAx] bounded g (num 200*q*(J+num 8)*(J+num 8)) one) →
    (Γ ⊢[PRAAx] le (pw (num 45) N) (chargeArgument q J*pw (num 44) N)) := by
  intro a N he hf hg
  have count := selected_count_power_of_center J R a f g (num 200*q*(J+num 8)*(J+num 8)) top
    (radius_mark_in_range J R top) he hf hg
  exact le_congr (.eqRefl _) (by unfold chargeArgument; ipra_ring) count

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalDiskCenterCount
