import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalDiskSelectedRoots
import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Counting.CountedDiskBlaschkeFactorization
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalReportCharge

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

/-- Canonical roots within the normalized disk give the finite product
bound at the chart center. -/
theorem center_product_bound_at_radius (U N A B : PTm n)
    (hB : Γ ⊢[PRAAx] le one B)
    (hroots : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      (GaussianRationalHorner.canonical (entry (Syn.shift U) (var 0)) ⋏
        bounded (entry (Syn.shift U) (var 0)) (Syn.shift A) (Syn.shift B)))) :
    Γ ⊢[PRAAx] bounded (linearProduct U N qzero) (pw A N) (pw B N) := by
  refine uniform_product_bound _ _ _ _ _ hB (.allI (.impI ?_))
  let s (t : PTm n) := Syn.shift t
  let i : PTm (n+1) := var 0
  let Δ := lt i (s N) :: Γ.map Fm.shift
  let v := entry (s U) i
  have e := hroots.allOpen.wk.impE (Prf.hyp0 : Δ ⊢[PRAAx] lt i (s N))
  have neg : Δ ⊢[PRAAx] qsub qzero v ≐ qnegative v :=
    (GaussianRationalSyntheticDivision.reverse_difference v qzero).eqTrans
      (by ipra_congr (qnegative (var 0) : PTm 1)
        with [GaussianRationalReconstruction.qsub_zero_right v e.andE₁])
  have cap := bounded_negative v (s A) (s B) (Order.shift_one_le hB).wk e.andE₂
  have bound := bound_congr ((linear_at (Γ := Δ) (s U) qzero i).eqTrans neg).eqSymm
    (.eqRefl _) (.eqRefl _) cap
  simpa only [Δ,i,s,Syn.shift,subst_pairT,GaussianRationalHorner.subst_qzero] using bound

/-- Canonical roots within the normalized disk give the finite product
bound at the chart center. -/
theorem center_product_bound (U N : PTm n)
    (hroots : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      (GaussianRationalHorner.canonical (entry (Syn.shift U) (var 0)) ⋏
        bounded (entry (Syn.shift U) (var 0)) (num 44) (num 45)))) :
    Γ ⊢[PRAAx] bounded (linearProduct U N qzero) (pw (num 44) N) (pw (num 45) N) := by
  apply center_product_bound_at_radius U N (num 44) (num 45) (Common.one_le_succ (num 44))
  simpa only [Syn.shift,PTm.subst_num] using hroots

/-- The selected linear product at the prescribed chart center retains
the full (44/45) factor for every original disk occurrence. -/
theorem selected_center_product_bound (J R a : PTm n) (top : Bool) (ha : Γ ⊢[PRAAx] le a (length R)) :
    let N := diskCount J R a top
    Γ ⊢[PRAAx] bounded (linearProduct (selectedRoots J R a top) N qzero) (pw (num 44) N) (pw (num 45) N) := by
  intro N
  refine center_product_bound _ _ (.allI (.impI ?_))
  let s (t : PTm n) := Syn.shift t
  let i : PTm (n+1) := var 0
  let Δ := lt i (s N) :: Γ.map Fm.shift
  have shifted : Δ ⊢[PRAAx] le (s a) (length (s R)) := by
    simpa only [Δ,s,Fm.shift,Syn.shift,subst_le,subst_length] using ha.shift.wk
  have h : Δ ⊢[PRAAx] lt i (diskCount (s J) (s R) (s a) top) := by
    simpa only [Δ,i,s,N,Syn.shift,subst_diskCount] using (Prf.hyp0 : Δ ⊢[PRAAx] lt i (s N))
  simpa only [Δ,i,s,Syn.shift,subst_selectedRoots] using selected_entry_bounds (s J) (s R) (s a) i top shifted h

/-- The center comparison gives the native power bound whenever the
selected factor product is known to fit its normalized disk. -/
theorem count_power_of_center_at_radius (U N f g M a b : PTm n)
    (hb : Γ ⊢[PRAAx] le one b)
    (he : Γ ⊢[PRAAx] f ≐ qmul g (linearProduct U N qzero))
    (hf : Γ ⊢[PRAAx] lower f one (num 8)) (hg : Γ ⊢[PRAAx] bounded g M one)
    (hproduct : Γ ⊢[PRAAx] bounded (linearProduct U N qzero) (pw a N) (pw b N)) :
    Γ ⊢[PRAAx] le (pw b N) ((num 8*M)*pw a N) := by
  let A := pw a N
  let B := pw b N
  let C := M*A
  have hB : Γ ⊢[PRAAx] le one B := pw_one_le hb N
  have cap : Γ ⊢[PRAAx] bounded f C B :=
    bound_congr he.eqSymm (.eqRefl _) (.eqRefl _)
      (bounded_product_one_left hB hg hproduct)
  have cleared := comparison_to_cleared _ _ _ _ _ _
    (squared_tolerance_represents one (num 8) (Common.one_le_succ (num 7)))
    (squared_tolerance_represents C B hB) (RationalArgmin.transitive hf cap)
  have squares : Γ ⊢[PRAAx] le (B*B) ((num 8*C)*(num 8*C)) :=
    le_congr (by ipra_ring) (by ipra_ring) cleared
  have result := AnalyticNumberTheory.PowerCleared.pw_le_cancel (k := one)
    (le_congr (Common.pw_two B).eqSymm (Common.pw_two (num 8*C)).eqSymm squares)
  exact le_congr (.eqRefl _) (by dsimp only [C]; ipra_ring) result

/-- The center comparison gives the native power bound whenever the
selected factor product is known to fit its normalized disk. -/
theorem count_power_of_center (U N f g M : PTm n)
    (he : Γ ⊢[PRAAx] f ≐ qmul g (linearProduct U N qzero))
    (hf : Γ ⊢[PRAAx] lower f one (num 8)) (hg : Γ ⊢[PRAAx] bounded g M one)
    (hproduct : Γ ⊢[PRAAx] bounded (linearProduct U N qzero) (pw (num 44) N) (pw (num 45) N)) :
    Γ ⊢[PRAAx] le (pw (num 45) N) ((num 8*M)*pw (num 44) N) :=
  count_power_of_center_at_radius U N f g M (num 44) (num 45) (Common.one_le_succ (num 44)) he hf hg hproduct

/-- The exact selected factorization at the chart center reduces the
count to a power ratio once the reflected remainder cap is available. -/
theorem selected_count_power_of_center (J R a f g M : PTm n) (top : Bool)
    (ha : Γ ⊢[PRAAx] le a (length R))
    (he : Γ ⊢[PRAAx] f ≐ qmul g (linearProduct (selectedRoots J R a top) (diskCount J R a top) qzero))
    (hf : Γ ⊢[PRAAx] lower f one (num 8)) (hg : Γ ⊢[PRAAx] bounded g M one) :
    let N := diskCount J R a top
    Γ ⊢[PRAAx] le (pw (num 45) N) ((num 8*M)*pw (num 44) N) :=
  count_power_of_center _ _ f g M he hf hg (selected_center_product_bound J R a top ha)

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
