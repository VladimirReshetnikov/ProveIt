import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalReflectedCenter
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalDiskCenterCount

/-! # Reflected center cap for the computed original horizontal masks -/

set_option autoImplicit false
set_option maxHeartbeats 450000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalComputedReflectedCenter

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open CountedDiskBlaschkeFactorization (linearProduct)
open CountedDiskBlaschkeRemainderPolynomial (remainderBuffer)
open CountedDiskCauchyUnitCircle (unitCircleCap)
open GaussianRationalHorner (qmul qzero evaluate)
open GaussianRationalLowerBounds (lower)
open GaussianRationalMetric (bounded)
open GaussianRationalSyntheticDivision (qmul_congr)
open RetainedHorizontalCostFold (diskCount subst_diskCount)
open RetainedHorizontalDiskSelectedRoots (selectedRoots subst_selectedRoots selected_entry_bounds)
open RetainedHorizontalDiskCenterCount (computed_count_power_of_center)
open RetainedHorizontalReflectedCenter (canonicalRoots sourceFactorization remainder_center_cap remainder_center_value)
open RetainedHorizontalReportCharge (chargeArgument)
open RetainedRadiusMark (radiusMark radius_mark_in_range)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The exact compact packet used by the original disk count is a valid
list of roots for unit-circle reflection at that count. -/
theorem selected_canonical_roots (J R a : PTm n) (top : Bool) (ha : Γ ⊢[PRAAx] le a (length R)) :
    Γ ⊢[PRAAx] canonicalRoots (selectedRoots J R a top) (diskCount J R a top) := by
  refine .allI (.impI ?_)
  let s (t : PTm n) := Syn.shift t
  let i : PTm (n+1) := var 0
  let Δ := lt i (s (diskCount J R a top)) :: Γ.map Fm.shift
  have aa : Δ ⊢[PRAAx] le (s a) (length (s R)) := by
    simpa only [Δ,s,Fm.shift,Syn.shift,subst_le,LeanProofs.IPRA.Foundations.SequenceComposition.subst_length]
      using ha.shift.wk
  have hi : Δ ⊢[PRAAx] lt i (diskCount (s J) (s R) (s a) top) := by
    simpa only [Δ,s,i,Syn.shift,subst_diskCount] using (Prf.hyp0 : Δ ⊢[PRAAx] lt i (s (diskCount J R a top)))
  have can := (selected_entry_bounds (s J) (s R) (s a) i top aa hi).andE₁
  simpa only [Δ,s,i,Syn.shift,subst_selectedRoots] using can

/-- The reflected center keeps the source cap for the exact selected
root packet of the computed radius. -/
theorem computed_reflected_center_cap (P C d J R M : PTm n) (top : Bool)
    (hc : Γ ⊢[PRAAx] length C ≐ succ d) :
    let a := radiusMark J R top
    let N := diskCount J R a top
    let A := selectedRoots J R a top
    (Γ ⊢[PRAAx] sourceFactorization P C A N) →
    (Γ ⊢[PRAAx] unitCircleCap P M) →
    (Γ ⊢[PRAAx] bounded (evaluate (remainderBuffer C A d N) qzero) M one) := by
  intro a N A hfactor hcap
  exact remainder_center_cap P C A d N M hc
    (selected_canonical_roots J R a top (radius_mark_in_range J R top)) hfactor hcap

/-- Source bounds and the selected factorization on the original
normalized outer chart give the power bound for its exact disk count. -/
theorem computed_count_power_of_circle (q J R P C d : PTm n) (top : Bool)
    (hc : Γ ⊢[PRAAx] length C ≐ succ d) :
    let a := radiusMark J R top
    let N := diskCount J R a top
    let A := selectedRoots J R a top
    (Γ ⊢[PRAAx] sourceFactorization P C A N) →
    (Γ ⊢[PRAAx] evaluate P qzero ≐ qmul (evaluate C qzero) (linearProduct A N qzero)) →
    (Γ ⊢[PRAAx] unitCircleCap P (num 200*q*(J+num 8)*(J+num 8))) →
    (Γ ⊢[PRAAx] lower (evaluate P qzero) one (num 8)) →
    (Γ ⊢[PRAAx] le (pw (num 45) N) (chargeArgument q J*pw (num 44) N)) := by
  intro a N A hfactor hcenter hcap hlower
  have equal := remainder_center_value C A d N hc
  have cap := computed_reflected_center_cap P C d J R (num 200*q*(J+num 8)*(J+num 8)) top hc hfactor hcap
  exact computed_count_power_of_center q J R (evaluate P qzero) (evaluate (remainderBuffer C A d N) qzero) top
    (hcenter.eqTrans (qmul_congr equal.eqSymm (.eqRefl _))) hlower cap

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalComputedReflectedCenter
