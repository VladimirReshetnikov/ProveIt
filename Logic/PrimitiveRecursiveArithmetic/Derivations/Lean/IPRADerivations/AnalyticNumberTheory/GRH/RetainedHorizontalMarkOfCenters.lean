import IPRADerivations.AnalyticNumberTheory.GRH.RetainedHorizontalDiskArea
import IPRADerivations.AnalyticNumberTheory.GRH.RetainedHorizontalDiskCenterCount
import IPRADerivations.AnalyticNumberTheory.GRH.RetainedHorizontalScoreEnvelope
import IPRADerivations.AnalyticNumberTheory.GRH.RetainedDiskCountCharge

/-! # Original computed horizontal mark from the two exact disk center comparisons -/

set_option autoImplicit false
set_option maxHeartbeats 410000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalMarkOfCenters

open_ipra
open LeanProofs.IPRA.Analysis
open RetainedSelectedMeshSchedule (reportHeightDivisions)
open RetainedHorizontalMarkSearch (findMark eligible)
open RetainedHorizontalCostFold (diskCount)
open RetainedHorizontalReportCharge (chargeArgument lowerNumerator denominator)
open RetainedDiskCountCharge (disk_count_le_charge)
open RetainedHorizontalDiskArea (marked_pole_mass_le)
open RetainedHorizontalScoreEnvelope (find_mark_of_pole_mass_at_positive_modulus)
open RetainedHorizontalDiskCenterCount (computed_count_power_of_center)
open RetainedHorizontalDiskSelectedRoots (selectedRoots)
open RetainedRadiusMark (radiusMark)
open CountedDiskBlaschkeFactorization (linearProduct)
open GaussianRationalHorner (qmul qzero)
open GaussianRationalMetric (bounded)
open GaussianRationalLowerBounds (lower)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Both cleared disk bounds pay an eligible mark on the original grid. -/
theorem find_mark_of_disk_power_bounds (q J R a c : PTm n)
    (hq : Γ ⊢[PRAAx] le one q)
    (top : Γ ⊢[PRAAx] le (pw (num 45) (diskCount J R a true))
      (chargeArgument q J*pw (num 44) (diskCount J R a true)))
    (bottom : Γ ⊢[PRAAx] le (pw (num 45) (diskCount J R c false))
      (chargeArgument q J*pw (num 44) (diskCount J R c false))) :
    let b := findMark q J R a c
    Γ ⊢[PRAAx] le b (reportHeightDivisions R) ⋏ eligible q J R a c b := by
  have first := disk_count_le_charge q J (diskCount J R a true) hq top
  have second := disk_count_le_charge q J (diskCount J R c false) hq bottom
  have count : Γ ⊢[PRAAx] le (denominator q J (num 16)*(diskCount J R a true+diskCount J R c false))
      (num 96*lowerNumerator q J (num 16)) :=
    le_congr (by ipra_ring) (by ipra_ring) (add_le_add₂ first second)
  exact find_mark_of_pole_mass_at_positive_modulus q J R a c hq count (marked_pole_mass_le J R a c)

/-- The two computed disk radii and their selected center factorizations
suffice for the exact computed marked height and all its report checks. -/
theorem computed_mark_of_disk_centers (q J R f₁ g₁ f₂ g₂ : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    let a := radiusMark J R true
    let c := radiusMark J R false
    let M := num 200*q*(J+num 8)*(J+num 8)
    (Γ ⊢[PRAAx] f₁ ≐ qmul g₁ (linearProduct (selectedRoots J R a true) (diskCount J R a true) qzero)) →
    (Γ ⊢[PRAAx] lower f₁ one (num 8)) →
    (Γ ⊢[PRAAx] bounded g₁ M one) →
    (Γ ⊢[PRAAx] f₂ ≐ qmul g₂ (linearProduct (selectedRoots J R c false) (diskCount J R c false) qzero)) →
    (Γ ⊢[PRAAx] lower f₂ one (num 8)) →
    (Γ ⊢[PRAAx] bounded g₂ M one) →
    let b := findMark q J R a c
    Γ ⊢[PRAAx] le b (reportHeightDivisions R) ⋏ eligible q J R a c b := by
  intro a c M he₁ hf₁ hg₁ he₂ hf₂ hg₂
  exact find_mark_of_disk_power_bounds q J R a c hq
    (computed_count_power_of_center q J R f₁ g₁ true he₁ hf₁ hg₁)
    (computed_count_power_of_center q J R f₂ g₂ false he₂ hf₂ hg₂)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalMarkOfCenters
