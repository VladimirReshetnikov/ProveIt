import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalDiskArea
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalComputedReflectedCenter
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalScoreEnvelope
import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Certificates.RetainedDiskCountCharge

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
open GaussianRationalHorner (qmul qzero evaluate)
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

open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open CountedDiskCauchyUnitCircle (unitCircleCap)
open RetainedHorizontalReflectedCenter (sourceFactorization)
open RetainedHorizontalComputedReflectedCenter (computed_count_power_of_circle)

/-- The original selected factorization and norm bounds in one normalized
source disk, before forming its reflected remainder. -/
def sourceCircle (q J R P C d : PTm n) (top : Bool) : Fm PTm n :=
  let a := radiusMark J R top
  let N := diskCount J R a top
  let A := selectedRoots J R a top
  (length C ≐ succ d) ⋏
    (sourceFactorization P C A N ⋏
      ((evaluate P qzero ≐ qmul (evaluate C qzero) (linearProduct A N qzero)) ⋏
        (unitCircleCap P (num 200*q*(J+num 8)*(J+num 8)) ⋏ lower (evaluate P qzero) one (num 8))))

/-- The original search succeeds in iPRA once the actual source
polynomials on the two normalized disks have their circle and center
certificates. The exact reflected cap is derived from the circle. -/
theorem computed_mark_of_source_circles (q J R P₁ C₁ d₁ P₂ C₂ d₂ : PTm n)
    (hq : Γ ⊢[PRAAx] le one q)
    (h₁ : Γ ⊢[PRAAx] sourceCircle q J R P₁ C₁ d₁ true)
    (h₂ : Γ ⊢[PRAAx] sourceCircle q J R P₂ C₂ d₂ false) :
    let a := radiusMark J R true
    let c := radiusMark J R false
    let b := findMark q J R a c
    Γ ⊢[PRAAx] le b (reportHeightDivisions R) ⋏ eligible q J R a c b := by
  intro a c b
  have top := computed_count_power_of_circle q J R P₁ C₁ d₁ true h₁.andE₁
    h₁.andE₂.andE₁ h₁.andE₂.andE₂.andE₁ h₁.andE₂.andE₂.andE₂.andE₁ h₁.andE₂.andE₂.andE₂.andE₂
  have bottom := computed_count_power_of_circle q J R P₂ C₂ d₂ false h₂.andE₁
    h₂.andE₂.andE₁ h₂.andE₂.andE₂.andE₁ h₂.andE₂.andE₂.andE₂.andE₁ h₂.andE₂.andE₂.andE₂.andE₂
  exact find_mark_of_disk_power_bounds q J R a c hq top bottom

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalMarkOfCenters
