import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalReportCharge
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalCostFold

/-! # Original horizontal budget with a computed enclosure of the report charge -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalExactChargeBudget

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open RetainedHorizontalReportCharge (denominator lowerNumerator upperNumerator charge_enclosure)
open RetainedHorizontalCostFold (signedCostBudget signed_cost_budget_sound picked)
open RetainedRectangleRootSelection (physicalRoot)
open OneSidedHorizontalMesh (height horizontalDivisions)
open OneSidedHorizontalMean (horizontalCost)
open OneSidedLeftMesh (safetyRadius)

variable {n : ℕ}

/-- Both masked sums and the enclosing rational charge are computed by the
budget, from the original mark, disk radii, and three precision parameters. -/
def budget (q J R a c b Q W P : PTm n) : Fm PTm n :=
  signedCostBudget J R a c b Q W (denominator q J P) (lowerNumerator q J P) (upperNumerator q J P)

theorem budget_sound (q J R a c b Q W P : PTm n) (e : Fin n → ℕ)
    (hq : 0 < termValue q e) (hQ : 0 < termValue Q e) (hW : 0 < termValue W e)
    (hP : 0 < termValue P e)
    (accepted : naturalTerms.Holds (budget q J R a c b Q W P) e) :
    let n := termValue (length R) e
    let T := height (termValue J e) (horizontalDivisions n) (termValue b e)
    let α := fun j => physicalRoot (entry R (num j)) J e
    let d := Real.log (1600*(termValue q e : ℝ)*((termValue J e : ℝ)+8)^2)
    horizontalCost (picked J R a true e) α d (safetyRadius n) T +
      horizontalCost (picked J R c false e) α d (safetyRadius n) (-T) ≤ 7200*d := by
  intro rootCount T α d
  have charge := charge_enclosure q J P e hq hP
  exact signed_cost_budget_sound J R a c b Q W (denominator q J P)
    (lowerNumerator q J P) (upperNumerator q J P) e d hQ hW (Nat.cast_pos.mp charge.1)
    charge.2.1 charge.2.2.1 accepted

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalExactChargeBudget
