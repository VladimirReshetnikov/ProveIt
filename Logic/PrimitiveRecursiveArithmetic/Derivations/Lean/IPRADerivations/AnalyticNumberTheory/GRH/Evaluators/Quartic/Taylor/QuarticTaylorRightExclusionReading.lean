import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.Taylor.QuarticTaylorRightContour
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.Taylor.QuarticTaylorRightExclusion

/-!
# Closed right-box exclusion for the literal quartic output

The certified grid supplies the analytic sentinel equation in the
standard model. Unroll that equation at the given numerals and use
the arithmetic scan equivalence to recover the whole bounded
exclusion formula in iPRA.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.QuarticTaylorRightExclusionReading

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open ComplexQuarticBoxCover (GridCertified)
open QuarticTaylorDiskProgram (reportRoots)
open QuarticTaylorRightContour (read_scan_exhausts)
open QuarticTaylorRightExclusion (rightBoxExclusion prove_exclusion_at_numerals)
open QuarticTaylorRightScan (precision scan scan_at)

set_option autoImplicit false

variable {n : ℕ}

/-- A certified grid gives closed iPRA exclusion for the actual root output at these numerals. -/
theorem prove_report_right_box_exclusion_at_numerals (m J L H D s : PTm n) (e : Fin n → ℕ)
    (hm : Nat.Prime (4 * termValue m e + 1)) (hL : 0 < termValue L e)
    (hD : 0 < termValue D e) (hHJ : termValue H e ≤ termValue J e + 8)
    {stages radii}
    (certified : GridCertified (termValue m e) (termValue L e) (termValue H e) (termValue D e) stages radii) :
    let R := reportRoots m J (precision m J D s)
    let σ : Fin n → PTm 0 := fun i => num (e i)
    ([] : List (Fm PTm 0)) ⊢[PRAAx] rightBoxExclusion
      (Syn.subst σ R) (Syn.subst σ L) (Syn.subst σ H) := by
  intro R σ
  have sentinel : termValue (scan R L H) e = termValue (length R) e :=
    (StandardArithmetic.eval_eq e (scan_at (Γ := []) R L H)).symm.trans
      (read_scan_exhausts m J L H D s e hm hL hD hHJ certified)
  exact prove_exclusion_at_numerals R L H e sentinel

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.QuarticTaylorRightExclusionReading
