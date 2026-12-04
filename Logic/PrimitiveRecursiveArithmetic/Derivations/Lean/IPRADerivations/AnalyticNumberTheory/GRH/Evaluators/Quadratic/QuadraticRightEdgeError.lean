import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quadratic.QuadraticTaylorRightContour
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Right.OneSidedRightEdgeError

/-!
# The paid right edge for the quadratic split

The actual split and right-box certificate supply the pointwise error
used by the original Euler-line kernel and binary integration budget.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.QuadraticRightEdgeError

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open StandardGaussian (readGaussian)
open QuadraticTaylorSplit (reportPolynomial reportRoots leading)
open QuadraticTaylorRightContour (precision certified_log_derivative)
open QuadraticCharacterReading (character)
open QuadraticRightBoxGrid (GridCertified)
open ComplexQuarticBoxCover (InBox)
open QuarticTaylorContour (cutoff_lt_two)
open OneSidedRightEdgeError (rightErrorStage right_error_of_pointwise)
open OneSidedPerronInversion (eulerPoint eulerPoint_re eulerPoint_im)
open OneSidedHorizontalError (smoothingKernel)
open OneSidedLocalMajorant (phi)
open scoped Interval

variable {n : ℕ}

/-- The actual quadratic split pays the original right-side smoothing
error strictly below one whenever its finite box certificate passes. -/
theorem report_right_error (q J L H D Y : PTm n) (e : Fin n → ℕ) {y h T : ℝ}
    (hy : 0 < y) (hh : 0 < h) (hY : (termValue Y e : ℝ) = y+h)
    (hT : 0 ≤ T) (hTJ : T ≤ (termValue J e : ℝ)+1) (hTH : T ≤ (termValue H e : ℝ))
    (hq : Nat.Prime (termValue q e)) (hq₂ : termValue q e ≠ 2)
    (hL : 0 < termValue L e) (hD : 0 < termValue D e) (hHJ : termValue H e ≤ termValue J e+8)
    (hc : GridCertified (termValue q e) (termValue J e) (termValue L e) (termValue H e) (termValue D e)) :
    letI : NeZero (termValue q e) := ⟨hq.ne_zero⟩
    let s := rightErrorStage J Y
    let k := precision q J D s
    let R := reportRoots q J k
    let ids := Finset.range (termValue (length R) e)
    let α := fun i => readGaussian (entry R (num i)) e
    let lead := readGaussian (leading q J k) e
    let F := (character (termValue q e) hq).LFunction
    let K := smoothingKernel y (termValue Y e) h
    ‖∫ t in -T..T, (phi ids α lead 0 (eulerPoint t)+deriv F (eulerPoint t)/F (eulerPoint t)) *
      K (eulerPoint t)‖ < 1 := by
  letI : NeZero (termValue q e) := ⟨hq.ne_zero⟩
  let s := rightErrorStage J Y
  let k := precision q J D s
  let R := reportRoots q J k
  let ids := Finset.range (termValue (length R) e)
  let α := fun i => readGaussian (entry R (num i)) e
  let lead := readGaussian (leading q J k) e
  let P := reportPolynomial q J k e
  let F := (character (termValue q e) hq).LFunction
  apply right_error_of_pointwise J Y e hy hh hY hT hTJ
    (fun z => phi ids α lead 0 z+deriv F z/F z)
  intro t ht
  have hb : InBox (termValue L e) (termValue H e) (eulerPoint t) := by
    refine ⟨?_,?_,?_⟩
    · rw [eulerPoint_re]
      exact (cutoff_lt_two _ hL).le
    · rw [eulerPoint_re]
      norm_num
    · rw [eulerPoint_im]
      exact ht.trans hTH
  have hcmp := (certified_log_derivative q J L H D s e hq hq₂ hL hD hHJ hc hb).2
  have hϕ : phi ids α lead 0 (eulerPoint t) =
      -(P.derivative.eval (eulerPoint t)/P.eval (eulerPoint t)) := by
    rw [phi,zero_div,AddZeroClass.add_zero,logDeriv_apply]
    change -(deriv (fun w => P.eval w) (eulerPoint t)/P.eval (eulerPoint t)) =
      -(P.derivative.eval (eulerPoint t)/P.eval (eulerPoint t))
    rw [Polynomial.deriv]
  rw [hϕ,neg_add_eq_sub,norm_sub_rev]
  exact hcmp

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.QuadraticRightEdgeError
