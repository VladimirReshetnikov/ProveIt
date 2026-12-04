import IPRADerivations.AnalyticNumberTheory.GRH.Euler.RightLine.RetainedRightCofinalCosts
import IPRADerivations.AnalyticNumberTheory.GRH.Euler.PrimePowers.RetainedEulerSummedConvolution

/-! The common radius in the original refined right-edge endpoint is paid by four scalar inequalities. -/

set_option autoImplicit false
set_option maxHeartbeats 670000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRightCofinalRadius

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit)
open RetainedEulerSummedConvolution (rowBudget)
open RetainedRightCofinalCosts (clockCost meshCost observationCost)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Each of the four separate costs pays a quarter of the requested
radius. Cross multiplication gives exactly the cost of the scheduled
Taylor-to-Euler theorem at the common original denominator. -/
theorem scheduled_radius_paid (s D X B Y p u Ct Cr M : PTm n)
    (hObs : Γ ⊢[PRAAx] le (observationCost D Ct Cr*unit (s+two)) (unit u))
    (hMesh : Γ ⊢[PRAAx] le (meshCost B M*unit (s+two)) D)
    (hClock : Γ ⊢[PRAAx] le (clockCost D X B*unit (s+two)) (unit p))
    (hRect : Γ ⊢[PRAAx] le (num 867*B*unit (s+two)) (num 256*Y)) :
    let P := unit p
    let U := unit u
    let V := num 256*Y
    let E := D*P
    let W := V*(P*P)
    let phase := num 32*(B*B)*P+(num 32*D+num 4*(B+num 6))*D
    let conv := num 867*B*(P*P)+(X*rowBudget X B p p)*V
    let taylor := (two*D*Ct)*D+M*U
    let raw := (two*D*Cr)*(E*W)+(phase*W+conv*E)*U
    Γ ⊢[PRAAx] le ((taylor*(E*W)+raw*D)*unit s) (D*(E*W)*U) := by
  intro P U V E W phase conv taylor raw
  let A := taylor*(E*W)+raw*D
  let N := D*(E*W)*U
  have obs := mul_le_mul_right (D*(E*W)) hObs
  have mesh := mul_le_mul_right ((E*W)*U) hMesh
  have clock := mul_le_mul_right (D*D*W*U) hClock
  have rect := mul_le_mul_right (D*E*(P*P)*U) hRect
  have total : Γ ⊢[PRAAx] le (A*unit (s+two)) (num 4*N) :=
    le_congr
      (by dsimp only [A,raw,taylor,phase,conv,rowBudget,observationCost,meshCost,clockCost,E,W,V,P,U]; ipra_ring)
      (by dsimp only [N,E,W,V,P,U]; ipra_ring)
      (Common.add_le_add (Common.add_le_add obs mesh) (Common.add_le_add clock rect))
  have unitQuad : Γ ⊢[PRAAx] unit (s+two) ≐ unit s*num 4 := pw_add_numeral 2 2 s
  exact Common.mul_cancel_le (Common.one_le_succ (num 3))
    (le_congr ((congrMul (.eqRefl A) unitQuad).eqTrans (by dsimp only [A]; ipra_ring)) (.eqRefl _) total)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRightCofinalRadius
