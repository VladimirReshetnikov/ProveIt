import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Kernel.RetainedKernelPolynomialBuffer

/-! # Remove the interior pole using the actual stored kernel polynomial -/

set_option autoImplicit false
set_option maxHeartbeats 470000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedKernelSyntheticRegular

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open LeanProofs.IPRA.Probability.Variance (ad)
open GaussianRationalHorner (evaluate qmul horner_canonical qmul_canonical)
open GaussianRationalMetric (qsub bounded distanceBounded)
open GaussianRationalReciprocal (qone reciprocal)
open GaussianRationalSyntheticDivision
  (quotient division_evaluation qmul_congr qsub_congr qadd_sub_cancel)
open GaussianRationalPowerAlgebra (swap_last qmul_commutative)
open GaussianReciprocalHorner (qadd_commutative qmul_one_right)
open GaussianRationalLowerBounds (lower inverse_bound reciprocal_identity_of_lower)
open GaussianRationalRoundedPower (distance_mul_left)
open GaussianNamedDifference (difference_distance)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianCoefficientNameBounds (unit unit_positive)
open RetainedHorizontalContourGeometry (point)
open RetainedHorizontalContourKernel (kernel)
open RetainedKernelNumeratorPolynomial (requiredClock)
open RetainedKernelPolynomialBuffer (buffer degree buffer_length kernel_against_buffer)
open RetainedRightContourKernelError (phaseBudget)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Exact cancellation of the distinct evaluation point and root in the
difference of two evaluations of the same stored polynomial. -/
theorem quotient_of_evaluations (C N z w A B : PTm n)
    (hC : Γ ⊢[PRAAx] length C ≐ succ N)
    (ha : Γ ⊢[PRAAx] le one A) (hb : Γ ⊢[PRAAx] le one B)
    (gap : Γ ⊢[PRAAx] lower (qsub z w) A B) :
    Γ ⊢[PRAAx] qmul (qsub (evaluate C z) (evaluate C w)) (reciprocal (qsub z w)) ≐
      evaluate (quotient C w N) z := by
  let δ := qsub z w
  let U := evaluate (quotient C w N) z
  let T := evaluate C w
  let G := reciprocal δ
  have d : Γ ⊢[PRAAx] qsub (evaluate C z) T ≐ qmul δ U :=
    (qsub_congr ((division_evaluation C w z N hC).eqTrans (qadd_commutative _ _)) (.eqRefl _)).eqTrans
      (qadd_sub_cancel T (qmul δ U) (qmul_canonical _ _))
  have cancel := reciprocal_identity_of_lower δ A B ha hb gap
  exact (qmul_congr d (.eqRefl G)).eqTrans ((swap_last δ U G).eqTrans
    ((qmul_congr cancel (.eqRefl _)).eqTrans
      ((qmul_commutative qone U).eqTrans (qmul_one_right U (horner_canonical _ _ _)))))

def sampleGuard (p K B V H x S a b : PTm n) : Fm PTm n :=
  le one S ⋏
  (le S (num 4*x) ⋏
  (le x (two*S) ⋏
  (le (x+S) (H*S) ⋏
  (le (ad b a) (H*S) ⋏
  (bounded (point x S a b) V one ⋏ le (requiredClock p B V S) K)))))

private theorem kernel_error (p K B V H y h x S a b : PTm n)
    (hy : Γ ⊢[PRAAx] le one y) (hh : Γ ⊢[PRAAx] le one h) (hB : Γ ⊢[PRAAx] le (y+h) (unit B))
    (guard : Γ ⊢[PRAAx] sampleGuard p K B V H x S a b) :
    Γ ⊢[PRAAx] distanceBounded (kernel K y h x S a b)
      (evaluate (buffer p B V H y h) (point x S a b)) (num 83*phaseBudget y h) (unit p) := by
  exact kernel_against_buffer p K B V H y h x S a b hy hh hB guard.andE₁ guard.andE₂.andE₁
    guard.andE₂.andE₂.andE₁ guard.andE₂.andE₂.andE₂.andE₁ guard.andE₂.andE₂.andE₂.andE₂.andE₁
    guard.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁ guard.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂

/-- A literal original regular quotient is quantitatively approximated by
the ordinary Horner value of the returned synthetic quotient. The analytic
pole is removed inside the finite arithmetic. -/
theorem kernel_regular_against_quotient (p K B V H y h x S a b X T A D G E : PTm n)
    (hy : Γ ⊢[PRAAx] le one y) (hh : Γ ⊢[PRAAx] le one h) (hB : Γ ⊢[PRAAx] le (y+h) (unit B))
    (hq : Γ ⊢[PRAAx] sampleGuard p K B V H x S a b)
    (hr : Γ ⊢[PRAAx] sampleGuard p K B V H X T A D)
    (hG : Γ ⊢[PRAAx] le one G) (hE : Γ ⊢[PRAAx] le one E)
    (gap : Γ ⊢[PRAAx] lower (qsub (point x S a b) (point X T A D)) G E) :
    let z := point x S a b
    let w := point X T A D
    let C := buffer p B V H y h
    let N := degree p B V H
    Γ ⊢[PRAAx] distanceBounded (qmul (qsub (kernel K y h x S a b) (kernel K y h X T A D))
      (reciprocal (qsub z w))) (evaluate (quotient C w N) z)
      (num 166*E*phaseBudget y h) (G*unit p) := by
  let z := point x S a b
  let w := point X T A D
  let C := buffer p B V H y h
  let N := degree p B V H
  let g := reciprocal (qsub z w)
  let u := qsub (kernel K y h x S a b) (kernel K y h X T A D)
  let v := qsub (evaluate C z) (evaluate C w)
  have d := difference_distance _ _ _ _ _ _ _ (unit_positive p)
    (kernel_error p K B V H y h x S a b hy hh hB hq)
    (kernel_error p K B V H y h X T A D hy hh hB hr)
  have hg := inverse_bound _ _ _ hG hE gap
  have e := (qmul_commutative g v).eqTrans
    (quotient_of_evaluations C N z w G E (buffer_length p B V H y h) hG hE gap)
  exact distance_congr (qmul_commutative g u) e (by ipra_ring) (.eqRefl _)
    (distance_mul_left hG (unit_positive p) hg d)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedKernelSyntheticRegular
