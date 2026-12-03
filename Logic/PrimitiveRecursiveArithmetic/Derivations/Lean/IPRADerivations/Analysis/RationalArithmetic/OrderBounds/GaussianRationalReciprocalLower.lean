import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianRationalLowerBounds

/-! # Lower norm bounds for the actual Gaussian rational quotient -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianRationalReciprocalLower

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.PhiLower (le_mul_mono)
open GaussianRationalMetric (bounded bounded_to_cleared)
open GaussianRationalReciprocal
  (reciprocal reciprocal_represents normNumerator inverseNumerator norm_conjugate conjugate)
open GaussianRationalHorner (qmul)
open GaussianRationalL1 (rawGaussian rawDen raw_den_positive raw_represents)
open GaussianRationalLowerBounds (lower lower_from_representation product_lower)
open ComplexLogarithmRemainder (normSq normSq_scale)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- For a nonzero rational Gaussian point with norm at most (A/B),
the literal conjugate-over-norm reciprocal has norm at least (B/A). -/
theorem inverse_lower (q A B : PTm n)
    (hA : Γ ⊢[PRAAx] le one A) (hB : Γ ⊢[PRAAx] le one B)
    (hN : Γ ⊢[PRAAx] le one (normNumerator q)) (h : Γ ⊢[PRAAx] bounded q A B) :
    Γ ⊢[PRAAx] lower (reciprocal q) B A := by
  let N := normNumerator q
  let E := rawDen q
  have cleared := bounded_to_cleared q (rawGaussian q) E A B (raw_den_positive q) hB
    (raw_represents q) h
  have normEq : Γ ⊢[PRAAx] normSq (inverseNumerator q) ≐ E*E*N :=
    (normSq_scale E (conjugate (rawGaussian q))).eqTrans
      (congrMul (.eqRefl _) (norm_conjugate _))
  apply lower_from_representation _ _ N B A hN hA (reciprocal_represents q hN)
  have mult := le_mul_mono cleared (le_refl (Γ := Γ) N)
  have source : Γ ⊢[PRAAx] (B*B*normSq (rawGaussian q))*N ≐ B*B*(N*N) := by
    change Γ ⊢[PRAAx] (B*B*N)*N ≐ B*B*(N*N)
    ipra_ring
  have target : Γ ⊢[PRAAx] (A*A*(E*E))*N ≐ A*A*normSq (inverseNumerator q) :=
    (by ipra_ring : Γ ⊢[PRAAx] (A*A*(E*E))*N ≐ A*A*(E*E*N)).eqTrans
      (congrMul (.eqRefl _) normEq.eqSymm)
  exact le_congr source target mult

/-- A lower numerator bound and an upper bound on a nonzero denominator
give the full rational lower bound on the quotient. -/
theorem quotient_lower (x y A B C D : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hC : Γ ⊢[PRAAx] le one C) (hD : Γ ⊢[PRAAx] le one D)
    (hy : Γ ⊢[PRAAx] le one (normNumerator y))
    (hx : Γ ⊢[PRAAx] lower x A B) (cap : Γ ⊢[PRAAx] bounded y C D) :
    Γ ⊢[PRAAx] lower (qmul x (reciprocal y)) (A*D) (B*C) :=
  product_lower _ _ A B D C hB hC hx (inverse_lower y C D hC hD hy cap)

end LeanProofs.IPRA.Analysis.GaussianRationalReciprocalLower
