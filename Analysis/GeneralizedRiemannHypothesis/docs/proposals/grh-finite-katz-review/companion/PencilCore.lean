import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic.Abel

/-! Algebraic components of the affine-pencil block-rigidity argument. -/
namespace PencilCore
open Polynomial

/-- Every factor of a polynomial attaining its total degree in coordinate i has
    the same property. Apply this to the two axes of the determinant pencil. -/
theorem fullDegree_factor {k I : Type*} [Field k] (i : I)
    {p q : MvPolynomial I k} (hp : p ≠ 0) (hq : q ≠ 0)
    (h : (p*q).degreeOf i = (p*q).totalDegree) :
    p.degreeOf i = p.totalDegree := by
  classical
  have hl := MvPolynomial.degreeOf_le_totalDegree p i
  have hr := MvPolynomial.degreeOf_le_totalDegree q i
  have hsub := MvPolynomial.degreeOf_mul_le i p q
  rw [h, MvPolynomial.totalDegree_mul_of_isDomain hp hq] at hsub
  omega

/-- Right evaluation kills right multiples of the monic matrix pencil
    tI-U, even when the coefficients of H do not commute with U. -/
theorem right_pencil_evaluation {A : Type*} [Ring A] (H : A[X]) (U : A) :
    (H * (X - C U)).eval₂ (RingHom.id A) U = 0 := by
  rw [mul_sub, eval₂_sub, eval₂_mul_X, eval₂_mul_C']
  · simp
  · exact Commute.refl U

/-- Over polynomial matrices, z is a central non-zero-divisor.
    From zV = q(U)(U-c) one obtains the compressed specialization.
    P is the constant eigenprojection, res sends z to zero. -/
theorem block_specialization {A A₀ : Type*} [Ring A] [Ring A₀]
    (res : A →+* A₀) (z V Q U c B P : A)
    (reg : Function.Injective (z * ·)) (central : Commute Q z)
    (factor : z * V = Q * (U - c)) (column : (U - c) * P = z * (B * P)) :
    res V * res P = res Q * (res B * res P) := by
  have h : V * P = Q * (B * P) := reg <| calc
    z * (V * P) = Q * ((U - c) * P) := by simp [← mul_assoc, factor]
    _ = z * (Q * (B * P)) := by rw [column, ← mul_assoc, central.eq, mul_assoc]
  simpa using congrArg res h

/-- A block preserved by A and B and their equality there remains so for
    every power. This transfers the block specialization to Krylov powers. -/
theorem block_powers {A : Type*} [Monoid A] (V W P : A) (h : V * P = P * W)
    (j : ℕ) : V^j * P = P * W^j := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ, mul_assoc, h, ← mul_assoc, ih, mul_assoc, ← pow_succ]

/-- For U(z) = C₀ + zB and (C₀-a)P=0, the linear coefficient in the
    i-column of Q(z)(U(z)-a) is Q(0)BP.  Here Q may have arbitrary
    noncommuting matrix coefficients. -/
theorem affine_column {A : Type*} [Ring A] (C₀ B a P : A)
    (hP : C₀ * P = a * P) (Q : A[X]) :
    (Q * (C C₀ + C B * X - C a)).coeff 1 * P = Q.coeff 0 * (B * P) := by
  have hc : (C C₀ + C B * X - C a) * C P = C (B*P) * X := by
    rw [sub_mul, add_mul, ← map_mul, hP, map_mul,
      mul_assoc (C B), @X_mul _ _ (C P), ← mul_assoc, ← map_mul]
    abel_nf
    rw [map_mul]
  calc
    _ = ((Q*(C C₀ + C B * X - C a))*C P).coeff 1 := (coeff_mul_C ..).symm
    _ = ((Q * C (B*P))*X).coeff 1 := by rw [mul_assoc, hc, ← mul_assoc]
    _ = _ := by simp

end PencilCore

#print axioms PencilCore.fullDegree_factor
#print axioms PencilCore.right_pencil_evaluation
#print axioms PencilCore.block_specialization
#print axioms PencilCore.block_powers
#print axioms PencilCore.affine_column
