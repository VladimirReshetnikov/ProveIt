import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Ideal.Quotient.Basic

/-! A finite Smith factorization at one digit beyond the exponents
recovers the exact image condition over the local integral ring. -/

noncomputable section

namespace New

open Matrix

set_option autoImplicit false

variable {O I : Type*} [CommRing O] [Fintype I] [DecidableEq I]

private theorem unit_of_residue_unit (p x : O) (proper : ¬IsUnit p)
    (uniformizer : ∀ y : O, ¬IsUnit y → p ∣ y)
    (unit : IsUnit (Ideal.Quotient.mk (Ideal.span {p}) x)) : IsUnit x := by
  let J := Ideal.span {p}
  have notTop : J ≠ ⊤ := by
    intro h
    apply proper
    rw [isUnit_iff_dvd_one, ← Ideal.mem_span_singleton]
    change (1 : O) ∈ J
    rw [h]
    exact Submodule.mem_top
  let : Nontrivial (O ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr notTop
  by_contra h
  have zero : Ideal.Quotient.mk J x = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (uniformizer x h))
  exact not_isUnit_zero (zero ▸ unit)

private theorem corrected_row_factor (p : O) (a e : ℕ) (Z N : O)
    (bound : a ≤ e)
    (same : Ideal.Quotient.mk (Ideal.span {p^(e+1)}) Z =
      Ideal.Quotient.mk (Ideal.span {p^(e+1)}) (p^a*N)) :
    ∃ V : O, Z = p^a*V ∧ Ideal.Quotient.mk (Ideal.span {p}) V = Ideal.Quotient.mk (Ideal.span {p}) N := by
  have zero := sub_eq_zero.mpr same
  rw [← map_sub, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at zero
  obtain ⟨w, hw⟩ := zero
  let t := e-a
  have hexp : e+1 = a+(t+1) := by omega
  have eq : Z = p^a*N + p^(e+1)*w := by
    have h := sub_eq_iff_eq_add.mp hw
    simpa only [add_comm] using h
  refine ⟨N+p^(t+1)*w, ?_, ?_⟩
  · rw [eq, hexp, pow_add p a, mul_add, mul_assoc]
  · let Q := Ideal.Quotient.mk (Ideal.span {p})
    have vanish : Q p = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
    change Q (N+p^(t+1)*w) = Q N
    simp only [pow_succ, map_add, map_mul, vanish, mul_zero, add_zero, zero_mul]

omit [DecidableEq I] in
private theorem permuted_mulVec (B : Matrix I I O) (σ : Equiv.Perm I) (x : I → O) :
    (B.submatrix id σ) *ᵥ x = B *ᵥ (fun j => x (σ.symm j)) :=
  Matrix.submatrix_mulVec_equiv B x id σ

/-- Lift the literal left projection and normalized reordered minor
from a finite ring certificate. The recovered integral factors are
congruent to the supplied factors modulo the same uniformizer. -/
theorem smith_projection_of_residue_factorization (p : O) (e : ℕ)
    (B G N : Matrix I I O) (σ : Equiv.Perm I) (E : I → ℕ)
    (proper : ¬IsUnit p) (uniformizer : ∀ x : O, ¬IsUnit x → p ∣ x)
    (bounds : ∀ i, E i ≤ e)
    (unitG : IsUnit ((Ideal.Quotient.mk (Ideal.span {p})).mapMatrix G).det)
    (unitN : IsUnit ((Ideal.Quotient.mk (Ideal.span {p})).mapMatrix N).det)
    (product : (Ideal.Quotient.mk (Ideal.span {p^(e+1)})).mapMatrix (G * B.submatrix id σ) =
      (Ideal.Quotient.mk (Ideal.span {p^(e+1)})).mapMatrix (diagonal (fun i => p^(E i)) * N)) :
    ∃ g : (Matrix I I O)ˣ, g⁻¹.val = G ∧
      ∀ x : I → O, x ∈ B.mulVecLin.range ↔ ∀ j, p^(E j) ∣ (g⁻¹.val *ᵥ x) j := by
  classical
  let Q := Ideal.Quotient.mk (Ideal.span {p})
  let R := Ideal.Quotient.mk (Ideal.span {p^(e+1)})
  let Bσ := B.submatrix id σ
  let D := diagonal (fun i => p^(E i))
  have rows (i j : I) : R ((G * Bσ) i j) = R (p^(E i)*N i j) := by
    have eq := congrFun (congrFun product i) j
    change R ((G * Bσ) i j) = R ((D*N) i j) at eq
    simpa only [D, diagonal_mul] using eq
  choose factors exactV congrV using fun i j => corrected_row_factor p (E i) e ((G * Bσ) i j) (N i j) (bounds i) (rows i j)
  let V : Matrix I I O := Matrix.of factors
  have exactProduct : G * Bσ = D * V := by
    ext i j
    rw [show (D * V) i j = p^(E i)*V i j from diagonal_mul _ _ _ _ ]
    exact exactV i j
  have sameV : Q.mapMatrix V = Q.mapMatrix N := by
    ext i j
    exact congrV i j
  have hG := unit_of_residue_unit p G.det proper uniformizer ((Q.map_det G).symm ▸ unitG)
  have hV := unit_of_residue_unit p V.det proper uniformizer
    ((Q.map_det V).symm ▸ (sameV.symm ▸ unitN))
  obtain ⟨u, hu⟩ := (Matrix.isUnit_iff_isUnit_det G).mpr hG
  obtain ⟨v, hv⟩ := (Matrix.isUnit_iff_isUnit_det V).mpr hV
  refine ⟨u⁻¹, by simpa only [inv_inv] using hu, ?_⟩
  intro x
  simp only [inv_inv, hu]
  constructor
  · rintro ⟨y, rfl⟩ j
    change p^(E j) ∣ (G *ᵥ (B *ᵥ y)) j
    let z := fun j => y (σ j)
    have permuted : Bσ *ᵥ z = B *ᵥ y := by
      change (B.submatrix id σ) *ᵥ z = B *ᵥ y
      rw [permuted_mulVec]
      congr 1
      funext l
      simp [z]
    rw [← permuted, mulVec_mulVec, exactProduct, ← mulVec_mulVec, mulVec_diagonal]
    exact dvd_mul_right _ _
  · intro hx
    choose w hw using hx
    have diag : D *ᵥ w = G *ᵥ x := funext fun j => by
      simpa only [D, mulVec_diagonal] using (hw j).symm
    let z := v⁻¹.val *ᵥ w
    have cancelV : V * v⁻¹.val = 1 := by rw [← hv]; exact congrArg Units.val (mul_inv_cancel v)
    have cancelG : u⁻¹.val * G = 1 := by rw [← hu]; exact congrArg Units.val (inv_mul_cancel u)
    have restore : V *ᵥ z = w := by simp only [z, mulVec_mulVec, cancelV, one_mulVec]
    have solved : G *ᵥ (Bσ *ᵥ z) = G *ᵥ x := by
      rw [mulVec_mulVec, exactProduct, ← mulVec_mulVec, restore, diag]
    have same := congrArg (fun y => u⁻¹.val *ᵥ y) solved
    simp only [mulVec_mulVec, ← Matrix.mul_assoc, cancelG, one_mul, one_mulVec] at same
    refine ⟨fun j => z (σ.symm j), ?_⟩
    change B *ᵥ (fun j => z (σ.symm j)) = x
    exact (permuted_mulVec B σ z).symm.trans same

/-- Both inverse certificates can be supplied at the exact original
prime-power precision. The finite factorization keeps the same rows
and column permutation. -/
theorem smith_projection_of_paid_residue_factorization (p : O) (e : ℕ)
    (B G N : Matrix I I O) (σ : Equiv.Perm I) (E : I → ℕ)
    (proper : ¬IsUnit p) (uniformizer : ∀ x : O, ¬IsUnit x → p ∣ x)
    (bounds : ∀ i, E i ≤ e)
    (unitG : IsUnit ((Ideal.Quotient.mk (Ideal.span {p^(e+1)})).mapMatrix G).det)
    (unitN : IsUnit ((Ideal.Quotient.mk (Ideal.span {p^(e+1)})).mapMatrix N).det)
    (product : (Ideal.Quotient.mk (Ideal.span {p^(e+1)})).mapMatrix (G * B.submatrix id σ) =
      (Ideal.Quotient.mk (Ideal.span {p^(e+1)})).mapMatrix (diagonal (fun i => p^(E i)) * N)) :
    ∃ g : (Matrix I I O)ˣ, g⁻¹.val = G ∧
      ∀ x : I → O, x ∈ B.mulVecLin.range ↔ ∀ j, p^(E j) ∣ (g⁻¹.val *ᵥ x) j := by
  let Q := Ideal.Quotient.mk (Ideal.span {p})
  let R := Ideal.Quotient.mk (Ideal.span {p^(e+1)})
  have divides : p ∣ p^(e+1) := ⟨p^e, by rw [pow_succ, mul_comm]⟩
  have subset : Ideal.span {p^(e+1)} ≤ Ideal.span {p} := Ideal.span_singleton_le_span_singleton.mpr divides
  let lower := Ideal.Quotient.lift (Ideal.span {p^(e+1)}) Q
    (fun _ ha => Ideal.Quotient.eq_zero_iff_mem.mpr (subset ha))
  have reduce (X : Matrix I I O) (h : IsUnit (R.mapMatrix X).det) : IsUnit (Q.mapMatrix X).det := by
    rw [← Q.map_det]
    exact ((R.map_det X).symm ▸ h : IsUnit (R X.det)).map lower
  exact smith_projection_of_residue_factorization p e B G N σ E proper uniformizer bounds (reduce G unitG)
    (reduce N unitN) product

end New

end
