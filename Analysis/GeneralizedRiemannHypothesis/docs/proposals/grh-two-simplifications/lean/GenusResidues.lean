import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith

/-!
The matrix residue argument for a fixed Gram matrix. The variable S can be the
subring of matrices with integral finite-adele entries. Source-specific
identifications of the finite discriminant module are outside this module.
-/

namespace GenusResidues

variable {R : Type*} [Ring R]

/-- If the inverse frames have the same integral residue, the transition is integral. -/
theorem integral_transition (S : Subring R) (A B : Rˣ) (hB : (B : R) ∈ S)
    (hres : ((↑(A⁻¹) : R) - ↑(B⁻¹)) ∈ S) : (B : R) * ↑(A⁻¹) ∈ S := by
  have h := S.add_mem (S.mul_mem hB hres) S.one_mem
  simpa [mul_sub] using h

/-- Clearing the common Gram matrix identifies the inverse-frame difference
with an integral difference whenever the cleared vectors differ by G times
an integral matrix. -/
theorem integral_of_same_cleared_residue (S : Subring R) (G : Rˣ) (x y : R)
    (h : ∃ z ∈ S, (G : R) * x - (G : R) * y = (G : R) * z) : x - y ∈ S := by
  obtain ⟨z, hz, heq⟩ := h
  have heq' := congrArg (fun t : R => (↑(G⁻¹) : R) * t) heq
  have hxy : x - y = z := by simpa [mul_sub, ← mul_assoc] using heq'
  rwa [hxy]

/-- Left multiplication by an integral Gram matrix on the additive group of
integral matrices. Its range is the column-lattice relation in every column. -/
def gramMul (S : Subring R) (G : Rˣ) (hG : (G : R) ∈ S) : S →+ S where
  toFun z := ⟨(G : R) * z, S.mul_mem hG z.property⟩
  map_zero' := Subtype.ext (mul_zero _)
  map_add' x y := Subtype.ext (mul_add (G : R) (x : R) (y : R))

/-- The cleared inverse, regarded as an element of the additive quotient of
integral matrices by Gram multiples. When G=A* A, its representative is A*. -/
def frameCode (S : Subring R) (G : Rˣ) (hG : (G : R) ∈ S)
    (A : Rˣ) (hA : (G : R) * ↑(A⁻¹) ∈ S) : S ⧸ (gramMul S G hG).range :=
  QuotientAddGroup.mk' _ ⟨_, hA⟩

/-- Actual quotient-code injection for a fixed Gram matrix. The class
recognition hypothesis is supplied by the original double-coset lemma. -/
theorem fixedGramCode_injective {F : Type*} (S : Subring R) (G : Rˣ)
    (hG : (G : R) ∈ S) (A : F → Rˣ) (integral : ∀ i, (A i : R) ∈ S)
    (cleared : ∀ i, (G : R) * ↑((A i)⁻¹) ∈ S)
    (recognise : ∀ i j, (A j : R) * ↑((A i)⁻¹) ∈ S → i = j) :
    Function.Injective (fun i ↦ frameCode S G hG (A i) (cleared i)) := by
  intro i j he
  obtain ⟨z, hz⟩ := QuotientAddGroup.eq_iff_sub_mem.mp he
  have hw : ∃ w ∈ S, (G : R) * ↑((A i)⁻¹) - (G : R) * ↑((A j)⁻¹) = (G : R) * w :=
    ⟨z, z.property, (congrArg Subtype.val hz).symm⟩
  exact recognise i j (integral_transition S (A i) (A j) (integral j)
    (integral_of_same_cleared_residue S G _ _ hw))

/-- An injective code consisting of one discriminant class for each column
bounds the size of a fixed-Gram fibre. -/
theorem fibre_le {F I D : Type*} [Fintype F] [Fintype I] [Fintype D] [DecidableEq I]
    (code : F → I → D) (hc : Function.Injective code) :
    Fintype.card F ≤ Fintype.card D ^ Fintype.card I := by
  simpa using Fintype.card_le_of_injective code hc

/-- Reduction modulo an integer greater than twice the house separates a
bounded set of algebraic integers. The input about integral elements is the
product-formula consequence supplied in the source. -/
theorem bounded_injective_mod {O J : Type*} [CommRing O] (emb : J → O →+* ℂ)
    (small : ∀ a : O, (∀ i, ‖emb i a‖ < 1) → a = 0)
    (m : ℕ) (B : ℝ) (hB : 0 ≤ B) (hm : 2 * B < m) :
    Set.InjOn (Ideal.Quotient.mk (Ideal.span {(m : O)}))
      {x : O | ∀ i, ‖emb i x‖ ≤ B} := by
  intro x hx y hy hd
  have hdvd : (m : O) ∣ x - y := Ideal.mem_span_singleton.mp
    ((Ideal.Quotient.mk_eq_mk_iff_sub_mem ..).mp hd)
  obtain ⟨z, hz⟩ := hdvd
  have hmpos : (0 : ℝ) < m := by linarith
  have hz0 : z = 0 := by
    apply small
    intro i
    have hnorm : (m : ℝ) * ‖emb i z‖ ≤ 2 * B := calc
      (m : ℝ) * ‖emb i z‖ = ‖emb i (x-y)‖ := by simp [hz]
      _ ≤ ‖emb i x‖ + ‖emb i y‖ := by rw [map_sub]; exact norm_sub_le _ _
      _ ≤ 2 * B := by linarith [hx i, hy i]
    exact (mul_lt_mul_iff_right₀ hmpos).mp (by simpa only [mul_one] using hnorm.trans_lt hm)
  exact sub_eq_zero.mp (by simpa [hz0] using hz)

#print axioms bounded_injective_mod
#print axioms integral_transition
#print axioms integral_of_same_cleared_residue
#print axioms fixedGramCode_injective
#print axioms fibre_le

end GenusResidues
