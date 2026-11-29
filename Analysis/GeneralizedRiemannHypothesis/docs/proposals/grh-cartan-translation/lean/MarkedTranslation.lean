import HomotopyShift
import NormHomotopy
import SliceSweep

/-! The full marked-translation calculation, with arbitrary coefficient space. -/

namespace MarkedTranslation
open Finset SliceSweep NormHomotopy
variable {p : ℕ} [Fact p.Prime] {I V : Type*} [Fintype I] [DecidableEq I]
  [AddCommGroup V] [Module (ZMod p) V]

omit [Fact p.Prime] [Fintype I] [DecidableEq I] in
private theorem p_cast_zero : (p : Op I V p) = 0 := by
  apply LinearMap.ext
  intro f
  funext a
  change p • f a = 0
  rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_self, zero_smul]

noncomputable abbrev D := CyclicPower.raise I p V

/-- Frobenius of the sum of shifts with a mark at the wrap of one coordinate. -/
theorem marked_translation (e : I) :
    block (D (I := I) (p := p) (V := V)) (shift e * project e) ^ p =
      block (Fintype.card I : Op I V p) 1 := by
  classical
  let T : Op I V p := shift e
  let s : Op I V p := T * project e
  let C : Op I V p := ∑ i ∈ univ.erase e, shift i
  have hD : D (I := I) (p := p) (V := V) = T + C := by
    exact (add_sum_erase univ _ (mem_univ e)).symm
  have hT : Commute T C :=
    Commute.sum_right _ _ _ fun i _ ↦ commute_shifts e i
  have hS : Commute s C := hT.mul_left <|
    Commute.sum_right _ _ _ fun i hi ↦
      (commute_project_of_ne (ne_of_mem_erase hi)).symm
  have upper : (block (D (I := I) (p := p) (V := V)) s ^ p) 0 1 = 1 := calc
    _ = (block T s ^ p) 0 1 := by
      rw [hD]
      exact HomotopyShift.marked_power Fact.out p_cast_zero T s C hT hS
    _ = 1 := by
      rw [block_pow]
      exact slice_sweep e
  rw [block_pow] at upper ⊢
  change (∑ j ∈ range p, D ^ (p-1-j) * s * D ^ j : Op I V p) = 1 at upper
  rw [show (shift e * project e : Op I V p) = s from rfl, upper, CyclicPower.raise_pow]

/-- When the number of coordinates vanishes in the coefficient field, the p-th
power consists solely of the upper-right identity. -/
theorem marked_translation_nil (e : I) (hn : p ∣ Fintype.card I) :
    block (CyclicPower.raise I p V) (shift e * project e) ^ p = block 0 1 := by
  obtain ⟨d, hd⟩ := hn
  rw [marked_translation e, hd, Nat.cast_mul, p_cast_zero, zero_mul]

/-- When p divides the number of coordinates, both kernel--image equalities hold. -/
theorem concrete_exact_pair (e : I) (hn : p ∣ Fintype.card I) :
    let d : Op I V p := CyclicPower.raise I p V
    LinearMap.ker d = LinearMap.range (d ^ (p-1)) ∧
      LinearMap.ker (d ^ (p-1)) = LinearMap.range d := by
  exact exact_pair (CyclicPower.raise I p V) (shift e * project e) (Fact.out : p.Prime).pos
    (marked_translation_nil e hn)

#print axioms marked_translation
#print axioms concrete_exact_pair
end MarkedTranslation
