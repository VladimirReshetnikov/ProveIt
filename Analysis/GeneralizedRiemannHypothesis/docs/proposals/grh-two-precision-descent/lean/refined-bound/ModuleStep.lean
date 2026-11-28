import Mathlib.RingTheory.Length
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-! The module comparison and the common choice of residue used in two-level
Selmer descent. This file imports only mathlib at the ProveIt revision. -/
namespace TwoPrecision

section Modules

variable {O A B : Type*} [CommRing O] [AddCommGroup A] [Module O A]
    [AddCommGroup B] [Module O B]

/-- The length observed at precision k, inside the top coefficient module. -/
noncomputable def truncLength (O A : Type*) [CommRing O] [AddCommGroup A] [Module O A]
    (π : O) (k : ℕ) := Module.length O (Submodule.torsionBy O A (π ^ k))

lemma truncLength_of_killed (π : O) (k : ℕ) (hk : ∀ x : A, π ^ k • x = 0) :
    truncLength O A π k = Module.length O A := by
  have ht : Submodule.torsionBy O A (π ^ k) = ⊤ :=
    Submodule.eq_top_iff'.2 hk
  unfold truncLength
  rw [ht, Module.length_top]

lemma killed_of_le (π : O) {j k : ℕ} (hjk : j ≤ k)
    (hj : ∀ x : A, π ^ j • x = 0) : ∀ x : A, π ^ k • x = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hjk
  intro x
  rw [Nat.add_comm, pow_add, mul_smul, hj, smul_zero]

/-- A strict loss at the old exponent and nonincrease at the top imply
either a strict top-level loss or a strictly larger new killing exponent. -/
theorem length_drops_or_exponent_rises (π : O) {a b : ℕ}
    (hold : ∀ x : A, π ^ a • x = 0) (hnew : ∀ y : B, π ^ b • y = 0)
    (htop : Module.length O B ≤ Module.length O A)
    (hcut : truncLength O B π a < truncLength O A π a) :
    Module.length O B < Module.length O A ∨
      (Module.length O B = Module.length O A ∧ a < b) := by
  rcases htop.lt_or_eq with h | h
  · exact Or.inl h
  · refine Or.inr ⟨h, ?_⟩
    by_contra! hle
    rw [truncLength_of_killed π a hold,
        truncLength_of_killed π a (killed_of_le π hle hnew), h] at hcut
    exact (lt_irrefl _ hcut)

end Modules

section Slopes
open IsLocalRing Finset
variable {O : Type*} [CommRing O] [IsLocalRing O] [Fintype (ResidueField O)]

/-- Lift a single nonzero residue outside the two exceptional sets. -/
theorem exists_common_unit {U V : Finset (ResidueField O)} {r : ℕ}
    (hU : U.card ≤ 2 * r) (hV : V.card ≤ 2 * r)
    (hroom : 4 * r + 1 < Fintype.card (ResidueField O)) :
    ∃ u : Oˣ, residue O (u : O) ∉ U ∧ residue O (u : O) ∉ V := by
  classical
  let bad := insert (0 : ResidueField O) (U ∪ V)
  have hc : bad.card < (univ : Finset (ResidueField O)).card := by
    have h₁ := card_insert_le (0 : ResidueField O) (U ∪ V)
    have h₂ := card_union_le U V
    rw [card_univ]
    dsimp [bad]
    omega
  obtain ⟨b, _, hb⟩ := exists_mem_notMem_of_card_lt_card hc
  have hb' : b ≠ 0 ∧ b ∉ U ∧ b ∉ V := by simpa [bad] using hb
  obtain ⟨u, hu⟩ := residue_surjective b
  have unit : IsUnit u := (residue_ne_zero_iff_isUnit u).1 (hu ▸ hb'.1)
  exact ⟨unit.unit, by simpa [hu] using hb'.2⟩

end Slopes
end TwoPrecision
