import Mathlib.RingTheory.Length
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-! Two-precision descent for a family of finite modules, with a rectangular integer rank. -/
namespace DirectDescent
open Finset IsLocalRing

variable {O A B : Type*} [CommRing O] [AddCommGroup A] [Module O A]
  [AddCommGroup B] [Module O B] {e : ℕ} {π : O}

/-- The full module is killed at `e`; `exponent` is its first killing exponent. -/
noncomputable def exponent (h : ∀ x : A, π ^ e • x = 0) : ℕ := by
  classical
  exact Nat.find (show ∃ k : ℕ, ∀ x : A, π ^ k • x = 0 from ⟨e, h⟩)

lemma kills (h : ∀ x : A, π ^ e • x = 0) : ∀ x : A, π ^ exponent h • x = 0 := by
  classical
  exact Nat.find_spec (show ∃ k : ℕ, ∀ x : A, π ^ k • x = 0 from ⟨e, h⟩)

lemma exponent_le (h : ∀ x : A, π ^ e • x = 0) {k : ℕ} (hk : ∀ x : A, π ^ k • x = 0) :
    exponent h ≤ k := by
  classical
  exact Nat.find_min' (show ∃ k : ℕ, ∀ x : A, π ^ k • x = 0 from ⟨e, h⟩) hk

noncomputable def cut (O A : Type*) [CommRing O] [AddCommGroup A] [Module O A] (π : O) (k : ℕ) :=
  Module.length O (Submodule.torsionBy O A (π ^ k))

lemma cut_eq (h : ∀ x : A, π ^ e • x = 0) {k : ℕ} (hk : exponent h ≤ k) :
    cut O A π k = Module.length O A := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  have htop : Submodule.torsionBy O A (π ^ (exponent h + m)) = ⊤ := by
    apply Submodule.eq_top_iff'.mpr
    intro x
    change π ^ (exponent h + m) • x = 0
    rw [Nat.add_comm, pow_add, mul_smul, kills h, smul_zero]
  unfold cut
  rw [htop, Module.length_top]

/-- Length is the primary coordinate and reverse exponent the secondary coordinate. -/
noncomputable def rank (h : ∀ x : A, π ^ e • x = 0) : ℕ :=
  (e + 1) * (Module.length O A).toNat + (e - exponent h)

variable [IsArtinian O A] [IsNoetherian O A] [IsArtinian O B] [IsNoetherian O B]

private lemma rank_lt_of_shorter (hA : ∀ x : A, π ^ e • x = 0) (hB : ∀ y : B, π ^ e • y = 0)
    (h : Module.length O B < Module.length O A) : rank hB < rank hA := by
  have h' : (Module.length O B).toNat < (Module.length O A).toNat := by
    apply ENat.natCast_lt_natCast.mp
    rwa [ENat.natCast_toNat Module.length_ne_top, ENat.natCast_toNat Module.length_ne_top]
  have hmul := Nat.mul_le_mul_left (e + 1) h'
  rw [Nat.mul_succ] at hmul
  unfold rank
  omega

lemma rank_lt_of_cut (hA : ∀ x : A, π ^ e • x = 0) (hB : ∀ y : B, π ^ e • y = 0)
    (h : Module.length O B ≤ Module.length O A)
    (hc : cut O B π (exponent hA) < cut O A π (exponent hA)) : rank hB < rank hA := by
  rcases h.lt_or_eq with h | h
  · exact rank_lt_of_shorter hA hB h
  · have hExp : exponent hA < exponent hB := by
      by_contra! hn
      rw [cut_eq hA le_rfl, cut_eq hB hn, h] at hc
      exact (lt_irrefl _ hc)
    have := exponent_le hB hB
    simp only [rank, h]
    omega

/-- A slope-zero row embeds into the old row. Equal finite lengths make the map surjective. -/
lemma rank_le_of_injective (hA : ∀ x : A, π ^ e • x = 0) (hB : ∀ y : B, π ^ e • y = 0)
    (f : B →ₗ[O] A) (hf : Function.Injective f) : rank hB ≤ rank hA := by
  rcases (Module.length_le_of_injective f hf).lt_or_eq with h | h
  · exact (rank_lt_of_shorter hA hB h).le
  · have hs : Function.Surjective f := by
      apply LinearMap.range_eq_top.mp
      by_contra hn
      have hr := Submodule.length_lt hn
      rw [← (LinearEquiv.ofInjective f hf).length_eq, h] at hr
      exact (lt_irrefl _ hr)
    have hex : exponent hA ≤ exponent hB := exponent_le hA fun x ↦ by
      obtain ⟨y, rfl⟩ := hs x
      rw [← map_smul, kills hB, map_zero]
    simp only [rank, h]
    omega

private lemma unit_outside [IsLocalRing O] [Fintype (ResidueField O)] (U : Finset (ResidueField O))
    (h : #U + 1 < Fintype.card (ResidueField O)) : ∃ u : Oˣ, residue O (u : O) ∉ U := by
  classical
  obtain ⟨v, _, hv⟩ := exists_mem_notMem_of_card_lt_card
    (show #(insert (0 : ResidueField O) U) < #univ by rw [card_univ]; exact (card_insert_le _ _).trans_lt h)
  obtain ⟨x, hx⟩ := residue_surjective v
  have hr : v ≠ 0 ∧ v ∉ U := by simpa using hv
  have hu := (residue_ne_zero_iff_isUnit x).1 (hx ▸ hr.1)
  exact ⟨hu.unit, by simpa [hx] using hr.2⟩

section
variable {State Index Prime : Type*} [Fintype Index] [IsLocalRing O] [Fintype (ResidueField O)]
  (T : State → Index → Type*) [∀ s i, AddCommGroup (T s i)] [∀ s i, Module O (T s i)]
  [∀ s i, IsArtinian O (T s i)] [∀ s i, IsNoetherian O (T s i)]
  (π : O) (e : ℕ) (h : ∀ s i (x : T s i), π ^ e • x = 0)

noncomputable def budget (s : State) : ℕ := ∑ i, rank (h s i)

/-- At a detecting prime, the old exponent has a strict-loss estimate away from `V`.
The top precision has a nonincrease estimate away from `U`. The other rows embed. -/
theorem exists_terminal (size : State → ℕ) (add : State → Index → Prime → Oˣ → State)
    (bound : Index → ℕ∞) (r : Index → ℕ)
    (room : ∀ i, 2 * r i * min 2 e + 1 < Fintype.card (ResidueField O))
    (detect : ∀ s i, bound i < Module.length O (T s i) →
      ∃ (p : Prime) (U V : Finset (ResidueField O)), #U ≤ 2 * r i ∧ #V ≤ 2 * r i ∧
        (∀ u : Oˣ, residue O (u : O) ∉ U → Module.length O (T (add s i p u) i) ≤ Module.length O (T s i)) ∧
        (∀ u : Oˣ, residue O (u : O) ∉ V → cut O (T (add s i p u) i) π (exponent (h s i)) <
          cut O (T s i) π (exponent (h s i))) ∧
        (∀ (u : Oˣ) j, j ≠ i → ∃ f : T (add s i p u) j →ₗ[O] T s j, Function.Injective f) ∧
        (∀ u : Oˣ, size (add s i p u) ≤ size s + 1)) (s : State) :
    ∃ t, (∀ i, Module.length O (T t i) ≤ bound i) ∧
      size t + budget T π e h t ≤ size s + budget T π e h s := by
  classical
  generalize hn : budget T π e h s = n
  induction n using Nat.strongRecOn generalizing s with
  | ind n ih =>
    by_cases hdone : ∀ i, Module.length O (T s i) ≤ bound i
    · exact ⟨s, hdone, by omega⟩
    obtain ⟨i, hi⟩ := not_forall.mp hdone
    obtain ⟨p, U, V, hU, hV, htop, hcut, hother, hsize⟩ := detect s i (lt_of_not_ge hi)
    let a := exponent (h s i)
    have ha : a ≤ e := exponent_le (h s i) (h s i)
    have hpos : a ≠ 0 := by
      intro hz
      have hzero (x : T s i) : x = 0 := by simpa only [← show a = exponent (h s i) from rfl, hz, pow_zero, one_smul] using kills (h s i) x
      have : Subsingleton (T s i) := ⟨fun x y ↦ (hzero x).trans (hzero y).symm⟩
      exact hi (by rw [Module.length_eq_zero]; exact bot_le)
    obtain ⟨u, hle, hlt⟩ : ∃ u : Oˣ, Module.length O (T (add s i p u) i) ≤ Module.length O (T s i) ∧
        cut O (T (add s i p u) i) π a < cut O (T s i) π a := by
      by_cases heq : a = e
      · have hone : 1 ≤ min 2 e := by omega
        have hroom := room i
        have hb : 2 * r i ≤ 2 * r i * min 2 e := by simpa using Nat.mul_le_mul_left (2 * r i) hone
        obtain ⟨u, hu⟩ := unit_outside V (by omega)
        have hc := hcut u hu
        refine ⟨u, ?_, hc⟩
        change cut _ _ _ a < cut _ _ _ a at hc
        rw [heq, cut_eq (h _ _) (exponent_le (h _ _) (h _ _)), cut_eq (h s i) ha] at hc
        exact hc.le
      · have hroom := room i
        rw [show min 2 e = 2 by omega] at hroom
        have hUV := card_union_le U V
        obtain ⟨u, hu⟩ := unit_outside (U ∪ V) (by omega)
        exact ⟨u, htop u (fun hu' ↦ hu (mem_union_left V hu')), hcut u (fun hv' ↦ hu (mem_union_right U hv'))⟩
    have hi' := rank_lt_of_cut (h s i) (h (add s i p u) i) hle hlt
    have hdrop : budget T π e h (add s i p u) < budget T π e h s := by
      apply Finset.sum_lt_sum _ ⟨i, mem_univ i, hi'⟩
      intro j _
      obtain rfl | hji := eq_or_ne j i
      · exact hi'.le
      · obtain ⟨f, hf⟩ := hother u j hji
        exact rank_le_of_injective (h s j) (h (add s i p u) j) f hf
    obtain ⟨t, ht, hbudget⟩ := ih _ (hn ▸ hdrop) (add s i p u) rfl
    exact ⟨t, ht, by have := hsize u; omega⟩
end
end DirectDescent
