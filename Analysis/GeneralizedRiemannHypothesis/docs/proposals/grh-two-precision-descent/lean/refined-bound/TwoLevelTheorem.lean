import ModuleProfile

/-!
# A common unit, a decrease, and a bounded terminal state

A state records admissible auxiliary primes and their local data. The inputs
below are estimates on actual modules and a detecting prime supplied by the
arithmetic argument. The theorem chooses a unit slope, constructs a terminal
state, and bounds its size. All lengths in the assumptions are composition
lengths. An exceptional set may depend on the prime, datum and precision.
-/

namespace TwoPrecision

open Finset IsLocalRing

private theorem exists_unit_outside {O : Type*} [CommRing O] [IsLocalRing O]
    [Fintype (ResidueField O)] (U : Finset (ResidueField O))
    (h : U.card + 1 < Fintype.card (ResidueField O)) :
    ∃ u : Oˣ, residue O (u : O) ∉ U := by
  classical
  have hcard : (insert (0 : ResidueField O) U).card < (univ : Finset (ResidueField O)).card := by
    rw [card_univ]; exact (card_insert_le _ _).trans_lt h
  obtain ⟨v, _, hv⟩ := exists_mem_notMem_of_card_lt_card hcard
  obtain ⟨v0, vu⟩ := residue_surjective v
  have h' : v ≠ 0 ∧ v ∉ U := by simpa using hv
  have hu : IsUnit v0 := (residue_ne_zero_iff_isUnit v0).mp (vu ▸ h'.1)
  exact ⟨hu.unit, by simpa [vu] using h'.2⟩

section Descent

variable {State Index Prime O : Type*} [Fintype Index] [CommRing O] [IsLocalRing O]
  [Fintype (ResidueField O)]
  (A : State → Index → Type*) [∀ s i, AddCommGroup (A s i)] [∀ s i, Module O (A s i)]
  [∀ s i, IsArtinian O (A s i)] [∀ s i, IsNoetherian O (A s i)]
  (π : O) (e : ℕ) (killed : ∀ s i (x : A s i), π ^ e • x = 0)

/-- Rank of the current family of top modules. -/
noncomputable def familyRank (s : State) : ℕ :=
  ∑ i, (moduleProfile π e (killed s i)).rank

/-- A detecting prime and a good unit at the required precisions lead to a
state in which every row meets its bound. The residual integer rank is
included in the budget. Starting from one prime gives `size ≤ 1 + familyRank`. -/
theorem exists_bounded_terminal
    (size : State → ℕ) (next : State → Index → Prime → Oˣ → State)
    (bound : Index → ℕ∞) (r : Index → ℕ)
    (room : ∀ i, 2 * r i * min 2 e + 1 < Fintype.card (ResidueField O))
    (detect : ∀ s i, bound i < Module.length O (A s i) →
      ∃ (p : Prime) (U V : Finset (ResidueField O)),
        U.card ≤ 2 * r i ∧ V.card ≤ 2 * r i ∧
        (∀ u : Oˣ, residue O (u : O) ∉ U →
          Module.length O (A (next s i p u) i) ≤ Module.length O (A s i)) ∧
        (∀ u : Oˣ, residue O (u : O) ∉ V →
          truncLength O (A (next s i p u) i) π (moduleProfile π e (killed s i)).exponent <
            truncLength O (A s i) π (moduleProfile π e (killed s i)).exponent) ∧
        (∀ (u : Oˣ) (j : Index), j ≠ i →
          ∃ f : A (next s i p u) j →ₗ[O] A s j, Function.Injective f) ∧
        (∀ u : Oˣ, size (next s i p u) ≤ size s + 1))
    (initial : State) :
    ∃ terminal : State, (∀ i, Module.length O (A terminal i) ≤ bound i) ∧
      size terminal + familyRank A π e killed terminal ≤
        size initial + familyRank A π e killed initial := by
  classical
  apply bounded_descent (familyRank A π e killed) size
  intro s hfail
  obtain ⟨i, hi⟩ := not_forall.mp hfail
  have hdef := lt_of_not_ge hi
  obtain ⟨p, U, V, hU, hV, hTop, hCut, hOther, hSize⟩ := detect s i hdef
  let a := (moduleProfile π e (killed s i)).exponent
  have hpos : 0 < a := by
    apply (moduleProfile π e (killed s i)).exponent_pos
    rw [moduleProfile_top]
    exact ENat.toNat_pos (ne_of_gt ((show 0 ≤ bound i from bot_le).trans_lt hdef)) Module.length_ne_top
  have ha : a ≤ e := (moduleProfile π e (killed s i)).exponent_le_e
  obtain ⟨u, hLe, hLt⟩ : ∃ u : Oˣ,
      Module.length O (A (next s i p u) i) ≤ Module.length O (A s i) ∧
      truncLength O (A (next s i p u) i) π a < truncLength O (A s i) π a := by
    by_cases heq : a = e
    · have hone : 1 ≤ min 2 e := by omega
      have hroom := room i
      have hbound : 2 * r i ≤ 2 * r i * min 2 e := by
        simpa using (Nat.mul_le_mul_left (2 * r i) hone)
      obtain ⟨u, hu⟩ := exists_unit_outside V (by omega)
      have hc : truncLength O (A (next s i p u) i) π a < truncLength O (A s i) π a := hCut u hu
      refine ⟨u, ?_, hc⟩
      rw [heq, truncLength_of_killed π e (killed (next s i p u) i),
        truncLength_of_killed π e (killed s i)] at hc
      exact hc.le
    · have htwo : min 2 e = 2 := by omega
      have hroom := room i
      rw [htwo] at hroom
      obtain ⟨u, hu, hv⟩ := exists_common_unit hU hV (by omega)
      exact ⟨u, hTop u hu, hCut u hv⟩
  refine ⟨next s i p u, ?_, hSize u⟩
  have hi' := moduleProfile_rank_lt π (killed s i) (killed (next s i p u) i) hLe hLt
  unfold familyRank
  apply Finset.sum_lt_sum _ ⟨i, mem_univ i, hi'⟩
  intro j _
  by_cases hji : j = i
  · exact hji ▸ hi'.le
  · obtain ⟨f, hf⟩ := hOther u j hji
    exact moduleProfile_rank_le_of_injective π (killed s j) (killed (next s i p u) j) f hf

end Descent
end TwoPrecision
