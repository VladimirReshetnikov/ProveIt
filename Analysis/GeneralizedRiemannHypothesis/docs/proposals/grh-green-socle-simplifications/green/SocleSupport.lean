import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
import Mathlib.RingTheory.SimpleModule.Basic

/-! # Möbius support via a monotone operator

A function whose lower interval sums vanish away from the bottom is supported
on the fixed points of any monotone, reductive operator that detects the bottom.
The incidence-algebra specialization applies to every locally finite order.
The last theorem takes the operator to be intersection with a submodule
containing all simple submodules, stated for a general atomic meet-semilattice.
-/

namespace HallSocle

open Finset IncidenceAlgebra

variable {L A : Type*}

/-- Interval cancellation implies vanishing off the fixed points. Idempotence
of the operator is unnecessary. -/
theorem support_of_interval_cancellation [PartialOrder L] [OrderBot L]
    [LocallyFiniteOrder L] [AddCommGroup A] (m : L → A)
    (cancel : ∀ x ≠ ⊥, ∑ y ∈ Icc ⊥ x, m y = 0)
    (s : L → L) (mono : Monotone s) (red : ∀ x, s x ≤ x)
    (detect : ∀ x ≠ ⊥, s x ≠ ⊥) (x : L) (moving : s x ≠ x) : m x = 0 := by
  classical
  have sx_lt : s x < x := lt_of_le_of_ne (red x) moving
  have x_ne : x ≠ ⊥ := ne_bot_of_gt (bot_le.trans_lt sx_lt)
  have sub : Icc ⊥ (s x) ⊆ Ico ⊥ x := by
    intro y hy
    exact mem_Ico.mpr ⟨bot_le, (mem_Icc.mp hy).2.trans_lt sx_lt⟩
  have trim : ∑ y ∈ Ico ⊥ x, m y = ∑ y ∈ Icc ⊥ (s x), m y := by
    symm
    apply sum_subset sub
    intro y hy hy'
    have hxy : y < x := (mem_Ico.mp hy).2
    have ymoving : s y ≠ y := by
      intro fixed
      exact hy' (mem_Icc.mpr ⟨bot_le, fixed ▸ mono hxy.le⟩)
    exact support_of_interval_cancellation m cancel s mono red detect y ymoving
  have total := cancel x x_ne
  rw [Icc_eq_cons_Ico (bot_le : ⊥ ≤ x), sum_cons, trim, cancel (s x) (detect x x_ne),
      add_zero] at total
  exact total
termination_by (Icc ⊥ x).card
decreasing_by
  exact card_lt_card (Icc_ssubset_Icc_right (bot_le : ⊥ ≤ x) le_rfl hxy)

/-- The actual incidence Möbius function from mathlib, on the bottom row. -/
theorem moebius_zero_off_fixed [PartialOrder L] [OrderBot L] [LocallyFiniteOrder L]
    [DecidableEq L] (s : L → L) (mono : Monotone s) (red : ∀ x, s x ≤ x)
    (detect : ∀ x ≠ ⊥, s x ≠ ⊥) (x : L) (moving : s x ≠ x) :
    mu ℤ (⊥ : L) x = 0 := by
  apply support_of_interval_cancellation (mu ℤ (⊥ : L)) _ s mono red detect x moving
  intro y hy
  rw [sum_Icc_mu_right, ite_eq_right hy.symm]

/-- Every element outside an upper bound for the atoms has zero weight. -/
theorem weight_zero_outside_atoms [SemilatticeInf L] [OrderBot L] [IsAtomic L]
    [LocallyFiniteOrder L] [AddCommGroup A] (m : L → A)
    (cancel : ∀ x ≠ ⊥, ∑ y ∈ Icc ⊥ x, m y = 0) (S : L)
    (contains_atoms : ∀ a : L, IsAtom a → a ≤ S) {x : L} (outside : ¬x ≤ S) : m x = 0 := by
  refine support_of_interval_cancellation m cancel (fun y ↦ y ⊓ S)
    (fun _ _ h ↦ inf_le_inf_right S h) (fun _ ↦ inf_le_left) ?_ x ?_
  · intro y hy
    obtain ⟨a, ha, hay⟩ := (eq_bot_or_exists_atom_le y).resolve_left hy
    exact ne_bot_of_le_ne_bot ha.ne_bot (le_inf hay (contains_atoms a ha))
  · intro fixed
    exact outside ((fixed.symm).le.trans inf_le_right)

/-- An element outside any lattice element containing all atoms has zero Möbius
weight. For a module, the sum of the simple submodules is such an element. -/
theorem moebius_zero_outside_socle [SemilatticeInf L] [OrderBot L] [IsAtomic L]
    [LocallyFiniteOrder L] [DecidableEq L] (S : L)
    (contains_atoms : ∀ a : L, IsAtom a → a ≤ S) {x : L} (outside : ¬x ≤ S) :
    mu ℤ (⊥ : L) x = 0 := by
  apply weight_zero_outside_atoms (mu ℤ (⊥ : L)) _ S contains_atoms outside
  intro y hy
  rw [sum_Icc_mu_right, ite_eq_right hy.symm]

open scoped Classical in
/-- A finite submodule lattice with the Hall cancellation recurrence.
This version uses the repository's sum over the filter of a finite type and
does not require identifying the Hall weight with an incidence-algebra term. -/
theorem semisimple_of_hall_weight_ne_zero {R M : Type*} [Ring R] [AddCommGroup M]
    [Module R M] [Fintype (Submodule R M)] [AddCommGroup A]
    (m : Submodule R M → A)
    (cancel : ∀ x ≠ ⊥, ∑ y : Submodule R M with y ≤ x, m y = 0)
    (nonzero : m ⊤ ≠ 0) : IsSemisimpleModule R M := by
  classical
  let : LocallyFiniteOrder (Submodule R M) := Fintype.toLocallyFiniteOrder
  let S := sSup {p : Submodule R M | IsSimpleModule R p}
  apply IsSemisimpleModule.of_sSup_simples_eq_top
  change S = ⊤
  apply top_unique
  by_contra outside
  apply nonzero
  apply weight_zero_outside_atoms m _ S _ outside
  · intro x hx
    have interval : Icc (⊥ : Submodule R M) x = univ.filter (fun y ↦ y ≤ x) := by ext; simp
    rw [interval]
    exact cancel x hx
  · intro a ha
    exact le_sSup (isSimpleModule_iff_isAtom.mpr ha)

end HallSocle
