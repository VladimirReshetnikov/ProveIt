import MarkedTranslation

/-! Exactness on adjacent fibers by projecting a preimage onto the required degree.
    No size assumption on the coefficient module is needed. -/
namespace BlockFiber

variable {p : ℕ} [Fact p.Prime] {I V : Type*} [Fintype I] [DecidableEq I]
  [AddCommGroup V] [Module (ZMod p) V]

abbrev Space (I V : Type*) (p : ℕ) := (I → ZMod p) → V
local notation "D" => CyclicPower.raise I p V

def degree (a : I → ZMod p) : ZMod p := ∑ i, a i

/-- Functions fixed by this projection are exactly those supported in the r-fiber. -/
def takeGrade (r : ZMod p) (f : Space I V p) : Space I V p :=
  fun a => if degree a = r then f a else 0

omit [Fact p.Prime] [DecidableEq I] [Module (ZMod p) V] in
theorem takeGrade_idem (r : ZMod p) (f : Space I V p) :
    takeGrade r (takeGrade r f) = takeGrade r f := by
  funext a
  by_cases h : degree a = r <;> simp [takeGrade,h]

omit [Fact p.Prime] in
theorem raise_takeGrade (r : ZMod p) (f : Space I V p) :
    D (takeGrade r f) = takeGrade (r+1) (D f) := by
  funext a
  have hdeg (i : I) : degree (a - Pi.single i 1) = degree a - 1 := by
    simp [degree, Finset.sum_sub_distrib]
  by_cases ha : degree a = r + 1
  · have he (i : I) : degree (a - Pi.single i 1) = r := by
      rw [hdeg, ha, add_sub_cancel_right]
    simp [CyclicPower.raise_apply, takeGrade, he, ha]
  · have he (i : I) : degree (a - Pi.single i 1) ≠ r := by
      rw [hdeg]
      exact fun h => ha (sub_eq_iff_eq_add.mp h)
    simp [CyclicPower.raise_apply, takeGrade, he, ha]

omit [Fact p.Prime] in
theorem raise_pow_takeGrade (n : ℕ) (r : ZMod p) (f : Space I V p) :
    (D ^ n) (takeGrade r f) = takeGrade (r + (n : ZMod p)) ((D ^ n) f) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ' D n, Module.End.mul_apply, ih, raise_takeGrade, Module.End.mul_apply]
    simp [Nat.cast_succ, add_assoc]

/-- Elementwise kernel=image at the degree-r and degree-(r+1) terms, for the
    pair D and D^(p-1). The only additional input is the marked block identity. -/
theorem exact_on_adjacent_fibers (s : Module.End (ZMod p) (Space I V p))
    (h : NormHomotopy.block D s ^ p = NormHomotopy.block 0 1) (r : ZMod p) :
    (∀ x, takeGrade r x = x → (D x = 0 ↔ ∃ y, takeGrade (r+1) y = y ∧ (D ^ (p-1)) y = x)) ∧
    (∀ x, takeGrade (r+1) x = x → ((D ^ (p-1)) x = 0 ↔ ∃ y, takeGrade r y = y ∧ D y = x)) := by
  have hp : p.Prime := Fact.out
  obtain ⟨h₀, h₁⟩ := NormHomotopy.exact_pair D s hp.pos h
  have hdeg : r + 1 + ((p-1 : ℕ) : ZMod p) = r := by
    rw [Nat.cast_sub hp.one_le, ZMod.natCast_self, Nat.cast_one]
    simp
  constructor
  · intro x hgrade
    constructor
    · intro hx
      obtain ⟨y, hy⟩ := h₀.le (show x ∈ LinearMap.ker D from hx)
      refine ⟨takeGrade (r+1) y, takeGrade_idem _ _, ?_⟩
      rw [raise_pow_takeGrade, hdeg, hy, hgrade]
    · rintro ⟨y, _, rfl⟩
      exact h₀.ge ⟨y, rfl⟩
  · intro x hgrade
    constructor
    · intro hx
      obtain ⟨y, hy⟩ := h₁.le (show x ∈ LinearMap.ker (D ^ (p-1)) from hx)
      refine ⟨takeGrade r y, takeGrade_idem _ _, ?_⟩
      rw [raise_takeGrade, hy, hgrade]
    · rintro ⟨y, _, rfl⟩
      exact h₁.ge ⟨y, rfl⟩

/-- Fully composed conclusion on the two degrees. The marked-coordinate choice
    supplies the proof witnesses. The maps D and D^(p-1) are independent of e. -/
theorem concrete_fiber_exact (e : I) (hn : p ∣ Fintype.card I) (r : ZMod p) :
    (∀ x, takeGrade r x = x → (D x = 0 ↔ ∃ y, takeGrade (r+1) y = y ∧ (D ^ (p-1)) y = x)) ∧
    (∀ x, takeGrade (r+1) x = x → ((D ^ (p-1)) x = 0 ↔ ∃ y, takeGrade r y = y ∧ D y = x)) := by
  exact exact_on_adjacent_fibers _ (MarkedTranslation.marked_translation_nil e hn) r

#print axioms exact_on_adjacent_fibers
#print axioms concrete_fiber_exact
end BlockFiber
