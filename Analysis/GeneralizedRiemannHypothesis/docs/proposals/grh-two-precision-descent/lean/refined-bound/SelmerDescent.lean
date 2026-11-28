import Std

/-!
# Descent at the top precision and the actual exponent

The arithmetic input is a one-prime estimate at each of two precisions.
This module proves progress and bounded termination from these estimates.
The profile law `stabilizes` is implied by the identification of the module
at precision `k` with the `π^k`-torsion of the top module.
-/

universe u

namespace TwoPrecision

structure Profile (e : Nat) where
  lengthAt : Nat → Nat
  exponent : Nat
  exponent_le_e : exponent ≤ e
  exponent_le_length : exponent ≤ lengthAt e
  exponent_pos : 0 < lengthAt e → 0 < exponent
  stabilizes : ∀ k, exponent ≤ k → k ≤ e → lengthAt k = lengthAt e

/-- Number of possible positive-exponent labels at lengths `1, ..., L`. -/
def capacity (e : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => capacity e n + min e (n + 1)

theorem capacity_mono {e a b : Nat} (h : a ≤ b) : capacity e a ≤ capacity e b := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => simp only [capacity]; omega

/-- Positive lengths are ordered first, and exponents in reverse order. -/
def Profile.rank {e : Nat} (s : Profile e) : Nat :=
  if s.lengthAt e = 0 then 0 else capacity e (s.lengthAt e) + 1 - s.exponent

theorem Profile.rank_le_capacity {e : Nat} (s : Profile e) :
    s.rank ≤ capacity e (s.lengthAt e) := by
  unfold Profile.rank
  split
  · omega
  · have := s.exponent_pos (by omega)
    omega

theorem Profile.prev_capacity_lt_rank {e n : Nat} {s : Profile e}
    (h : s.lengthAt e = n + 1) : capacity e n < s.rank := by
  have hExp : s.exponent ≤ min e (n + 1) :=
    Nat.le_min.mpr ⟨s.exponent_le_e, h ▸ s.exponent_le_length⟩
  simp only [Profile.rank, h, Nat.add_one_ne_zero, ite_false, capacity]
  omega

theorem Profile.rank_lt_of_length_lt {e : Nat} {old new : Profile e}
    (h : new.lengthAt e < old.lengthAt e) : new.rank < old.rank := by
  cases hold : old.lengthAt e with
  | zero => omega
  | succ n =>
    have hlen : new.lengthAt e ≤ n := by omega
    exact Nat.lt_of_le_of_lt (Nat.le_trans new.rank_le_capacity (capacity_mono hlen))
      (old.prev_capacity_lt_rank hold)

/-- A drop at the old exponent, with equality of top lengths, raises the exponent. -/
theorem Profile.exponent_lt_of_plateau {e : Nat} {old new : Profile e}
    (htop : new.lengthAt e = old.lengthAt e)
    (hpivot : new.lengthAt old.exponent < old.lengthAt old.exponent) :
    old.exponent < new.exponent := by
  have hsat := old.stabilizes old.exponent (Nat.le_refl _) old.exponent_le_e
  apply Nat.lt_of_not_ge
  intro h
  have hnew := new.stabilizes old.exponent h old.exponent_le_e
  omega

/-- Strict progress when one unit is good at the two required precisions.
The precisions may coincide. -/
theorem Profile.rank_lt_of_two_precisions {e : Nat} {old new : Profile e}
    (htop : new.lengthAt e ≤ old.lengthAt e)
    (hpivot : new.lengthAt old.exponent < old.lengthAt old.exponent) :
    new.rank < old.rank := by
  by_cases heq : new.lengthAt e = old.lengthAt e
  · have ha := exponent_lt_of_plateau heq hpivot
    have hsat := old.stabilizes old.exponent (Nat.le_refl _) old.exponent_le_e
    have hpos : old.lengthAt e ≠ 0 := by omega
    cases hold : old.lengthAt e with
    | zero => contradiction
    | succ n =>
      have hex : new.exponent ≤ min e (n + 1) :=
        Nat.le_min.mpr ⟨new.exponent_le_e, (heq.trans hold) ▸ new.exponent_le_length⟩
      simp only [Profile.rank, heq, hold, Nat.add_one_ne_zero, ite_false, capacity]
      omega
  · exact rank_lt_of_length_lt (by omega)

/-- A slope-zero inclusion of finite top modules preserves the exponent
when the lengths are equal. These two facts imply rank does not increase. -/
theorem Profile.rank_le_of_inclusion_data {e : Nat} {old new : Profile e}
    (hlen : new.lengthAt e ≤ old.lengthAt e)
    (heq : new.lengthAt e = old.lengthAt e → new.exponent = old.exponent) :
    new.rank ≤ old.rank := by
  by_cases h : new.lengthAt e = old.lengthAt e
  · simp only [Profile.rank, h, heq h, Nat.le_refl]
  · exact Nat.le_of_lt (rank_lt_of_length_lt (by omega))

/-- Combine the contributions from the other data. -/
theorem sum_le_of_pointwise {α : Type u} (xs : List α) (f g : α → Nat)
    (h : ∀ x ∈ xs, f x ≤ g x) : (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    exact Nat.add_le_add (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))

theorem sum_lt_with_pivot {α : Type u} {p : α} (others : List α) (f g : α → Nat)
    (hp : f p < g p) (h : ∀ x ∈ others, f x ≤ g x) :
    f p + (others.map f).sum < g p + (others.map g).sum :=
  Nat.add_lt_add_of_lt_of_le hp (sum_le_of_pointwise others f g h)

/-- A unit decrease in the integer rank pays for one additional prime. -/
theorem bounded_descent {State : Type u} (rank size : State → Nat) (done : State → Prop)
    (step : ∀ s, ¬ done s → ∃ t, rank t < rank s ∧ size t ≤ size s + 1)
    (s : State) : ∃ t, done t ∧ size t + rank t ≤ size s + rank s := by
  classical
  generalize hn : rank s = n
  induction n using Nat.strongRecOn generalizing s with
  | ind n ih =>
    by_cases hs : done s
    · exact ⟨s, hs, by omega⟩
    · obtain ⟨u, hru, hsu⟩ := step s hs
      obtain ⟨t, ht, hbudget⟩ := ih (rank u) (by omega) u rfl
      exact ⟨t, ht, by omega⟩

end TwoPrecision
