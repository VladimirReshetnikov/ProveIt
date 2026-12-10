import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

/-!
# Two-dimensional Sperner's lemma on the triangular grid

We prove 2D Sperner's lemma on the grid `{(i, j) : ℕ × ℕ | i + j ≤ N}` (`N > 0`) by
double-counting `{0, 1}`-edges ("doors") in `ZMod 2`.
-/

namespace InscribedTetrahedron

/-- Indicator in `ZMod 2` of an edge colored `{0, 1}` (a "door"). -/
def door (a b : Fin 3) : ZMod 2 :=
  if (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) then 1 else 0

/-- Sum of door indicators around a triangle's three edges in `ZMod 2`. -/
def triDoors (a b c : Fin 3) : ZMod 2 :=
  door a b + door b c + door c a

theorem door_comm (a b : Fin 3) : door a b = door b a := by
  fin_cases a <;> fin_cases b <;> decide

theorem triDoors_eq_one_iff (a b c : Fin 3) :
    triDoors a b c = 1 ↔ a ≠ b ∧ b ≠ c ∧ c ≠ a := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

theorem door_eq_zero_of_ne_zero {a b : Fin 3} (ha : a ≠ 0) (hb : b ≠ 0) :
    door a b = 0 := by
  fin_cases a <;> fin_cases b <;> simp_all [door]

theorem door_eq_zero_of_ne_one {a b : Fin 3} (ha : a ≠ 1) (hb : b ≠ 1) :
    door a b = 0 := by
  fin_cases a <;> fin_cases b <;> simp_all [door]

private theorem door_hypotenuse {a b : Fin 3} (ha : a ≠ 2) (hb : b ≠ 2) :
    door a b = (if a = 0 then (0 : ZMod 2) else 1) - (if b = 0 then (0 : ZMod 2) else 1) := by
  fin_cases a <;> fin_cases b <;> simp_all [door]

private theorem zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> decide

private theorem zmod2_eq_one_of_ne_zero {x : ZMod 2} (hx : x ≠ 0) : x = 1 := by
  fin_cases x
  · exact absurd rfl hx
  · rfl

private theorem sum_diag_cancel (M : ℕ) (D : ℕ → ℕ → ZMod 2) :
    (∑ i ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (M + 1 - i), D i j) +
      (∑ i ∈ Finset.range M, ∑ j ∈ Finset.range (M - i), D i j) =
      ∑ i ∈ Finset.range (M + 1), D i (M - i) := by
  have hsplit :
      ∑ i ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (M + 1 - i), D i j =
        (∑ i ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (M - i), D i j) +
          ∑ i ∈ Finset.range (M + 1), D i (M - i) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hsub : M + 1 - i = (M - i) + 1 := by omega
    rw [hsub, Finset.sum_range_succ]
  have hlast :
      ∑ i ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (M - i), D i j =
        ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range (M - i), D i j := by
    rw [Finset.sum_range_succ]
    simp
  rw [hsplit, hlast]
  have hcomm :
      (∑ i ∈ Finset.range M, ∑ j ∈ Finset.range (M - i), D i j) +
        (∑ i ∈ Finset.range (M + 1), D i (M - i)) +
        (∑ i ∈ Finset.range M, ∑ j ∈ Finset.range (M - i), D i j) =
      ((∑ i ∈ Finset.range M, ∑ j ∈ Finset.range (M - i), D i j) +
        (∑ i ∈ Finset.range M, ∑ j ∈ Finset.range (M - i), D i j)) +
        ∑ i ∈ Finset.range (M + 1), D i (M - i) := by ring
  rw [hcomm, zmod2_add_self, zero_add]

private theorem sum_horiz_cancel (M : ℕ) (H : ℕ → ℕ → ZMod 2) :
    (∑ i ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (M + 1 - i), H i j) +
      (∑ i ∈ Finset.range M, ∑ j ∈ Finset.range (M - i), H i (j + 1)) =
      ∑ i ∈ Finset.range (M + 1), H i 0 := by
  have hsplit :
      ∑ i ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (M + 1 - i), H i j =
        (∑ i ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (M - i), H i (j + 1)) +
          ∑ i ∈ Finset.range (M + 1), H i 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hsub : M + 1 - i = (M - i) + 1 := by omega
    rw [hsub, Finset.sum_range_succ']
  have hlast :
      ∑ i ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (M - i), H i (j + 1) =
        ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range (M - i), H i (j + 1) := by
    rw [Finset.sum_range_succ]
    simp
  rw [hsplit, hlast]
  have hcomm :
      (∑ i ∈ Finset.range M, ∑ j ∈ Finset.range (M - i), H i (j + 1)) +
        (∑ i ∈ Finset.range (M + 1), H i 0) +
        (∑ i ∈ Finset.range M, ∑ j ∈ Finset.range (M - i), H i (j + 1)) =
      ((∑ i ∈ Finset.range M, ∑ j ∈ Finset.range (M - i), H i (j + 1)) +
        (∑ i ∈ Finset.range M, ∑ j ∈ Finset.range (M - i), H i (j + 1))) +
        ∑ i ∈ Finset.range (M + 1), H i 0 := by ring
  rw [hcomm, zmod2_add_self, zero_add]

private theorem sum_vert_cancel (M : ℕ) (V : ℕ → ℕ → ZMod 2) :
    (∑ i ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (M + 1 - i), V i j) +
      (∑ i ∈ Finset.range M, ∑ j ∈ Finset.range (M - i), V (i + 1) j) =
      ∑ j ∈ Finset.range (M + 1), V 0 j := by
  rw [Finset.sum_range_succ']
  have hsub :
      ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range (M + 1 - (i + 1)), V (i + 1) j =
        ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range (M - i), V (i + 1) j := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Nat.succ_sub_succ_eq_sub]
  rw [hsub, Nat.sub_zero]
  have hcomm :
      (∑ i ∈ Finset.range M, ∑ j ∈ Finset.range (M - i), V (i + 1) j) +
        (∑ j ∈ Finset.range (M + 1), V 0 j) +
        (∑ i ∈ Finset.range M, ∑ j ∈ Finset.range (M - i), V (i + 1) j) =
      ((∑ i ∈ Finset.range M, ∑ j ∈ Finset.range (M - i), V (i + 1) j) +
        (∑ i ∈ Finset.range M, ∑ j ∈ Finset.range (M - i), V (i + 1) j)) +
        ∑ j ∈ Finset.range (M + 1), V 0 j := by ring
  rw [hcomm, zmod2_add_self, zero_add]

private theorem permute_rainbow {α : Type*} (c : α → Fin 3) {p q r : α}
    (hpq : c p ≠ c q) (hqr : c q ≠ c r) (hrp : c r ≠ c p) :
    ∃ v : Fin 3 → α, (∀ a, c (v a) = a) ∧ (∀ a, v a = p ∨ v a = q ∨ v a = r) := by
  have hmem : ∀ a : Fin 3, ∃ x, (x = p ∨ x = q ∨ x = r) ∧ c x = a := by
    intro a
    generalize hcp : c p = cp at *
    generalize hcq : c q = cq at *
    generalize hcr : c r = cr at *
    fin_cases cp <;> fin_cases cq <;> fin_cases cr <;> fin_cases a <;>
      first
      | exact ⟨p, Or.inl rfl, by assumption⟩
      | exact ⟨q, Or.inr (Or.inl rfl), by assumption⟩
      | exact ⟨r, Or.inr (Or.inr rfl), by assumption⟩
      | exact absurd rfl hpq
      | exact absurd rfl hqr
      | exact absurd rfl hrp
  choose v hv1 hv2 using hmem
  exact ⟨v, hv2, hv1⟩

/-- Two-dimensional Sperner's lemma on the triangular grid `{(i, j) | i + j ≤ N}` (`N > 0`).
Returns three vertices `v 0, v 1, v 2` of a single elementary triangle colored `0, 1, 2`. -/
theorem sperner2D {N : ℕ} (hN : 0 < N) (c : ℕ × ℕ → Fin 3)
    (h0 : ∀ i j, i + j ≤ N → i = 0 → c (i, j) ≠ 0)
    (h1 : ∀ i j, i + j ≤ N → j = 0 → c (i, j) ≠ 1)
    (h2 : ∀ i j, i + j = N → c (i, j) ≠ 2) :
    ∃ v : Fin 3 → ℕ × ℕ,
      (∀ a, (v a).1 + (v a).2 ≤ N) ∧
      (∀ a, c (v a) = a) ∧
      (∀ a b, (v a).1 ≤ (v b).1 + 1 ∧ (v a).2 ≤ (v b).2 + 1 ∧
        N - (v a).1 - (v a).2 ≤ N - (v b).1 - (v b).2 + 1) := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  let H : ℕ → ℕ → ZMod 2 := fun i j => door (c (i, j)) (c (i + 1, j))
  let V : ℕ → ℕ → ZMod 2 := fun i j => door (c (i, j)) (c (i, j + 1))
  let D : ℕ → ℕ → ZMod 2 := fun i j => door (c (i + 1, j)) (c (i, j + 1))
  let upTri : ℕ → ℕ → ZMod 2 := fun i j => triDoors (c (i, j)) (c (i + 1, j)) (c (i, j + 1))
  let dnTri : ℕ → ℕ → ZMod 2 := fun i j => triDoors (c (i + 1, j + 1)) (c (i + 1, j)) (c (i, j + 1))
  have hup_eq : ∀ i j, upTri i j = H i j + D i j + V i j := by
    intro i j
    simp only [upTri, triDoors, H, D, V, door_comm (c (i, j + 1)) (c (i, j))]
  have hdn_eq : ∀ i j, dnTri i j = V (i + 1) j + D i j + H i (j + 1) := by
    intro i j
    simp only [dnTri, triDoors, H, D, V, door_comm (c (i + 1, j + 1)) (c (i + 1, j)),
      door_comm (c (i, j + 1)) (c (i + 1, j + 1))]
  let S_up : ZMod 2 := ∑ i ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (M + 1 - i), upTri i j
  let S_dn : ZMod 2 := ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range (M - i), dnTri i j
  have hsum_eq :
      S_up + S_dn =
        (∑ i ∈ Finset.range (M + 1), H i 0) +
        (∑ j ∈ Finset.range (M + 1), V 0 j) +
        (∑ i ∈ Finset.range (M + 1), D i (M - i)) := by
    have hup_split :
        S_up =
          (∑ i ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (M + 1 - i), H i j) +
          (∑ i ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (M + 1 - i), D i j) +
          (∑ i ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (M + 1 - i), V i j) := by
      simp only [S_up, hup_eq, Finset.sum_add_distrib]
    have hdn_split :
        S_dn =
          (∑ i ∈ Finset.range M, ∑ j ∈ Finset.range (M - i), V (i + 1) j) +
          (∑ i ∈ Finset.range M, ∑ j ∈ Finset.range (M - i), D i j) +
          (∑ i ∈ Finset.range M, ∑ j ∈ Finset.range (M - i), H i (j + 1)) := by
      simp only [S_dn, hdn_eq, Finset.sum_add_distrib]
    rw [hup_split, hdn_split]
    have hrearr :
        ((∑ i ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (M + 1 - i), H i j) +
          (∑ i ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (M + 1 - i), D i j) +
          (∑ i ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (M + 1 - i), V i j)) +
        ((∑ i ∈ Finset.range M, ∑ j ∈ Finset.range (M - i), V (i + 1) j) +
          (∑ i ∈ Finset.range M, ∑ j ∈ Finset.range (M - i), D i j) +
          (∑ i ∈ Finset.range M, ∑ j ∈ Finset.range (M - i), H i (j + 1))) =
        ((∑ i ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (M + 1 - i), H i j) +
          (∑ i ∈ Finset.range M, ∑ j ∈ Finset.range (M - i), H i (j + 1))) +
        ((∑ i ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (M + 1 - i), V i j) +
          (∑ i ∈ Finset.range M, ∑ j ∈ Finset.range (M - i), V (i + 1) j)) +
        ((∑ i ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (M + 1 - i), D i j) +
          (∑ i ∈ Finset.range M, ∑ j ∈ Finset.range (M - i), D i j)) := by ring
    rw [hrearr, sum_horiz_cancel, sum_vert_cancel, sum_diag_cancel]
  have hH0 : ∑ i ∈ Finset.range (M + 1), H i 0 = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    have hi' : i ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    exact door_eq_zero_of_ne_one (h1 i 0 (by omega) rfl) (h1 (i + 1) 0 (by omega) rfl)
  have hV0 : ∑ j ∈ Finset.range (M + 1), V 0 j = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    have hj' : j ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    exact door_eq_zero_of_ne_zero (h0 0 j (by omega) rfl) (h0 0 (j + 1) (by omega) rfl)
  let b : ℕ → ZMod 2 := fun i => if c (i, M + 1 - i) = 0 then 0 else 1
  have hDhyp : ∑ i ∈ Finset.range (M + 1), D i (M - i) = 1 := by
    have hterm : ∀ i ∈ Finset.range (M + 1), D i (M - i) = b (i + 1) - b i := by
      intro i hi
      have hi' : i ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have h1_eq : M + 1 - (i + 1) = M - i := by omega
      have h2_eq : M - i + 1 = M + 1 - i := by omega
      have ha : c (i + 1, M - i) ≠ 2 := h2 (i + 1) (M - i) (by omega)
      have hb : c (i, M - i + 1) ≠ 2 := h2 i (M - i + 1) (by omega)
      simp only [D, b, h1_eq, ← h2_eq]
      exact door_hypotenuse ha hb
    rw [Finset.sum_congr rfl hterm, Finset.sum_range_sub]
    have hc_end : c (M + 1, 0) = 0 := by
      have hn1 := h1 (M + 1) 0 (by omega) rfl
      have hn2 := h2 (M + 1) 0 (by omega)
      generalize h : c (M + 1, 0) = x at *
      fin_cases x <;> simp_all
    have hc_start : c (0, M + 1) = 1 := by
      have hn0 := h0 0 (M + 1) (by omega) rfl
      have hn2 := h2 0 (M + 1) (by omega)
      generalize h : c (0, M + 1) = x at *
      fin_cases x <;> simp_all
    simp only [b, Nat.sub_self, Nat.sub_zero, hc_end, hc_start]
    decide
  have htotal : S_up + S_dn = 1 := by
    rw [hsum_eq, hH0, hV0, hDhyp, zero_add, zero_add]
  have hne : S_up ≠ 0 ∨ S_dn ≠ 0 := by
    by_contra h
    push Not at h
    rw [h.1, h.2, zero_add] at htotal
    exact zero_ne_one htotal
  rcases hne with hup_ne | hdn_ne
  · obtain ⟨i, hi, hinner⟩ := Finset.exists_ne_zero_of_sum_ne_zero hup_ne
    obtain ⟨j, hj, htri⟩ := Finset.exists_ne_zero_of_sum_ne_zero hinner
    have hij : i + j + 1 ≤ M + 1 := by
      have := Finset.mem_range.mp hi
      have := Finset.mem_range.mp hj
      omega
    have htri1 : upTri i j = 1 := zmod2_eq_one_of_ne_zero htri
    obtain ⟨hpq, hqr, hrp⟩ := (triDoors_eq_one_iff _ _ _).mp htri1
    obtain ⟨v, hvc, hvmem⟩ := permute_rainbow c hpq hqr hrp
    refine ⟨v, fun a => ?_, hvc, fun a b => ?_⟩
    · rcases hvmem a with h | h | h <;> rw [h] <;> dsimp <;> omega
    · rcases hvmem a with ha | ha | ha <;> rcases hvmem b with hb | hb | hb <;>
        rw [ha, hb] <;> dsimp <;> omega
  · obtain ⟨i, hi, hinner⟩ := Finset.exists_ne_zero_of_sum_ne_zero hdn_ne
    obtain ⟨j, hj, htri⟩ := Finset.exists_ne_zero_of_sum_ne_zero hinner
    have hij : i + j + 2 ≤ M + 1 := by
      have := Finset.mem_range.mp hi
      have := Finset.mem_range.mp hj
      omega
    have htri1 : dnTri i j = 1 := zmod2_eq_one_of_ne_zero htri
    obtain ⟨hpq, hqr, hrp⟩ := (triDoors_eq_one_iff _ _ _).mp htri1
    obtain ⟨v, hvc, hvmem⟩ := permute_rainbow c hpq hqr hrp
    refine ⟨v, fun a => ?_, hvc, fun a b => ?_⟩
    · rcases hvmem a with h | h | h <;> rw [h] <;> dsimp <;> omega
    · rcases hvmem a with ha | ha | ha <;> rcases hvmem b with hb | hb | hb <;>
        rw [ha, hb] <;> dsimp <;> omega

end InscribedTetrahedron
