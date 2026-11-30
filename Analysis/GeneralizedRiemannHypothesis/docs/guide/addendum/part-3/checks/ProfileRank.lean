import Lean

/- The numerical descent used in the report. These lemmas are independent of the
   GRH package and have no assumptions about the existence of arithmetic data. -/
namespace GuideAudit

def rank (e top first : Nat) : Nat := (e + 1) * top + (e - first)

theorem rank_lt_of_top_lt {e a b p q : Nat} (h : a < b) :
    rank e a p < rank e b q := by
  have hmul := Nat.mul_le_mul_left (e + 1) (Nat.succ_le_of_lt h)
  rw [Nat.mul_succ] at hmul
  unfold rank
  omega

theorem rank_lt_of_later_cut {e a p q : Nat} (later : p < q) (hq : q ≤ e) :
    rank e a q < rank e a p := by
  unfold rank
  omega

theorem active_step {e k af ag : Nat} {f g : Nat → Nat}
    (k_bound : k ≤ e) (g_first_bound : ag ≤ e)
    (f_first : af ≤ k) (g_full : g ag = g e)
    (g_mono : ∀ i j, i ≤ j → j ≤ e → g i ≤ g j)
    (f_full : f k = f e) (g_top : g e ≤ f e) (cut_drop : g k < f k) :
    rank e (g e) ag < rank e (f e) af := by
  by_cases smaller : g e < f e
  · exact rank_lt_of_top_lt smaller
  · have heq : g e = f e := by omega
    have later : k < ag := by
      by_cases hle : ag ≤ k
      · have := g_mono ag k hle k_bound
        omega
      · omega
    rw [heq]
    exact rank_lt_of_later_cut (Nat.lt_of_le_of_lt f_first later) g_first_bound

theorem other_step {e af ag : Nat} {f g : Nat → Nat}
    (g_first_bound : ag ≤ e) (f_first : ∀ j, f j = f e → af ≤ j)
    (g_full : g ag = g e) (f_mono : ∀ i j, i ≤ j → j ≤ e → f i ≤ f j)
    (weak : ∀ j, j ≤ e → g j ≤ f j) :
    rank e (g e) ag ≤ rank e (f e) af := by
  by_cases smaller : g e < f e
  · exact Nat.le_of_lt (rank_lt_of_top_lt smaller)
  · have heq : g e = f e := Nat.le_antisymm (weak e (Nat.le_refl _)) (by omega)
    have upper := f_mono ag e g_first_bound (Nat.le_refl _)
    have lower := weak ag g_first_bound
    have hfirst := f_first ag (by omega)
    unfold rank
    rw [heq]
    omega

#print axioms active_step
#print axioms other_step
end GuideAudit
