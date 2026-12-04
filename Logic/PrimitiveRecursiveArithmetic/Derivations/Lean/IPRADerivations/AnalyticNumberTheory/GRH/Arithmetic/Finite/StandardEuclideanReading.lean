import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.StandardArithmetic
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.Order

/-!
# Standard readings for the Euclidean and equality operations

These readings use the object divisor and Bézout laws and therefore apply
to inputs of the original compiled character evaluators.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.StandardEuclideanReading

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA
  (termValue naturalTerms naturalTerms_sound)
open StandardArithmetic

variable {k : ℕ}

theorem eval_gcd (a b : PTm k) (e : Fin k → Nat) (hb : 0 < termValue b e) :
    termValue (gcd a b) e = Nat.gcd (termValue a e) (termValue b e) := by
  let G := Nat.gcd (termValue a e) (termValue b e)
  let g := termValue (gcd a b) e
  have hB : naturalTerms.Holds (le one b) e := (holds_le one b e).2 hb
  have objectPos : [le one b] ⊢[PRAAx] gcd a b ≐ succ (pred (gcd a b)) :=
    AnalyticNumberTheory.Order.gcd_pos_right (Common.pos_of_one_le Prf.hyp0)
  have gp : 0 < g := (holds_le one (gcd a b) e).1
    (naturalTerms_sound (Common.one_le_of_pos objectPos) e (by simpa))
  have haB := naturalTerms_sound (gcd_dvd_at objectPos) e (by simpa)
  change termValue (rem a (gcd a b)) e = 0 ∧ termValue (rem b (gcd a b)) e = 0 at haB
  rw [eval_rem _ _ _ gp, eval_rem _ _ _ gp] at haB
  have divides : g ∣ G := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero haB.1) (Nat.dvd_of_mod_eq_zero haB.2)
  have bz := naturalTerms_sound (bezout_at (Γ := []) a b) e (by simp)
  let U := Bezout.cur zero one (succ b) a b * b
  let V := Bezout.cur one zero (succ b) a b * a
  change termValue (gcd a b + U) e = termValue V e ∨ termValue (gcd a b + V) e = termValue U e at bz
  rw [eval_add, eval_add] at bz
  have hu : G ∣ termValue U e := by
    dsimp only [U]
    rw [eval_mul]
    exact dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) _
  have hv : G ∣ termValue V e := by
    dsimp only [V]
    rw [eval_mul]
    exact dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) _
  apply Nat.dvd_antisymm divides
  rcases bz with h | h
  · exact (Nat.dvd_add_iff_left hu).2 (h.symm ▸ hv)
  · exact (Nat.dvd_add_iff_left hv).2 (h.symm ▸ hu)

theorem eval_eqb (a b : PTm k) (e : Fin k → ℕ) :
    termValue (eqb a b) e = if termValue a e = termValue b e then 1 else 0 := by
  by_cases h : termValue a e = termValue b e
  · rw [if_pos h]
    have hsem : naturalTerms.Holds (a ≐ b) e := h
    exact eval_eq_single e hsem (eqb_of_eq Prf.hyp0)
  · rw [if_neg h]
    have hsem : naturalTerms.Holds (neg (a ≐ b)) e := h
    exact eval_eq_single e hsem (eqb_of_ne Prf.hyp0)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.StandardEuclideanReading
