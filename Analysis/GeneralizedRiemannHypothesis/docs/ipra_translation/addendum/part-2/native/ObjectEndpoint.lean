import ClosedAdapter
namespace LeanProofs.IPRA

open LeanProofs.ConciseIPRA
open Syn
open scoped Fm
open ConciseIPRA.PTm (app zero succ)
open PTm (pred monus)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- `a ≤ b`. -/
def le (a b : PTm n) : Fm PTm n := monus a b ≐ zero
theorem le_of_eq_add {a b d : PTm n} (h : Γ ⊢[PRAAx] b ≐ a + d) : Γ ⊢[PRAAx] le a b :=
  (congrMonus (.eqRefl a) h).eqTrans (monus_add a d)

theorem eq_add_of_le {a b : PTm n} (h : Γ ⊢[PRAAx] le a b) : Γ ⊢[PRAAx] b ≐ a + monus b a := by
  have m := monus_max (Γ := Γ) a b
  have e : Γ ⊢[PRAAx] b ≐ monus b a + a :=
    (zero_add b).eqSymm.eqTrans ((congrAdd h (.eqRefl b)).eqSymm.eqTrans m)
  exact e.eqTrans (add_comm _ _)

theorem le_refl (a : PTm n) : Γ ⊢[PRAAx] le a a := monus_self a

theorem zero_le (a : PTm n) : Γ ⊢[PRAAx] le zero a := zero_monus a

theorem le_add_right (a c : PTm n) : Γ ⊢[PRAAx] le a (a + c) := monus_add a c

theorem le_add_left (a c : PTm n) : Γ ⊢[PRAAx] le a (c + a) := le_of_eq_add (add_comm _ _)

theorem le_succ_self (a : PTm n) : Γ ⊢[PRAAx] le a (succ a) := le_of_eq_add (succ_eq_add_one a)
theorem le_trans {a b c : PTm n} (h₁ : Γ ⊢[PRAAx] le a b) (h₂ : Γ ⊢[PRAAx] le b c) :
    Γ ⊢[PRAAx] le a c :=
  le_of_eq_add ((eq_add_of_le h₂).eqTrans <|
    (congrAdd (eq_add_of_le h₁) (.eqRefl _)).eqTrans (add_assoc _ _ _))

theorem zero_or_zero_of_mul {x y : PTm n} (h : Γ ⊢[PRAAx] x * y ≐ zero) :
    Γ ⊢[PRAAx] (x ≐ zero) ⋎ (y ≐ zero) := by
  refine .orE (zero_or_succ x) (.orI₁ Prf.hyp0) (.orI₂ (eq_zero_of_succ_mul (c := pred x) ?_))
  exact (congrMul Prf.hyp0 (.eqRefl y)).eqSymm.eqTrans h.wk

theorem le_total (a b : PTm n) : Γ ⊢[PRAAx] le a b ⋎ le b a :=
  zero_or_zero_of_mul (monus_mul a b)

theorem le_congr {a a' b b' : PTm n} (h₁ : Γ ⊢[PRAAx] a ≐ a') (h₂ : Γ ⊢[PRAAx] b ≐ b')
    (h : Γ ⊢[PRAAx] le a b) : Γ ⊢[PRAAx] le a' b' :=
  (congrMonus h₁.eqSymm h₂.eqSymm).eqTrans h

theorem add_le_add_right {a b : PTm n} (c : PTm n) (h : Γ ⊢[PRAAx] le a b) :
    Γ ⊢[PRAAx] le (a + c) (b + c) := by
  refine le_of_eq_add (d := monus b a) ?_
  exact (congrAdd (eq_add_of_le h) (.eqRefl c)).eqTrans (add_right_comm _ _ _)

theorem add_le_add_left {a b : PTm n} (c : PTm n) (h : Γ ⊢[PRAAx] le a b) :
    Γ ⊢[PRAAx] le (c + a) (c + b) :=
  le_congr (add_comm _ _) (add_comm _ _) (add_le_add_right c h)

theorem mul_le_mul_right {a b : PTm n} (c : PTm n) (h : Γ ⊢[PRAAx] le a b) :
    Γ ⊢[PRAAx] le (a * c) (b * c) :=
  le_of_eq_add (d := monus b a * c) ((congrMul (eq_add_of_le h) (.eqRefl c)).eqTrans (add_mul _ _ _))

theorem mul_le_mul_left {a b : PTm n} (c : PTm n) (h : Γ ⊢[PRAAx] le a b) :
    Γ ⊢[PRAAx] le (c * a) (c * b) :=
  le_congr (mul_comm _ _) (mul_comm _ _) (mul_le_mul_right c h)
/-- Variables: `0 = c` (induction), `1 = a`, `2 = b`. -/
private abbrev mcF : Fm PTm 3 := monus (var 1 + var 0) (var 2 + var 0) ≐ monus (var 1) (var 2)

private theorem monus_add_add₀ : ([] : List (Fm PTm 3)) ⊢[PRAAx] mcF := by
  refine ind _ trivial ?_ ?_
  · ipra_subst'
    exact congrMonus (add_zero _) (add_zero _)
  · ipra_subst'
    exact (congrMonus (add_succ _ _) (add_succ _ _)).eqTrans ((succ_monus_succ _ _).eqTrans Prf.hyp0)

theorem monus_add_add (a b c : PTm n) : Γ ⊢[PRAAx] monus (a + c) (b + c) ≐ monus a b := by
  simpa using inst (Γ := Γ) monus_add_add₀ ((vecEntry c (vecEntry a (vecEntry b Fin.elim0))) : Fin 3 → PTm n)

theorem le_of_add_le_add_right {a b c : PTm n} (h : Γ ⊢[PRAAx] le (a + c) (b + c)) :
    Γ ⊢[PRAAx] le a b := (monus_add_add a b c).eqSymm.eqTrans h

/-- `x ≤ y + z` gives `x ∸ y ≤ z`. -/
theorem Order.monus_le_of_le_add {x y z : PTm n} (h : Γ ⊢[PRAAx] le x (y + z)) :
    Γ ⊢[PRAAx] le (monus x y) z := by
  refine .orE (le_total x y) ?_ ?_
  · exact le_congr (Prf.eqSymm Prf.hyp0) (.eqRefl _) (zero_le z)
  · have hyx : (le y x :: Γ) ⊢[PRAAx] le y x := Prf.hyp0
    exact le_of_add_le_add_right (le_congr ((eq_add_of_le hyx).eqTrans (add_comm _ _)) (add_comm _ _) h.wk)

end LeanProofs.IPRA
namespace GRHPort
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA
open scoped Fm
open LeanProofs.IPRA.PTm (monus)
variable {k : Nat} {Γ : List (Fm PTm k)}

private theorem double_le {x y : PTm k} (h : Prf PRAAx Γ (le x y)) :
    Prf PRAAx Γ (le (x+x) (y+y)) :=
  le_trans (add_le_add_right x h) (add_le_add_left y h)

private theorem double_add (x y : PTm k) :
    Prf PRAAx Γ ((x+y)+(x+y) ≐ (x+x)+(y+y)) :=
  (add_assoc (x+y) x y).eqSymm.eqTrans
    ((congrAdd (add_right_comm x y x) (.eqRefl y)).eqTrans (add_assoc (x+x) y y))

theorem object_dyadic (a b M e f : PTm k)
    (hhu : Prf PRAAx Γ (le a ((M+M)+e))) (hhl : Prf PRAAx Γ (le (M+M) (a+e)))
    (hlu : Prf PRAAx Γ (le b (M+f))) (hll : Prf PRAAx Γ (le M (b+f))) :
    Prf PRAAx Γ (le (monus a (b+b) + monus (b+b) a) ((f+f)+e)) := by
  have hu : Prf PRAAx Γ (le a ((b+b)+((f+f)+e))) := by
    have h1 := le_congr (.eqRefl _) (double_add b f) (double_le hll)
    exact le_trans hhu (le_congr (.eqRefl _) (add_assoc (b+b) (f+f) e) (add_le_add_right e h1))
  have hl : Prf PRAAx Γ (le (b+b) (a+((f+f)+e))) := by
    have h1 := le_congr (.eqRefl _) (double_add M f) (double_le hlu)
    have reorder := (add_right_comm (Γ := Γ) a e (f+f)).eqTrans (add_assoc a (f+f) e)
    exact le_trans h1 (le_congr (.eqRefl _) reorder (add_le_add_right (f+f) hhl))
  refine .orE (le_total (Γ := Γ) a (b+b)) ?_ ?_
  · exact le_congr (add_eq_of_left_zero Prf.hyp0).eqSymm (.eqRefl _)
      (Order.monus_le_of_le_add hl.wk)
  · exact le_congr (add_eq_of_right_zero Prf.hyp0).eqSymm (.eqRefl _)
      (Order.monus_le_of_le_add hu.wk)

theorem object_square (D h A n : PTm k)
    (hD : Prf PRAAx Γ (le D (h*A))) (hh : Prf PRAAx Γ (le (h*h) n)) :
    Prf PRAAx Γ (le (D*D) (n*(A*A))) := by
  have hd := le_trans (mul_le_mul_right D hD) (mul_le_mul_left (h*A) hD)
  have step : Prf PRAAx Γ ((h*A)*(h*A) ≐ (h*h)*(A*A)) := by
    refine (mul_assoc h A (h*A)).eqTrans ?_
    refine (congrMul (.eqRefl h) (mul_assoc A h A).eqSymm).eqTrans ?_
    refine (congrMul (.eqRefl h) (congrMul (mul_comm A h) (.eqRefl A))).eqTrans ?_
    exact (congrMul (.eqRefl h) (mul_assoc h A A)).eqTrans (mul_assoc h h (A*A)).eqSymm
  exact le_trans (le_congr (.eqRefl _) step hd) (mul_le_mul_right (A*A) hh)

theorem object_endpoint (a b M e f h A n : PTm k)
    (hhu : Prf PRAAx Γ (le a ((M+M)+e))) (hhl : Prf PRAAx Γ (le (M+M) (a+e)))
    (hlu : Prf PRAAx Γ (le b (M+f))) (hll : Prf PRAAx Γ (le M (b+f)))
    (hR : Prf PRAAx Γ (le ((f+f)+e) (h*A))) (hh : Prf PRAAx Γ (le (h*h) n)) :
    let D := monus a (b+b) + monus (b+b) a
    Prf PRAAx Γ (monus (D*D) (n*(A*A)) ≐ LeanProofs.ConciseIPRA.PTm.zero) :=
  object_square _ _ _ _ (le_trans (object_dyadic _ _ _ _ _ hhu hhl hlu hll) hR) hh

#print axioms object_endpoint
end GRHPort
