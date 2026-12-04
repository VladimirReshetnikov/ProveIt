import IPRADerivations.AnalyticNumberTheory.Primes.Elementary.Primes
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Factorial.Basic
import IPRADerivations.AnalyticNumberTheory.Riemann.StandardReading

/-!
# Standard natural-number evaluation of the arithmetic used by the GRH tables

Read the original primitive-recursive terms and their object proofs in the
repository's standard natural-number model.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.StandardArithmetic

open LeanProofs.ConciseIPRA
open LeanProofs.IPRA
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue term_subst naturalTerms naturalTerms_sound)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.PacketLanguage
open LeanProofs.ConciseIPRA.PTm (zero succ)
open LeanProofs.IPRA.PTm (monus)
open LeanProofs.ConciseIPRA.Syn (var)
open scoped Fm BigOperators

theorem eval_eq {k : Nat} {s t : PTm k} (e : Fin k → Nat)
    (h : ([] : List (Fm PTm k)) ⊢[PRAAx] s ≐ t) : termValue s e = termValue t e :=
  naturalTerms_sound h e (by simp)

private theorem sym_mul : Sym.mul = mulR := by
  unfold Sym.mul mulR Sym.zeroK zeroR binary
  change PR.prec (.comp .zero _) (.comp Sym.add _) = PR.prec (.comp .zero _) (.comp addR _)
  have h : Sym.add = addR := rfl
  rw [h]
  congr 2
  funext i
  fin_cases i <;> rfl

private theorem sym_rsub : Sym.rsub = reversedSub := by
  unfold Sym.rsub reversedSub Sym.pred predR
  congr 2
  funext i
  fin_cases i
  rfl

private theorem value_reversedSub (x y : Nat) : value reversedSub ![y, x] = x - y := by
  have h := value_subR ![x, y]
  rw [subR, binary, value] at h
  convert h using 1
  · congr 1
    funext i
    fin_cases i <;> rfl
  · rfl

@[simp] theorem eval_add {k : Nat} (s t : PTm k) (e : Fin k → Nat) :
    termValue (s + t) e = termValue s e + termValue t e := by
  change value addR (fun i => termValue (![s, t] i) e) = _
  rw [value_addR]
  rfl

@[simp] theorem eval_mul {k : Nat} (s t : PTm k) (e : Fin k → Nat) :
    termValue (s * t) e = termValue s e * termValue t e := by
  change value Sym.mul (fun i => termValue (![s, t] i) e) = _
  rw [sym_mul, value_mulR]
  rfl

@[simp] theorem eval_monus {k : Nat} (s t : PTm k) (e : Fin k → Nat) :
    termValue (monus s t) e = termValue s e - termValue t e := by
  change value Sym.rsub (fun i => termValue (![t, s] i) e) = _
  rw [sym_rsub]
  convert value_reversedSub (termValue s e) (termValue t e) using 2
  funext i
  fin_cases i <;> rfl

@[simp] theorem eval_succ {k : Nat} (s : PTm k) (e : Fin k → Nat) :
    termValue (succ s) e = termValue s e + 1 := rfl

@[simp] theorem eval_var {k : Nat} (i : Fin k) (e : Fin k → Nat) :
    termValue (var i) e = e i := rfl

@[simp] theorem eval_zero {k : Nat} (e : Fin k → Nat) : termValue zero e = 0 := rfl

@[simp] theorem eval_two {k : Nat} (e : Fin k → Nat) : termValue two e = 2 := rfl

theorem eval_ap2 {k : Nat} (f : PR 2) (s t : PTm k) (e : Fin k → Nat) :
    termValue (ap2 f s t) e = value f ![termValue s e, termValue t e] := by
  change value f (fun i => termValue (![s, t] i) e) = _
  congr 1
  funext i
  fin_cases i <;> rfl

private theorem eval_powF (x y : Nat) : value powF ![y, x] = x ^ y := by
  induction y with
  | zero =>
    have h := eval_eq (fun _ : Fin 1 => x) (pw_zero (var 0 : PTm 1))
    simpa only [pw, eval_ap2, eval_succ, eval_zero, eval_var, Nat.pow_zero] using h
  | succ y ih =>
    have h := eval_eq ![x, y] (pw_succ (var 0 : PTm 2) (var 1))
    simpa only [pw, eval_ap2, eval_mul, eval_succ, eval_var, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Nat.pow_succ, ih] using h

@[simp] theorem eval_pw {k : Nat} (s t : PTm k) (e : Fin k → Nat) :
    termValue (pw s t) e = termValue s e ^ termValue t e := by
  rw [pw, eval_ap2, eval_powF]

theorem holds_le {k : Nat} (s t : PTm k) (e : Fin k → Nat) :
    naturalTerms.Holds (le s t) e ↔ termValue s e ≤ termValue t e := by
  change termValue (monus s t) e = 0 ↔ _
  rw [eval_monus, Nat.sub_eq_zero_iff_le]


/-- The standard reading of an equality under one object-language assumption. -/
theorem eval_eq_single {k : Nat} {A : Fm PTm k} {s t : PTm k} (e : Fin k → Nat)
    (hA : naturalTerms.Holds A e) (h : [A] ⊢[PRAAx] s ≐ t) : termValue s e = termValue t e :=
  naturalTerms_sound h e (by simpa)

theorem holds_lt {k : Nat} (s t : PTm k) (e : Fin k → Nat) :
    naturalTerms.Holds (lt s t) e ↔ termValue s e < termValue t e := by
  rw [lt, holds_le, eval_succ]
  rfl

private theorem eval_divmod {k : Nat} (s t : PTm k) (e : Fin k → Nat) (h : 0 < termValue t e) :
    termValue (quo s t) e = termValue s e / termValue t e ∧
      termValue (rem s t) e = termValue s e % termValue t e := by
  change termValue (ap2 quoF s t) e = _ ∧ termValue (ap2 remF s t) e = _
  rw [eval_ap2, eval_ap2]
  generalize termValue s e = x
  generalize termValue t e = y at h ⊢
  cases y with
  | zero => omega
  | succ d =>
    let v : Fin 2 → Nat := ![x, d]
    have spec := naturalTerms_sound (div_mod (Γ := []) (var 0 : PTm 2) (var 1)) v (by simp)
    have value : termValue (var 0) v = termValue (succ (var 1)) v *
        termValue (quo (var 0) (succ (var 1))) v + termValue (rem (var 0) (succ (var 1))) v :=
      (show termValue (var 0) v = termValue
          (succ (var 1) * quo (var 0) (succ (var 1)) + rem (var 0) (succ (var 1))) v from spec.1).trans
        (by simp only [eval_add, eval_mul])
    have bounded := (holds_lt _ _ v).1 spec.2
    change termValue (rem (var 0) (succ (var 1))) v < d + 1 at bounded
    change x = (d+1) * termValue (quo (var 0) (succ (var 1))) v +
      termValue (rem (var 0) (succ (var 1))) v at value
    constructor
    · calc
        _ = termValue (quo (var 0) (succ (var 1))) v := (eval_ap2 quoF _ _ v).symm
        _ = x / (d + 1) := by
          rw [value, Nat.mul_add_div (Nat.succ_pos d), Nat.div_eq_of_lt bounded, Nat.add_zero]
    · calc
        _ = termValue (rem (var 0) (succ (var 1))) v := (eval_ap2 remF _ _ v).symm
        _ = x % (d + 1) := by
          rw [value, Nat.mul_add_mod, Nat.mod_eq_of_lt bounded]

@[simp] theorem eval_quo {k : Nat} (s t : PTm k) (e : Fin k → Nat) (h : 0 < termValue t e) :
    termValue (quo s t) e = termValue s e / termValue t e :=
  (eval_divmod s t e h).1

@[simp] theorem eval_rem {k : Nat} (s t : PTm k) (e : Fin k → Nat) (h : 0 < termValue t e) :
    termValue (rem s t) e = termValue s e % termValue t e :=
  (eval_divmod s t e h).2

@[simp] theorem eval_shift {k : Nat} (s : PTm k) (e : Fin k → Nat) (x : Nat) :
    termValue (Syn.shift s) (Fin.cases x e) = termValue s e := by
  rw [Syn.shift, term_subst]
  rfl

/-- The object primality predicate means ordinary natural primality on the standard model. -/
theorem holds_prime_of_prime {k : Nat} (p : PTm k) (e : Fin k → Nat) (hp : Nat.Prime (termValue p e)) :
    naturalTerms.Holds (Primes.prime p) e := by
  refine ⟨(holds_le _ _ e).2 hp.two_le, ?_⟩
  intro d hd hdp hz
  have h₂ : 2 ≤ d := by
    have h := (holds_le _ _ (Fin.cases d e)).1 hd
    rw [eval_two, eval_var] at h
    exact h
  have hlt := (holds_lt _ _ (Fin.cases d e)).1 hdp
  rw [eval_shift, eval_var] at hlt
  change d < termValue p e at hlt
  change termValue (rem (Syn.shift p) (var 0)) (Fin.cases d e) = 0 at hz
  have hpos : 0 < termValue (var 0 : PTm (k+1)) (Fin.cases d e) := by
    change 0 < d
    omega
  rw [eval_rem _ _ _ hpos, eval_shift, eval_var] at hz
  have hdiv := Nat.dvd_of_mod_eq_zero (show termValue p e % d = 0 from hz)
  change False
  rcases hp.eq_one_or_self_of_dvd d hdiv with h | h <;> omega

/-- Ordinary primality follows from the object primality predicate at a natural valuation. -/
theorem prime_of_holds_prime {n : ℕ} (p : PTm n) (e : Fin n → ℕ) (h : naturalTerms.Holds (Primes.prime p) e) :
    Nat.Prime (termValue p e) := by
  refine Nat.prime_def_lt'.2 ⟨(holds_le _ _ e).1 h.1, ?_⟩
  intro d hd hlt hdiv
  apply h.2 d
  · exact (holds_le two (var 0) (Fin.cases d e)).2 (by rw [eval_two, eval_var]; exact hd)
  · exact (holds_lt (var 0) (Syn.shift p) (Fin.cases d e)).2 (by rwa [eval_shift, eval_var])
  · change termValue (rem (Syn.shift p) (var 0)) (Fin.cases d e) = 0
    have hd' : 0 < termValue (var 0 : PTm (n+1)) (Fin.cases d e) := by change 0 < d; omega
    rw [eval_rem _ _ _ hd', eval_shift, eval_var]
    exact Nat.mod_eq_zero_of_dvd hdiv

/-- Evaluate a binary body at the values of its actual instantiated arguments. -/
theorem eval_inst2 {k : Nat} (C : PTm 2) (x y : PTm k) (e : Fin k → Nat) :
    termValue (inst2 C x y) e = termValue C ![termValue x e, termValue y e] := by
  rw [inst2, term_subst]
  congr 1
  funext i
  fin_cases i <;> rfl

theorem eval_sumF {k : Nat} (C : PTm 2) (N z : PTm k) (e : Fin k → Nat) :
    termValue (ap2 (sumF C) N z) e = ∑ i ∈ Finset.range (termValue N e), termValue C ![i, termValue z e] := by
  rw [eval_ap2]
  generalize termValue z e = y
  generalize termValue N e = n
  induction n with
  | zero =>
    have h := eval_eq (fun _ : Fin 1 => y) (sum_zero C (var 0 : PTm 1))
    simpa only [eval_ap2, eval_var, eval_zero, Finset.range_zero, Finset.sum_empty] using h
  | succ n ih =>
    have h := eval_eq (![n, y]) (sum_succ' C (var 0 : PTm 2) (var 1))
    change termValue (ap2 (sumF C) (succ (var 0 : PTm 2)) (var 1)) ![n,y] =
      termValue (ap2 (sumF C) (var 0) (var 1) + inst2 C (var 0) (var 1)) ![n,y] at h
    simpa only [eval_ap2, eval_add, eval_succ, eval_var, eval_inst2, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Finset.sum_range_succ, ih] using h

/-- Read the compiled factorial, whose auxiliary argument does not affect the value. -/
theorem eval_factF {k : Nat} (s t : PTm k) (e : Fin k → Nat) :
    termValue (ap2 factF s t) e = (termValue s e).factorial := by
  rw [eval_ap2]
  generalize termValue t e = y
  generalize termValue s e = n
  induction n with
  | zero =>
    have h := eval_eq (fun _ : Fin 1 => y) (fact_zero (var 0 : PTm 1))
    simpa only [eval_ap2, eval_var, eval_zero, eval_succ, Nat.factorial_zero] using h
  | succ n ih =>
    have h := eval_eq (![n,y]) (fact_succ (var 0 : PTm 2) (var 1))
    simpa only [eval_ap2, eval_var, eval_succ, eval_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Nat.factorial_succ, Nat.mul_comm (n + 1), ih] using h

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.StandardArithmetic
