import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.LocalArithmetic.HeckeColengthIrreducibleSearch
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Gaussian.StandardGaussianFiniteFolds

/-!
# Read the existing irreducibility bit as a finite divisibility test

The test scans every positive proper degree and every bounded lower
coefficient word, with the same division test as the packet.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthIrreducibleTestReading

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open PacketLanguage
open RiemannIPRA (termValue term_subst naturalTerms naturalTerms_sound)
open LeanProofs.IPRA.Signum (sg sg_zero)
open StandardArithmetic (eval_eq eval_mul eval_monus eval_add eval_pw holds_le)
open StandardGaussianFiniteFolds (eval_numeral)
open HeckeColengthIrreducibleSearch (monicIrreducibleBit)

set_option autoImplicit false
set_option maxHeartbeats 420000

variable {k : ℕ}

private theorem eval_signum (x : PTm k) (e : Fin k → ℕ) :
    termValue (sg x) e = if termValue x e = 0 then 0 else 1 := by
  split_ifs with h
  · have valid : naturalTerms.Holds (x ≐ zero) e := h.trans (eval_numeral 0 e).symm
    have eq := naturalTerms_sound ((Common.congrSg (Γ := [x ≐ zero]) Prf.hyp0).eqTrans sg_zero) e
      (by simp [valid])
    exact eq.trans (eval_numeral 0 e)
  · have valid := (holds_le one x e).2 (by
      rw [show termValue (one : PTm k) e = 1 from eval_numeral 1 e]
      exact Nat.pos_of_ne_zero h)
    have eq := naturalTerms_sound (sg_of_pos (Γ := [le one x]) Prf.hyp0) e (by simp [valid])
    exact eq.trans (eval_numeral 1 e)

private theorem agg_every_value_congr {name : String} {ctx : List String}
    (body : E (name :: ctx)) (w : Fin ctx.length → PTm k) (J N : PTm k) (e : Fin k → ℕ)
    (equal : termValue J e = termValue N e) :
    termValue (aggAt .everyBit body J w) e = termValue (aggAt .everyBit body N w) e := by
  let g : PTm (k+1) := aggAt .everyBit body (var 0) (fun i ↦ Syn.shift (w i))
  have read (a : PTm k) :
      termValue (aggAt .everyBit body a w) e = termValue g (fun i ↦ termValue (Syn.inst a i) e) := by
    rw [← term_subst]
    simp only [g, subst_aggAt, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift]
  rw [read, read]
  congr 1
  funext i
  refine Fin.cases ?_ (fun _ ↦ ?_) i
  · simpa only [Syn.inst_zero] using equal
  · rfl

private theorem read_every_numeral {name : String} {ctx : List String}
    (body : E (name :: ctx)) (w : Fin ctx.length → PTm k) (e : Fin k → ℕ)
    (n : ℕ) :
    termValue (aggAt .everyBit body (num n) w) e = 1 ↔
      ∀ l < n, 0 < termValue (bodyAt body (num l) w) e := by
  induction n with
  | zero =>
    change termValue (aggAt .everyBit body zero w) e = 1 ↔ _
    rw [StandardArithmetic.eval_eq e (agg_zero_everyBit body w)]
    simp
  | succ n ih =>
    change termValue (aggAt .everyBit body (succ (num n)) w) e = 1 ↔ _
    rw [StandardArithmetic.eval_eq e (agg_all_succ body (num n) w), eval_mul, eval_signum]
    by_cases hz : termValue (bodyAt body (num n) w) e = 0
    · simp only [if_pos hz, Nat.mul_zero, zero_ne_one, false_iff]
      intro H
      exact (Nat.ne_of_gt (H n (Nat.lt_succ_self n))) hz
    · simp only [if_neg hz, Nat.mul_one, ih]
      constructor
      · intro H j hj
        by_cases heq : j = n
        · subst j
          exact Nat.pos_of_ne_zero hz
        · exact H j (by omega)
      · intro H j hj
        exact H j (Nat.lt_trans hj (Nat.lt_succ_self n))

private theorem read_every {name : String} {ctx : List String}
    (body : E (name :: ctx)) (w : Fin ctx.length → PTm k) (J : PTm k) (e : Fin k → ℕ) :
    termValue (aggAt .everyBit body J w) e = 1 ↔
      ∀ l < termValue J e, 0 < termValue (bodyAt body (num l) w) e := by
  rw [agg_every_value_congr body w J (num (termValue J e)) e (eval_numeral _ e).symm]
  exact read_every_numeral body w e _

private theorem eval_zero_bit_pos (x : PTm k) (e : Fin k → ℕ) :
    0 < termValue (zbit x) e ↔ termValue x e = 0 := by
  constructor
  · intro h
    have valid := (holds_le one (zbit x) e).2 (by
      rw [show termValue (one : PTm k) e = 1 from eval_numeral 1 e]
      exact h)
    have eq := naturalTerms_sound (eq_of_eqBit (Γ := [le one (zbit x)]) Prf.hyp0) e (by simp [valid])
    exact eq.trans (eval_numeral 0 e)
  · intro h
    have valid : naturalTerms.Holds (x ≐ num 0) e := h.trans (eval_numeral 0 e).symm
    have eq := naturalTerms_sound (eqBit_of_eq (Γ := [x ≐ num 0]) Prf.hyp0) e (by simp [valid])
    have one : termValue (zbit x) e = 1 := eq.trans (eval_numeral 1 e)
    rw [one]
    exact Nat.zero_lt_one

/-- With positive degree, the existing irreducibility test is one
exactly when all in-range proper monic divisor tests are zero. -/
theorem read_monic_irreducible_test (p d W : PTm k) (e : Fin k → ℕ)
    (hd : 0 < termValue d e) :
    termValue (monicIrreducibleBit p d W) e = 1 ↔
      ∀ t < termValue d e-1,
        ∀ b < (termValue p e)^(t+1),
          termValue (app PacketPolynomial.divides (five p (num t+num 1) (num b) d W)) e = 0 := by
  let args := three p d W
  have hD : naturalTerms.Holds (le (num 1) d) e := (holds_le _ _ e).2 (by rw [eval_numeral]; exact hd)
  have bitD := naturalTerms_sound (leBit_of_le (Γ := [le (num 1) d]) Prf.hyp0) e (by simp [hD])
  have firstFactor : termValue (leBit (num 1) d) e = 1 := bitD.trans (eval_numeral 1 e)
  unfold monicIrreducibleBit
  have irr := StandardArithmetic.eval_eq e (readIrred (three p d W))
  change termValue (app PacketPolynomial.irred args) e =
    termValue (leBit (num 1) d * aggAt .everyBit irrOuter (monus d (num 1)) args) e at irr
  rw [irr, eval_mul, firstFactor, _root_.one_mul, read_every irrOuter args _ e, eval_monus, eval_numeral]
  refine forall_congr' fun t ↦ imp_congr_right fun _ ↦ ?_
  have outer := StandardArithmetic.eval_eq e (readIrrOuter (num t) args)
  change termValue (bodyAt irrOuter (num t) args) e =
    termValue (aggAt .everyBit irrInner (pw p (num t+num 1)) (Fin.cases (num t) args)) e at outer
  rw [outer]
  have maxOne := naturalTerms_sound (every_le_one (Γ := []) irrInner (Fin.cases (num t) args) (pw p (num t+num 1))) e
    (by simp)
  have upper : termValue (aggAt .everyBit irrInner (pw p (num t+num 1)) (Fin.cases (num t) args)) e ≤ 1 :=
    ((holds_le _ _ e).1 maxOne).trans_eq (eval_numeral 1 e)
  rw [show (0 < termValue (aggAt .everyBit irrInner (pw p (num t+num 1)) (Fin.cases (num t) args)) e) ↔
    termValue (aggAt .everyBit irrInner (pw p (num t+num 1)) (Fin.cases (num t) args)) e = 1 from by omega,
    read_every irrInner (Fin.cases (num t) args) _ e, eval_pw, eval_add, eval_numeral, eval_numeral]
  refine forall_congr' fun b ↦ imp_congr_right fun _ ↦ ?_
  rw [StandardArithmetic.eval_eq e (readIrrInner (num b) (num t) args), eval_zero_bit_pos]
  rfl

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthIrreducibleTestReading
