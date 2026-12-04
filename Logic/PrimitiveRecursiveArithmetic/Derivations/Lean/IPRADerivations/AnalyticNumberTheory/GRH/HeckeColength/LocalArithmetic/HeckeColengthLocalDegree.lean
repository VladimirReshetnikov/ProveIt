import IPRADerivations.AnalyticNumberTheory.GRH.Certificates.Reports.ScanState
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.StandardEuclideanReading
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Gaussian.StandardGaussianFiniteFolds
import IPRADerivations.Foundations.BooleanizationCorollaries
import Mathlib.Data.Nat.Totient
import Mathlib.GroupTheory.OrderOfElement

/-!
# Compute the marked Frobenius order from residue arithmetic

A bounded search tests positive exponents up to the conductor. For
the marked local field, the residue being exponentiated is the
negative rational prime modulo that conductor.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthLocalDegree

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA
  (termValue naturalTerms naturalTerms_sound)
open LeanProofs.IPRA.Foundations.BooleanizationCorollaries
  (first first_le first_found first_before inst2_nf nf)
open StandardArithmetic (eval_succ eval_rem eval_pw eval_monus holds_lt)
open StandardEuclideanReading (eval_eqb)
open StandardGaussianFiniteFolds (eval_numeral)

set_option autoImplicit false
set_option maxHeartbeats 550000

variable {k : ℕ} {Γ : List (Fm PTm k)}

private def orderBit (u q n : PTm k) : PTm k := eqb (rem (pw u (succ n)) q) one

ipra_subst orderBit [subst_eqb, subst_ap2]

private def orderBody : PTm 2 := orderBit (fstT (var 1)) (sndT (var 1)) (var 0)

private theorem order_body_at (u q n : PTm k) :
    Γ ⊢[PRAAx] inst2 orderBody n (pairT u q) ≐ orderBit u q n := by
  simp only [orderBody, inst2, subst_orderBit, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_congr (orderBit (var 0) (var 1) (var 2) : PTm 3)
    with [fst_pair u q, snd_pair u q, .eqRefl n]

private theorem order_candidate_cases (u q n : PTm k) :
    Γ ⊢[PRAAx] (inst2 orderBody n (pairT u q) ≐ zero) ⋎ (inst2 orderBody n (pairT u q) ≐ one) := by
  have h := order_body_at (Γ := Γ) u q n
  exact .orE (LeanProofs.IPRA.AnalyticNumberTheory.GRH.bit_cases (eqb_le_one _ _))
    (.orI₁ (h.wk.eqTrans Prf.hyp0)) (.orI₂ (h.wk.eqTrans Prf.hyp0))

private def orderOffset (u q : PTm k) : PTm k := first orderBody q (pairT u q)

ipra_subst orderOffset [first, Search.mu, subst_ap2, subst_pairT]

/-- The least positive return exponent, or `q+1` on failure. -/
def modularOrder (u q : PTm k) : PTm k := succ (orderOffset u q)

ipra_subst modularOrder [subst_orderOffset]

/-- The candidate for the original local degree uses `-p` modulo
the conductor of the CM source field. -/
def markedLocalDegree (p q : PTm k) : PTm k := modularOrder (monus q (rem p q)) q

ipra_subst markedLocalDegree [subst_modularOrder, subst_ap2]

private theorem order_offset_found (u q : PTm k)
    (h : Γ ⊢[PRAAx] lt (orderOffset u q) q) :
    Γ ⊢[PRAAx] orderBit u q (orderOffset u q) ≐ one :=
  (order_body_at u q _).eqSymm.eqTrans (first_found orderBody (order_candidate_cases u q _) h)

private theorem order_offset_before (u q n : PTm k)
    (h : Γ ⊢[PRAAx] lt n (orderOffset u q)) : Γ ⊢[PRAAx] orderBit u q n ≐ zero :=
  (order_body_at u q _).eqSymm.eqTrans (first_before orderBody (order_candidate_cases u q _) h)

private theorem order_offset_of_witness (u q n : PTm k)
    (h : Γ ⊢[PRAAx] lt n q) (hPass : Γ ⊢[PRAAx] orderBit u q n ≐ one) :
    Γ ⊢[PRAAx] lt (orderOffset u q) q := by
  have pass := (order_body_at u q n).eqTrans hPass
  have nf0 : Γ ⊢[PRAAx] inst2 (nf orderBody) n (pairT u q) ≐ zero := by
    rw [inst2_nf]
    exact (congrMonus (.eqRefl one) pass).eqTrans (monus_self one)
  exact (Search.search_found nf0 h).andE₁

private theorem read_order_bit (u q n : PTm k) (e : Fin k → ℕ) (hq : 1 < termValue q e)
    (U : (ZMod (termValue q e))ˣ) (hu : (U : ZMod (termValue q e)) = termValue u e) :
    termValue (orderBit u q n) e = if U^(termValue n e+1) = 1 then 1 else 0 := by
  have castPowers : (((termValue u e)^(termValue n e+1) : ℕ) : ZMod (termValue q e))
      = ↑(U^(termValue n e+1)) := by rw [Nat.cast_pow, Units.val_pow_eq_pow_val, hu]
  have eq : (termValue u e)^(termValue n e+1) % termValue q e = 1 ↔ U^(termValue n e+1) = 1 := by
    rw [← ZMod.val_natCast, castPowers]
    refine ⟨fun H ↦ Units.ext ?_, ?_⟩
    · have h := congrArg (Nat.cast : ℕ → ZMod (termValue q e)) H
      haveI : NeZero (termValue q e) := ⟨by omega⟩
      simpa only [ZMod.natCast_zmod_val, Nat.cast_one, Units.val_one] using h
    · intro h
      rw [h, Units.val_one, ← Nat.cast_one, ZMod.val_cast_of_lt hq]
  unfold orderBit
  rw [eval_eqb, show termValue (one : PTm k) e = 1 from eval_numeral 1 e,
    eval_rem _ _ e (Nat.zero_lt_of_lt hq), eval_pw, eval_succ]
  simp only [eq]

/-- The exact bounded program returns the order of the same residue
class in the standard natural model. -/
theorem modular_order_reads (u q : PTm k) (e : Fin k → ℕ) (hq : 1 < termValue q e)
    (U : (ZMod (termValue q e))ˣ) (hu : (U : ZMod (termValue q e)) = termValue u e) :
    termValue (modularOrder u q) e = orderOf U := by
  let Q := termValue q e
  haveI : NeZero Q := ⟨by omega⟩
  letI : Fintype (ZMod Q)ˣ := Fintype.ofFinite _
  have hPos : 0 < orderOf U := orderOf_pos U
  have hBound : orderOf U ≤ Q := orderOf_le_card_univ.trans
    ((ZMod.card_units_eq_totient Q).trans_le (Nat.totient_le Q))
  let n : PTm k := num (orderOf U-1)
  have nEval : termValue n e+1 = orderOf U := by
    rw [show termValue n e = orderOf U-1 from eval_numeral _ e]
    omega
  have nlt := (holds_lt n q e).2 (by omega)
  have nPass : naturalTerms.Holds (orderBit u q n ≐ one) e := by
    change termValue (orderBit u q n) e = termValue one e
    rw [read_order_bit u q n e hq U hu, nEval, pow_orderOf_eq_one, if_pos rfl,
      show termValue (one : PTm k) e = 1 from eval_numeral 1 e]
  let r := orderOffset u q
  let Δ := [orderBit u q n ≐ one, lt n q]
  have rBound := naturalTerms_sound (order_offset_of_witness (Γ := Δ) u q n Prf.hyp0.wk Prf.hyp0) e
    (by simp [Δ, nlt, nPass])
  have rPass := naturalTerms_sound (order_offset_found (Γ := [lt r q]) u q Prf.hyp0) e (by simp [r, rBound])
  change termValue (orderBit u q r) e = termValue one e at rPass
  have comesBack : U^(termValue r e+1) = 1 := by
    by_contra! notReturn
    rw [read_order_bit u q r e hq U hu, if_neg notReturn,
      show termValue (one : PTm k) e = 1 from eval_numeral 1 e] at rPass
    exact Nat.zero_ne_one rPass
  have min : orderOf U ≤ termValue r e+1 := Nat.le_of_dvd (Nat.succ_pos _)
    (orderOf_dvd_iff_pow_eq_one.2 comesBack)
  have max : termValue r e+1 ≤ orderOf U := by
    by_contra! larger
    have before := (holds_lt n r e).2 (by omega)
    have bit0 := naturalTerms_sound (order_offset_before (Γ := [lt n r]) u q n Prf.hyp0) e (by simp [before])
    change termValue (orderBit u q n) e = termValue zero e at bit0
    exact Nat.zero_ne_one ((eval_numeral 0 e).symm.trans (bit0.symm.trans (nPass.trans (eval_numeral 1 e))))
  rw [modularOrder, eval_succ]
  exact Nat.le_antisymm max min

/-- The same program reads the Frobenius order for a unit representing
the negative marked prime. -/
theorem marked_local_degree_reads (p q : PTm k) (e : Fin k → ℕ) (hq : 1 < termValue q e)
    (U : (ZMod (termValue q e))ˣ) (hu : (U : ZMod (termValue q e)) = -(termValue p e : ZMod (termValue q e))) :
    termValue (markedLocalDegree p q) e = orderOf U := by
  apply modular_order_reads _ q e hq U
  rw [hu, eval_monus, eval_rem _ _ _ (Nat.zero_lt_of_lt hq),
    Nat.cast_sub (Nat.mod_lt _ (Nat.zero_lt_of_lt hq)).le, ZMod.natCast_mod,
    ZMod.natCast_self, _root_.zero_sub]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthLocalDegree
