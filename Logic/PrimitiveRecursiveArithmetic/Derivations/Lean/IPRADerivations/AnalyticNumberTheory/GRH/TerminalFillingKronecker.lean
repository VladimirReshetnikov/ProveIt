import IPRADerivations.Foundations.FiniteSetExponential
import IPRADerivations.Foundations.SequenceComposition

/-!
# Distinct terminal monomials at the common Kronecker radix

The exponent is the original sum of numerical powers, with no clipping.
A bound on the total degree permits exact digit recovery, so powers
from different bounded exponent vectors cannot collide.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingKronecker

open_ipra exports
open LeanProofs.IPRA.Foundations.FiniteSetExponential (cB code cB_at rem_of_lt code_lt ev_curry_of_lt)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Probability.ProductPower (dg)
open LeanProofs.IPRA.Combinatorics.BinomialTheorem (congrPw)

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def degreeBody : PTm 2 := entry (var 1) (var 0)

private theorem degree_body_at (A i : PTm n) : inst2 degreeBody i A = entry A i := by
  simp only [degreeBody,inst2,subst_entry,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]

/-- The original sum of exponents over the chosen variable labels. -/
def totalDegree (A N : PTm n) : PTm n := ap2 (sumF degreeBody) N A

private def exponentBody : PTm 2 :=
  entry (sndT (var 1)) (var 0) * pw (fstT (var 1)) (var 0)

/-- The literal exponent of the substituted monomial. -/
def substitutedExponent (A b N : PTm n) : PTm n := ap2 (sumF exponentBody) N (pairT b A)

private theorem exponent_body_at (A b i : PTm n) :
    Γ ⊢[PRAAx] inst2 exponentBody i (pairT b A) ≐ entry A i * pw b i := by
  simp only [exponentBody,inst2,subst_entry,PTm.subst_mul,pw,subst_ap2,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  exact congrMul (entry_congr (snd_pair b A) (.eqRefl i)) (congrPw (fst_pair b A) (.eqRefl i))

private theorem digit_lt_radix (A T N i : PTm n) (h : Γ ⊢[PRAAx] le (totalDegree A N) T)
    (hi : Γ ⊢[PRAAx] lt i N) : Γ ⊢[PRAAx] lt (entry A i) (succ T) := by
  have d : Γ ⊢[PRAAx] le (entry A i) (totalDegree A N) := by
    simpa only [totalDegree,degree_body_at] using term_le_sum degreeBody (x := A) hi
  exact Order.lt_succ_of_le (le_trans d h)

private theorem as_code (A T N : PTm n) (h : Γ ⊢[PRAAx] le (totalDegree A N) T) :
    Γ ⊢[PRAAx] substitutedExponent A (succ T) N ≐ code degreeBody N (succ T) A := by
  refine sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
  let A' := Syn.shift A
  let T' := Syn.shift T
  let N' := Syn.shift N
  let i : PTm (n+1) := var 0
  let Δ := lt i N' :: Γ.map Fm.shift
  have hs : Δ ⊢[PRAAx] le (totalDegree A' N') T' := by
    simpa only [Δ,A',T',N',Fm.shift,Syn.shift,subst_le,totalDegree,subst_ap2] using h.shift.wk
  have hd := digit_lt_radix (Γ := Δ) A' T' N' i hs Prf.hyp0
  have kr := (cB_at (Γ := Δ) degreeBody i (succ T') A')
  rw [degree_body_at] at kr
  have hr := rem_of_lt (Γ := Δ) (congrSucc (pred_succ _).eqSymm) hd
  simpa only [Δ,A',T',N',i,Syn.shift,subst_pairT,ConciseIPRA.PTm.subst_succ] using
    (exponent_body_at (Γ := Δ) A' (succ T') i).eqTrans
      ((congrMul hr (.eqRefl _)).eqSymm.eqTrans kr.eqSymm)

/-- The exponent fits inside the common radix horizon. -/
theorem substituted_exponent_bound (A T N : PTm n) (h : Γ ⊢[PRAAx] le (totalDegree A N) T) :
    Γ ⊢[PRAAx] lt (substitutedExponent A (succ T) N) (pw (succ T) N) :=
  lt_congr (as_code A T N h).eqSymm (.eqRefl _) (code_lt degreeBody (congrSucc (pred_succ _).eqSymm) N A)

/-- Every original exponent is recovered by division and remainder. -/
theorem substituted_exponent_digit (A T N i : PTm n) (h : Γ ⊢[PRAAx] le (totalDegree A N) T)
    (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] dg (succ T) i (substitutedExponent A (succ T) N) ≐ entry A i := by
  have hn : Γ ⊢[PRAAx] lt (inst2 degreeBody i A) (succ T) := by
    rw [degree_body_at]
    exact digit_lt_radix A T N i h hi
  have e : Γ ⊢[PRAAx] dg (succ T) i (substitutedExponent A (succ T) N) ≐ dg (succ T) i (code degreeBody N (succ T) A) :=
    congrAp2 remF (congrAp2 quoF (as_code A T N h) (.eqRefl _)) (.eqRefl _)
  exact e.eqTrans (by simpa only [degree_body_at] using ev_curry_of_lt degreeBody (congrSucc (pred_succ _).eqSymm) hi hn)

private theorem exponent_injective (A B T N i : PTm n)
    (ha : Γ ⊢[PRAAx] le (totalDegree A N) T) (hb : Γ ⊢[PRAAx] le (totalDegree B N) T)
    (h : Γ ⊢[PRAAx] substitutedExponent A (succ T) N ≐ substitutedExponent B (succ T) N)
    (hi : Γ ⊢[PRAAx] lt i N) : Γ ⊢[PRAAx] entry A i ≐ entry B i := by
  have a := substituted_exponent_digit A T N i ha hi
  have b := substituted_exponent_digit B T N i hb hi
  exact a.eqSymm.eqTrans ((congrAp2 remF (congrAp2 quoF h (.eqRefl _)) (.eqRefl _)).eqTrans b)

/-- Agreement at the packed monomial exponent implies agreement at every variable. -/
theorem exponent_injective_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 5
    (le (totalDegree (var 0) (var 3)) (var 2) ⟶ le (totalDegree (var 1) (var 3)) (var 2) ⟶
      substitutedExponent (var 0) (succ (var 2)) (var 3) ≐ substitutedExponent (var 1) (succ (var 2)) (var 3) ⟶
      lt (var 4) (var 3) ⟶ entry (var 0) (var 4) ≐ entry (var 1) (var 4)) :=
  closeUniv 5 (.impI (.impI (.impI (.impI (exponent_injective _ _ _ _ _
    Prf.hyp1.wk.wk Prf.hyp1.wk Prf.hyp1 Prf.hyp0)))))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingKronecker
