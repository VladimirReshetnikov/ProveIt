import LinearWitness
namespace GRHPort.Backward
open LeanProofs.ConciseIPRA LeanProofs.IPRA
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann PacketLanguage PacketPolynomial
open LeanProofs.ConciseIPRA.PTm (app zero succ)
open LeanProofs.IPRA.PTm (num monus pred)
open GRHPort.Scan GRHPort.Division GRHPort.Horner GRHPort.RadixWitness GRHPort.VariableWord GRHPort.LinearWitness
open scoped Fm
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000
variable {n : Nat} {Γ : List (Fm PTm n)}
private abbrev one : PTm n := num 1
private theorem absurdLe {x : PTm n} (h : Prf PRAAx Γ (le (succ x) x)) (z : Fm PTm n) : Prf PRAAx Γ z :=
  succ_ne_zero' z (((congrMonus (succ_eq_add_one _) (.eqRefl _)).eqTrans (add_monus' _ _)).eqSymm.eqTrans h)
private theorem smallSpan {u v p z c d : PTm n} (uSmall : Prf PRAAx Γ (le (succ u) p))
    (eu : Prf PRAAx Γ (z+u ≐ c*p)) (ev : Prf PRAAx Γ (z+v ≐ d*p)) : Prf PRAAx Γ (le (succ (c*p)) (succ d*p)) := by
  have a := le_congr ((congrSucc eu).eqTrans (Prf.eqRefl _)) (.eqRefl _) (le_congr (add_succ _ _) (.eqRefl _) (add_le_add_left z uSmall))
  have b := add_le_add_right (Γ := Γ) p (le_add_right z v)
  exact le_trans a (le_congr (.eqRefl _) ((congrAdd ev (.eqRefl _)).eqTrans (succ_mul _ _).eqSymm) b)
private theorem boundsEqual {p c d : PTm n} (a : Prf PRAAx Γ (le (succ (c*p)) (succ d*p)))
    (b : Prf PRAAx Γ (le (succ (d*p)) (succ c*p))) : Prf PRAAx Γ (c ≐ d) := by
  refine .orE (le_total c d) ?_ ?_
  · refine .orE (lt_or_eq_of_le Prf.hyp0) ?_ Prf.hyp0
    exact absurdLe (le_trans b.wk.wk (mul_le_mul_right p Prf.hyp0)) _
  · refine .orE (lt_or_eq_of_le Prf.hyp0) ?_ Prf.hyp0.eqSymm
    exact absurdLe (le_trans a.wk.wk (mul_le_mul_right p Prf.hyp0)) _

/-- There is exactly one small modular complement to any natural number. -/
theorem uniqueComplement (z u s : PTm n) (small : Prf PRAAx Γ (le (succ u) (succ s)))
    (cancel : Prf PRAAx Γ (R (z+u) (succ s) ≐ zero)) :
    Prf PRAAx Γ (u ≐ complement z (succ s)) := by
  let p := succ s
  let v := complement z p
  let c := Q (z+u) p
  let d := Q (z+v) p
  have bound : Prf PRAAx Γ (le (succ v) p) := (euclidean _ s).andE₂
  have uEq : Prf PRAAx Γ (z+u ≐ c*p) := (euclidean _ s).andE₁.eqTrans ((congrAdd (.eqRefl _) cancel).eqTrans (add_zero _))
  have vEq : Prf PRAAx Γ (z+v ≐ d*p) := (euclidean _ s).andE₁.eqTrans ((congrAdd (.eqRefl _) (complementCancels z s)).eqTrans (add_zero _))
  have eq := boundsEqual (smallSpan small uEq vEq) (smallSpan bound vEq uEq)
  exact add_left_cancel (uEq.eqTrans ((congrMul eq (.eqRefl _)).eqTrans vEq.eqSymm))

/-- A single accepted interior coefficient forces its predecessor. -/
theorem forcedDigit (s a h j t : PTm n) (b : PTm n)
    (bounded : Prf PRAAx Γ (le (succ (C (base s) h b j)) (base s)))
    (next : Prf PRAAx Γ (C (base s) h b (succ j) ≐ D (base s) a t))
    (row : Prf PRAAx Γ (R (a*C (base s) h b (succ j) + C (base s) h b j) (base s) ≐ zero)) :
    Prf PRAAx Γ (C (base s) h b j ≐ D (base s) a (succ t)) := by
  have eq := cgR (congrAdd (congrMul (Prf.eqRefl a) next) (Prf.eqRefl (C (base s) h b j))) (Prf.eqRefl (base s))
  exact (uniqueComplement (a*D (base s) a t) _ (succ s) bounded (eq.eqSymm.eqTrans row)).eqTrans (dNext _ _ _).eqSymm

#print axioms uniqueComplement
#print axioms forcedDigit
end GRHPort.Backward
