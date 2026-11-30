import FieldTrace
import IPRADerivations.Core.SumReflect
import ProjectReduction
import TraceLift

/-! Exact first-layer count of the original cyclotomic rootDegree in
ConciseIPRA, from its own prime mask and no outside number-theoretic premise. -/
namespace GRHPort.PacketRootCount
open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann PacketLanguage PacketPolynomial
open GRHPort.ExponentDescent GRHPort.Scan GRHPort.PowerCriterion
open GRHPort.RootIndicator GRHPort.PacketIntersection GRHPort.PacketEdges
open GRHPort.StockFermat GRHPort.PrimeField
open GRHPort.FieldTrace
open LeanProofs.IPRA.Foundations.ChineseRemainder
set_option maxRecDepth 24000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem cgMark {s s' d d' x x' : PTm n}
    (a : Γ ⊢[PRAAx] s ≐ s') (b : Γ ⊢[PRAAx] d ≐ d') (c : Γ ⊢[PRAAx] x ≐ x') :
    Γ ⊢[PRAAx] mark s d x ≐ mark s' d' x' := by
  have h := Prf.eqCongr (Γ := Γ) (mark (var 0) (var 1) (var 2) : PTm 3)
    (σ := ![s,d,x]) (σ' := ![s',d',x']) (fun j => by fin_cases j <;> assumption)
  simpa using h
private theorem cgBit {a b : PTm n} (e : Γ ⊢[PRAAx] a ≐ b) : Γ ⊢[PRAAx] eqb a one ≐ eqb b one := by
  have h := Prf.eqCongr (Γ := Γ) (eqb (var 0) one : PTm 1) (σ := ![a]) (σ' := ![b]) (fun j => by fin_cases j; exact e)
  simpa using h

private theorem positiveRow {s a h : PTm n} (ltA : Γ ⊢[PRAAx] lt a (succ s)) :
    Γ ⊢[PRAAx] rootBit s (succ a) h ≐ mark (succ s) (succ h) (succ (monus (succ s) (succ a))) := by
  let p := modulus s
  let x := monus p (succ a)
  have v : Γ ⊢[PRAAx] x ≐ monus (succ s) a := succ_monus_succ _ _
  have small : Γ ⊢[PRAAx] lt x p :=
    (succ_monus_succ _ _).eqTrans (le_congr v.eqSymm (.eqRefl _) (Common.monus_le_self _ _))
  have distinct : Γ ⊢[PRAAx] x ≐ succ (monus (succ s) (succ a)) :=
    Common.monus_succ_of_le ltA
  have y : Γ ⊢[PRAAx] minusResidue p (succ a) ≐ succ (monus (succ s) (succ a)) :=
    (remaindersAgree _ _).eqTrans ((Division.div_mod_of_lt (Prf.eqRefl _) small).andE₂.eqTrans distinct)
  apply cgBit
  exact (remaindersAgree _ _).eqTrans (congrAp2 remF ((powersAgree _ _).eqTrans (congrAp2 powF (.eqRefl _) y)) (.eqRefl _))

private def reversePrefix (N s h : PTm n) :=
  ap2 (sumF (rflBody countB)) N (pairT (succ s) (pairT (succ s) (succ h)))
ipra_subst reversePrefix

private theorem reverseS {N s h : PTm n} (bound : Γ ⊢[PRAAx] lt N (succ s)) :
    Γ ⊢[PRAAx] reversePrefix (succ N) s h ≐ reversePrefix N s h + rootBit s (succ N) h := by
  apply (sum_succ' _ _ _).eqTrans
  apply congrAdd (.eqRefl _)
  rw [inst2_rflBody]
  let y := pairT (succ s) (pairT (succ s) (succ h))
  change Γ ⊢[PRAAx] inst2 countB (monus (fstT y) (succ N)) (sndT y) ≐ _
  simp [countB,inst2]
  apply Prf.eqTrans _ (positiveRow bound).eqSymm
  apply cgMark
  · exact (congrFst (snd_pair _ _)).eqTrans (fst_pair _ _)
  · exact (congrSnd (snd_pair _ _)).eqTrans (snd_pair _ _)
  · exact congrSucc (congrMonus (fst_pair _ _) (.eqRefl _))

private theorem subIndSum {m : Nat} (σ : Fin n → PTm m) (N s h : PTm n) :
    Syn.subst σ (indicatorSum N s h) = indicatorSum (Syn.subst σ N) (Syn.subst σ s) (Syn.subst σ h) := by
  change app _ _ = app _ _; congr 1; funext j; fin_cases j <;> rfl

/-- The zero row and the decreasing positive rows of the actual polynomial
scan give precisely the increasing roots-of-unity count. -/
theorem count_agrees (s h : PTm n) : Γ ⊢[PRAAx] packet s h ≐ count (succ s) (succ s) (succ h) := by
  let P : Fm PTm (n+1) := indicatorSum (succ (var 0)) (Syn.shift s) (Syn.shift h)
    ≐ reversePrefix (var 0) (Syn.shift s) (Syn.shift h)
  have out : Γ ⊢[PRAAx] P.subst (Syn.inst (succ s)) := by
    apply qfIndUpTo (succ s) (P := P) trivial
    · simp only [P,Fm.subst_eq,subIndSum,subst_reversePrefix,PTm.subst_succ,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift]
      exact (sumNext bitSym zero _).eqTrans ((congrAdd (sumZero _ _) ((readBit _ _ _).eqTrans (zeroRow _ _))).eqTrans
        ((zero_add _).eqTrans (sum_zero _ _).eqSymm))
    · ipra_ind_simp [P,subIndSum,subst_reversePrefix,subst_repl_shift]
      apply Prf.impI
      let j : PTm (n+1) := var 0
      let S := Syn.shift s
      let H := Syn.shift h
      have b : (lt j (succ S) :: P :: Γ.map Fm.shift) ⊢[PRAAx] lt j (succ S) := Prf.hyp0
      exact (sumNext bitSym (succ j) _).eqTrans ((congrAdd Prf.hyp1 (readBit S (succ j) H)).eqTrans (reverseS b).eqSymm)
  have h' : Γ ⊢[PRAAx] indicatorSum (modulus s) s h ≐ reversePrefix (succ s) s h := by simpa only [P,Fm.subst_eq,subIndSum,subst_reversePrefix,PTm.subst_succ,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift,modulus] using out
  exact (cycloFirstRootSum s h).eqTrans (h'.eqTrans (sum_reflect countB (succ s) _).eqSymm)

theorem divisor_count {s h k : PTm n} (pr : Γ ⊢[PRAAx] primeBit s ≐ one)
    (prod : Γ ⊢[PRAAx] succ h * succ k ≐ succ s) : Γ ⊢[PRAAx] packet s h ≐ succ h := by
  let p := modulus s
  let d := succ h
  let t := succ k
  have td := (mul_comm t d).eqTrans prod
  apply TraceLift.traceToCount s h d k td
  have tr := root_trace (primeAccepted s pr) prod
  apply (remaindersAgree _ _).eqTrans
  apply (congrAp2 remF (congrMul (.eqRefl t) (count_agrees s h)) (.eqRefl p)).eqTrans
  exact tr.eqTrans ((congrAp2 remF td.eqSymm (.eqRefl p)).eqTrans (remaindersAgree _ _).eqSymm)

/-- Uniform evaluation of the complete first layer at every accepted prime. -/
theorem packet_gcd (s h : PTm n) (pr : Γ ⊢[PRAAx] primeBit s ≐ one) :
    Γ ⊢[PRAAx] packet s h ≐ gcd (succ h) (succ s) := by
  let d := gcd (succ h) (succ s)
  let t := quo (succ s) (succ (pred d))
  have gd := gcd_pos (Γ := Γ) (B := succ s) (Common.succ_pos h)
  have st := setup (Γ := Γ) (Common.succ_pos h) (Common.succ_pos s)
  have ex : Γ ⊢[PRAAx] succ (pred d) * succ (pred t) ≐ succ s :=
    (congrMul (.eqRefl _) st.andE₂.andE₂.eqSymm).eqTrans st.andE₂.andE₁.eqSymm
  exact (ProjectReduction.packetGcdAtPrime s h pr).eqTrans ((divisor_count pr ex).eqTrans gd.eqSymm)

/-- First quantify the prime offset s and then the exponent offset h. -/
abbrev firstLayerSentence : Fm PTm 0 := univ 2 (
  primeBit (var 1) ≐ one ⟶ packet (var 1) (var 0) ≐ gcd (succ (var 0)) (succ (var 1)))

theorem first_layer_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] firstLayerSentence :=
  closeUniv 2 (.impI (packet_gcd (var 1) (var 0) Prf.hyp0))

#print axioms first_layer_closed
#print axioms count_agrees
#print axioms divisor_count
#print axioms packet_gcd
end GRHPort.PacketRootCount
