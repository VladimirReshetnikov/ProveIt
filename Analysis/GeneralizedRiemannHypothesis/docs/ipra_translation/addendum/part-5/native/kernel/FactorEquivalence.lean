import Descent
import BoolElim
namespace GRHPort.FactorEquivalence
open LeanProofs.ConciseIPRA LeanProofs.IPRA
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann PacketLanguage PacketPolynomial
open LeanProofs.ConciseIPRA.PTm (app zero succ)
open LeanProofs.IPRA.PTm (num monus pred)
open GRHPort.Scan GRHPort.Division GRHPort.Horner GRHPort.VariableWord GRHPort.LinearWitness GRHPort.Descent GRHPort.BoolElim
open scoped Fm
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000
variable {n : Nat} {Γ : List (Fm PTm n)}
private abbrev one : PTm n := num 1
private abbrev L (h : PTm n) := succ (succ h)
private theorem front (s a h b : PTm n) : Prf PRAAx Γ
    (app productEquals (inputs s a h b) ≐ allPre (program _ row) (L h) (inputs s a h b)) := by
  have len : reads (Γ := Γ) (v "e"+v "h"+1 : E pc) (inputs s a h b) (L h) :=
    (exprAdd ((exprAdd (PRA.proj 1 _) (PRA.proj 3 _)).eqTrans ((succ_add _ _).eqTrans (congrSucc (zero_add _)))) (numRead 1 _)).eqTrans (succ_eq_add_one _).eqSymm
  exact ofBound (allProgram (program _ row)) _ _ _ len

private theorem selectRow : HRow := by
  intro m Δ s a h b j ok within
  exact allAcceptedRow (program _ row) j (L h) (inputs s a h b)
    ((succ_monus_succ _ _).eqTrans within) ((front _ _ _ _).eqSymm.eqTrans ok)

theorem productForcesRoot (s a h b : PTm n) (sm : Prf PRAAx Γ (le (succ a) (base s))) (ok : Prf PRAAx Γ (accept s a h b)) :
    Prf PRAAx Γ (rootTest s a h) := rootFromProduct selectRow s a h b sm ok

private abbrev ctxD := ["p","e","a","d","w"]
private abbrev compare : E ("b"::ctxD) := call productEquals [v "p",v "e",v "a",v "d"-v "e",v "b",v "w"]
abbrev args (s a h : PTm n) := five (base s) one a (succ h) (succ s)

private theorem someFront (s a h : PTm n) : Prf PRAAx Γ
    (app divides (args s a h) ≐ at' (anyP (program _ compare)) (power (base s) h) (args s a h)) := by
  let env := args s a h
  have guard : reads (Γ := Γ) (leB (v "e") (v "d") : E ctxD) env one :=
    topLe (PRA.proj 1 _) (PRA.proj 3 _) ((succ_monus_succ _ _).eqTrans (zero_le _))
  have range : reads (Γ := Γ) (powE (v "p") (v "d"-v "e") : E ctxD) env (power (base s) h) :=
    call2 powR (PRA.proj 0 _) ((exprSub (PRA.proj 3 _) (PRA.proj 1 _)).eqTrans ((succ_monus_succ _ _).eqTrans (monus_zero _)))
  have scan : reads (Γ := Γ) (anyTo "b" (powE (v "p") (v "d"-v "e")) compare : E ctxD) env
      (at' (anyP (program _ compare)) (power (base s) h) env) := ofBound (anyP (program _ compare)) _ _ _ range
  exact (exprMul guard scan).eqTrans (one_mul _)

private theorem evalWord (s a h b : PTm n) : Prf PRAAx Γ (at' (program _ compare) b (args s a h) ≐ app productEquals (inputs s a h b)) := by
  refine (PRA.comp productEquals _ _).eqTrans (congrApp productEquals ?_)
  intro j
  rcases ((by decide : ∀ j : Fin 6, j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5) j) with e|e|e|e|e|e <;> subst j <;>
    first | exact PRA.proj _ _ | exact (exprSub (PRA.proj 4 _) (PRA.proj 2 _)).eqTrans ((succ_monus_succ _ _).eqTrans (monus_zero _))

/-- A successful enumerated linear divisor forces its single residue equation. -/
theorem rootOfDivisor (s a h : PTm n) (sm : Prf PRAAx Γ (le (succ a) (base s)))
    (passes : Prf PRAAx Γ (app divides (args s a h) ≐ one)) : Prf PRAAx Γ (rootTest s a h) := by
  let f := program _ compare
  let x := args s a h
  let N := power (base s) h
  let b := lastAt f N x
  have clipped := (anyAcceptedRow f N x ((someFront _ _ _).eqSymm.eqTrans passes)).andE₂
  have val := (evalWord (Γ := Γ) s a h b).eqTrans (front s a h b)
  have allHit := (congrApp clipR (fun _ => val)).eqSymm.eqTrans clipped
  have prod := (front (Γ := Γ) s a h b).eqTrans (allIsBit _ _ _ allHit)
  exact productForcesRoot s a h b sm prod

/-- Exact object equivalence, with no primality premise. -/
theorem linearDivisorEquivalence (s a h : PTm n) (sm : Prf PRAAx Γ (le (succ a) (base s))) :
    Prf PRAAx Γ (((app divides (args s a h) ≐ one) ⟶ rootTest s a h) ⋏
      (rootTest s a h ⟶ (app divides (args s a h) ≐ one))) :=
  .andI (.impI (rootOfDivisor s a h sm.wk Prf.hyp0)) (.impI (divisorOfRoot s a h sm.wk Prf.hyp0))

#print axioms productForcesRoot
#print axioms rootOfDivisor
#print axioms linearDivisorEquivalence
end GRHPort.FactorEquivalence
