import FactorScan
namespace GRHPort.Scan
open LeanProofs.ConciseIPRA LeanProofs.IPRA
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann PacketLanguage PacketPolynomial
open LeanProofs.ConciseIPRA.PTm (app zero succ)
open LeanProofs.IPRA.PTm (num)
open scoped Fm
set_option maxHeartbeats 2000000
variable {n : Nat} {Γ : List (Fm PTm n)}
abbrev primeInput (e : Env 4 n) := app primeCode (fun _ => e 0) ≐ num 1

/-- Degree bound in precisely the domain of the field argument. The guard
is fixed as the prefix grows. All local proofs are object proofs. -/
theorem primeFactorBound (R : PR 5)
    (init : Prf PRAAx [primeInput Syn.var] (app R (push zero Syn.var) ≐ Syn.var 2))
    (consume : Prf PRAAx [primeInput liftEnv] (app (program _ layer) (push count liftEnv) +
      app R (push (succ count) liftEnv) ≐ app R (push count liftEnv)))
    (x : Env 4 n) (hp : Prf PRAAx Γ (primeInput x)) :
    Prf PRAAx Γ (le (app factorSum x) (x 2)) := by
  let f := program _ layer
  let I : Fm PTm 5 := sumPrefix f count liftEnv + app R (push count liftEnv) ≐ liftEnv 2
  let J : Fm PTm 5 := primeInput liftEnv ⟶ I
  have h : Prf PRAAx [] J := by
    apply LeanProofs.IPRA.ind J ⟨trivial,trivial⟩
    · simp only [J, Fm.subst_imp]
      apply Prf.impI
      simp only [primeInput, I, Fm.subst_eq, PTm.subst_num, PTm.subst_add, sumPrefix, PTm.subst_app]
      have e : (fun a => Syn.subst (Syn.inst (zero : PTm 4)) (push (count : PTm 5) liftEnv a)) =
            push zero Syn.var := by funext a; exact Fin.cases rfl (fun _ => rfl) a
      rw [e]
      erw [e]
      exact (congrAdd (sumZero f _) (.eqRefl _)).eqTrans ((zero_add _).eqTrans init)
    · simp only [J, Fm.subst_imp]; apply Prf.impI
      simp only [primeInput, I, Fm.subst_eq, PTm.subst_num, PTm.subst_add, sumPrefix, PTm.subst_app]
      have e : (fun a => Syn.subst (Syn.repl (succ (count : PTm 5))) (push count liftEnv a)) =
            push (succ count) liftEnv := by funext a; exact Fin.cases rfl (fun _ => rfl) a
      rw [e]
      erw [e]
      have hh : Prf PRAAx [primeInput liftEnv,J] I := Prf.impE Prf.hyp1 Prf.hyp0
      exact (congrAdd (sumNext f _ _) (.eqRefl _)).eqTrans <|
        (add_assoc _ _ _).eqTrans <| (congrAdd (.eqRefl _) (consume.weaken (by intro _ hm; have hmem := List.mem_singleton.mp hm; subst_vars; exact List.mem_cons_self))).eqTrans hh
  have out := LeanProofs.IPRA.inst (Γ := Γ) h (push (x 2) x)
  simp only [J, primeInput, I, Fm.subst_imp, Fm.subst_eq, PTm.subst_num, PTm.subst_add,
    sumPrefix, PTm.subst_app] at out
  have e : (fun a => Syn.subst (push (x 2) x) (push (count : PTm 5) liftEnv a)) =
            push (x 2) x := by funext a; exact Fin.cases rfl (fun _ => rfl) a
  rw [e] at out
  erw [e] at out
  have eqsum : Prf PRAAx Γ (sumPrefix f (x 2) x + app R (push (x 2) x) ≐ x 2) := Prf.impE out hp
  exact le_of_eq_add (eqsum.eqSymm.eqTrans (congrAdd (factorRead x).eqSymm (.eqRefl _)))

#print axioms primeFactorBound
end GRHPort.Scan
