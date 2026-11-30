import UnitMask
namespace GRHPort.Scan
open LeanProofs.ConciseIPRA LeanProofs.IPRA
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann PacketLanguage PacketPolynomial
open LeanProofs.ConciseIPRA.PTm (app zero succ)
open LeanProofs.IPRA.PTm (num monus)
open scoped Fm
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
variable {n : Nat} {Γ : List (Fm PTm n)}

abbrev env4 (p k d w : PTm n) : Env 4 n := push p (push k (push d (fun _ => w)))
abbrev headCount : E ["t","p","k","d","w"] :=
  sumTo "a" (powE (v "p") (v "t"+1)) <|
    call irred [v "p",v "t"+1,v "a"] * call divides [v "p",v "t"+1,v "a",v "d",v "w"]
abbrev headAt (p d w : PTm n) := terms headCount (push zero (env4 p (num 1) d w))
abbrev layerPrefix (j p d w : PTm n) := sumPrefix (program _ layer) j (env4 p (num 1) d w)

theorem rowZero (p d w : PTm n) :
    Prf PRAAx Γ (app (program _ layer) (push zero (env4 p (num 1) d w)) ≐ headAt p d w) := by
  let x := push zero (env4 p (num 1) d w)
  have t : reads (ctx := ["t","p","k","d","w"]) (Γ := Γ) (v "t"+1) x (num 1) :=
    (exprAdd (PRA.proj 0 _) (numRead 1 _)).eqTrans (zero_add _)
  have mask : reads (ctx := ["t","p","k","d","w"]) (Γ := Γ) (eqB (modE (v "k") (v "t"+1)) 0) x (num 1) :=
    equalZeros (modOneOne (PRA.proj 2 _) t) (numRead 0 _)
  exact (exprMul ((exprMul mask t).eqTrans (one_mul _)) (.eqRefl _)).eqTrans (one_mul _)

theorem rowTail (i p d w : PTm n) :
    Prf PRAAx Γ (app (program _ layer) (push (succ i) (env4 p (num 1) d w)) ≐ zero) := by
  let x := push (succ i) (env4 p (num 1) d w)
  have t : reads (ctx := ["t","p","k","d","w"]) (Γ := Γ) (v "t"+1) x (succ (succ i)) :=
    (exprAdd (PRA.proj 0 _) (numRead 1 _)).eqTrans <|
       (add_succ _ _).eqTrans (congrSucc (add_zero _))
  have mask : reads (ctx := ["t","p","k","d","w"]) (Γ := Γ) (eqB (modE (v "k") (v "t"+1)) 0) x zero :=
    unequalSZ (modOneTwoPlus (PRA.proj 2 _) t) (numRead 0 _)
  exact (exprMul ((exprMul mask t).eqTrans (zero_mul _)) (.eqRefl _)).eqTrans (zero_mul _)

private theorem layerStart (p d w : PTm n) :
    Prf PRAAx Γ (layerPrefix (num 1) p d w ≐ headAt p d w) :=
  (sumNext _ _ _).eqTrans ((congrAdd (sumZero _ _) (rowZero _ _ _)).eqTrans (zero_add _))
private theorem layerTail (i p d w : PTm n) :
    Prf PRAAx Γ (layerPrefix (succ (succ i)) p d w ≐ layerPrefix (succ i) p d w) :=
  (sumNext _ _ _).eqTrans ((congrAdd (.eqRefl _) (rowTail _ _ _ _)).eqTrans (add_zero _))

private theorem subenv {k : Nat} (σ : Env n k) (p d w : PTm n) :
    (fun t => Syn.subst σ (env4 p (num 1) d w t)) =
    env4 (Syn.subst σ p) (num 1) (Syn.subst σ d) (Syn.subst σ w) := by
  funext t; have h : t=0 ∨ t=1 ∨ t=2 ∨ t=3 := by omega
  rcases h with e|e|e|e <;> subst t <;> first | rfl | exact PTm.subst_num _ _
private theorem subpush {k l : Nat} (σ : Env n k) (a : PTm n) (e : Env l n) :
    (fun i => Syn.subst σ (push a e i)) =
    push (Syn.subst σ a) (fun j => Syn.subst σ (e j)) := by
  funext i; exact Fin.cases rfl (fun _ => rfl) i

private theorem subPrefix {k : Nat} (σ : Env n k) (i p d w : PTm n) :
    Syn.subst σ (layerPrefix i p d w) =
      layerPrefix (Syn.subst σ i) (Syn.subst σ p) (Syn.subst σ d) (Syn.subst σ w) := by
  change app _ _ = app _ _
  congr 1
  exact (subpush σ i _).trans (congrArg (push (Syn.subst σ i)) (subenv σ p d w))
private theorem subHead {k : Nat} (σ : Env n k) (p d w : PTm n) :
    Syn.subst σ (headAt p d w) = headAt (Syn.subst σ p) (Syn.subst σ d) (Syn.subst σ w) := by
  change app _ _ = app _ _
  congr 1
  refine (subpush σ zero _).trans ?_
  rw [PTm.subst_zero]
  exact congrArg (push zero) (subenv σ p d w)

private abbrev M : Fm PTm 4 := layerPrefix (succ (Syn.var 0)) (Syn.var 1) (Syn.var 2) (Syn.var 3)
      ≐ headAt (Syn.var 1) (Syn.var 2) (Syn.var 3)

private theorem prefixAll : Prf PRAAx [] M := by
  apply LeanProofs.IPRA.ind M trivial
  · simp only [M, Fm.subst_eq, subPrefix, subHead, PTm.subst_succ, Syn.subst_var,
      Syn.inst_zero, Syn.inst_one, inst_two, inst_three]
    exact layerStart _ _ _
  · simp only [M, Fm.subst_eq, subPrefix, subHead, PTm.subst_succ, Syn.subst_var,
      Syn.repl_zero, repl_one, repl_two, repl_three]
    exact (layerTail _ _ _ _).eqTrans Prf.hyp0

theorem prefixOne (i p d w : PTm n) :
    Prf PRAAx Γ (layerPrefix (succ i) p d w ≐ headAt p d w) := by
  have h := LeanProofs.IPRA.inst (Γ := Γ) prefixAll (env4 i p d w)
  simp only [M, Fm.subst_eq, subPrefix, subHead, PTm.subst_succ, Syn.subst_var] at h
  exact h

theorem factorOne (p i w : PTm n) :
    Prf PRAAx Γ (app factorSum (env4 p (num 1) (succ i) w) ≐ headAt p (succ i) w) :=
  (factorRead _).eqTrans (prefixOne i _ _ _)

#print axioms factorOne
end GRHPort.Scan
