import PacketIntersection
namespace GRHPort.RectangularSums
open LeanProofs.ConciseIPRA LeanProofs.IPRA
open LeanProofs.ConciseIPRA.PTm (app zero succ)
open GRHPort.Scan GRHPort.PacketIntersection
open scoped Fm
set_option maxRecDepth 12000
set_option maxHeartbeats 5000000
variable {k n : Nat} {Γ : List (Fm PTm n)}

abbrev swapF (f : PR (k+2)) : PR (k+2) :=
 .comp f (push (.proj 1) (push (.proj 0) (fun i => .proj i.succ.succ)))
abbrev pairEnv (i j : PTm n) (x : Env k n) := push i (push j x)
private theorem readSwap (f : PR (k+2)) (i j : PTm n) (x : Env k n) :
    Prf PRAAx Γ (app (swapF f) (pairEnv i j x) ≐ app f (pairEnv j i x)) := by
  apply Prf.eqTrans (PRA.comp _ _ _)
  apply congrApp; intro a
  refine Fin.cases ?_ (fun b => ?_) a
  · exact PRA.proj 1 _
  · exact Fin.cases (PRA.proj 0 _) (fun c => PRA.proj c.succ.succ _) b

abbrev rect (f : PR (k+2)) (i j : PTm n) (x : Env k n) :=
  sumPrefix (swapF (sumSym f)) i (push j x)
abbrev column (f : PR (k+2)) (j i : PTm n) (x : Env k n) := sumPrefix f j (push i x)
private theorem outerZero (f : PR (k+2)) (j : PTm n) (x : Env k n) : Prf PRAAx Γ (rect f zero j x ≐ zero) :=
  sumZero _ _
private theorem outerStep (f : PR (k+2)) (i j : PTm n) (x : Env k n) :
    Prf PRAAx Γ (rect f (succ i) j x ≐ rect f i j x+column f j i x) :=
  (sumNext _ _ _).eqTrans (congrAdd (.eqRefl _) (readSwap (sumSym f) i j x))

private theorem subTwo {m : Nat} (σ : Env n m) (f : PR (k+2)) (i j : PTm n) (x : Env k n) :
    Syn.subst σ (app f (pairEnv i j x)) = app f (pairEnv (Syn.subst σ i) (Syn.subst σ j) (fun a => Syn.subst σ (x a))) := by
  change app _ _ = app _ _; congr 1; funext a
  exact Fin.cases rfl (fun b => Fin.cases rfl (fun _ => rfl) b) a
private theorem subRect {m : Nat} (σ : Env n m) (f : PR (k+2)) (i j : PTm n) (x : Env k n) :
    Syn.subst σ (rect f i j x) = rect f (Syn.subst σ i) (Syn.subst σ j) (fun a => Syn.subst σ (x a)) :=
  subTwo _ _ _ _ _
private theorem subCol {m : Nat} (σ : Env n m) (f : PR (k+2)) (i j : PTm n) (x : Env k n) :
    Syn.subst σ (column f i j x) = column f (Syn.subst σ i) (Syn.subst σ j) (fun a => Syn.subst σ (x a)) :=
  subTwo _ _ _ _ _
private abbrev tail1 : Env k (k+1) := fun i => Syn.var i.succ
private abbrev tail2 : Env k (k+2) := fun i => Syn.var i.succ.succ
private abbrev Z (f : PR (k+2)) : Fm PTm (k+1) := rect f (Syn.var 0) zero tail1 ≐ zero
private theorem innerZero (f : PR (k+2)) (i : PTm n) (x : Env k n) : Prf PRAAx Γ (rect f i zero x ≐ zero) := by
  have h : Prf PRAAx [] (Z f) := by
    apply LeanProofs.IPRA.ind _ (show (Z f).QF from trivial)
    · simp only [Z,Fm.subst_eq,subRect,PTm.subst_zero,Syn.subst_var,Syn.inst_zero]
      exact outerZero _ _ _
    · simp only [Z,Fm.subst_eq,subRect,PTm.subst_zero,Syn.subst_var,Syn.repl_zero]
      exact (outerStep _ _ _ _).eqTrans ((congrAdd (show Prf PRAAx [Z f] (Z f) from Prf.hyp0)
        (sumZero _ _)).eqTrans (zero_add _))
  have out := LeanProofs.IPRA.inst (Γ := Γ) h (push i x)
  simp only [Z,Fm.subst_eq,subRect,PTm.subst_zero,tail1,Syn.subst_var] at out
  exact out
private theorem shuffle (a b c d : PTm n) : Prf PRAAx Γ ((a+b)+(c+d) ≐ (a+c)+(b+d)) :=
  (add_assoc _ _ _).eqTrans ((congrAdd (.eqRefl _)
    ((add_assoc _ _ _).eqSymm.eqTrans ((congrAdd (add_comm b c) (.eqRefl _)).eqTrans
      (add_assoc _ _ _)))).eqTrans (add_assoc _ _ _).eqSymm)
private abbrev I (f : PR (k+2)) : Fm PTm (k+2) :=
  let i := (Syn.var 0 : PTm (k+2))
  let j := (Syn.var 1 : PTm (k+2))
  rect f i (succ j) tail2 ≐ rect f i j tail2 + column (swapF f) i j tail2
private theorem innerStep (f : PR (k+2)) (i j : PTm n) (x : Env k n) :
    Prf PRAAx Γ (rect f i (succ j) x ≐ rect f i j x+column (swapF f) i j x) := by
  have h : Prf PRAAx [] (I f) := by
    apply LeanProofs.IPRA.ind _ (show (I f).QF from trivial)
    · simp only [I,Fm.subst_eq,subCol,PTm.subst_add,PTm.subst_succ,Syn.subst_var,Syn.inst_zero,Syn.inst_one]
      exact (outerZero _ _ _).eqTrans ((congrAdd (outerZero _ _ _) (sumZero _ _)).eqTrans (zero_add _)).eqSymm
    · simp only [I,Fm.subst_eq,subCol,PTm.subst_add,PTm.subst_succ,Syn.subst_var,Syn.repl_zero,repl_one]
      let i : PTm (k+2) := Syn.var 0
      let j : PTm (k+2) := Syn.var 1
      let x : Env k (k+2) := tail2
      have ih : Prf PRAAx [I f] (I f) := Prf.hyp0
      have left := (outerStep (Γ := [I f]) f i (succ j) x).eqTrans
        (congrAdd ih (sumNext f j (push i x)))
      have right := congrAdd (outerStep (Γ := [I f]) f i j x)
        ((sumNext (swapF f) i (push j x)).eqTrans (congrAdd (.eqRefl _) (readSwap f i j x)))
      exact left.eqTrans ((shuffle _ _ _ _).eqTrans right.eqSymm)
  have out := LeanProofs.IPRA.inst (Γ := Γ) h (pairEnv i j x)
  simp only [I,Fm.subst_eq,subCol,PTm.subst_add,PTm.subst_succ,tail2,Syn.subst_var] at out
  exact out

private theorem twice (f : PR (k+2)) (j i : PTm n) (x : Env k n) :
    Prf PRAAx Γ (column (swapF (swapF f)) j i x ≐ column f j i x) := by
  apply prefixCongr
  let a : PTm (n+1) := Syn.var 0
  let v := Syn.shift i
  let y : Env k (n+1) := fun t => Syn.shift (x t)
  have env : (fun b => Syn.shift (push i x b)) = push v y := by
    funext b; exact Fin.cases rfl (fun _ => rfl) b
  change Prf _ _ (app _ (push a (fun b => Syn.shift (push i x b))) ≐ app _ (push a (fun b => Syn.shift (push i x b))))
  rw [env]
  exact (readSwap (swapF f) a v y).eqTrans (readSwap f v a y)

private abbrev F (f : PR (k+2)) : Fm PTm (k+2) :=
  rect f (Syn.var 0) (Syn.var 1) tail2 ≐ rect (swapF f) (Syn.var 1) (Syn.var 0) tail2
/-- Interchange two arbitrary finite limits in a sum of any compiled PR body,
    retaining all k object parameters. -/
theorem interchange (f : PR (k+2)) (i j : PTm n) (x : Env k n) :
    Prf PRAAx Γ (rect f i j x ≐ rect (swapF f) j i x) := by
  have p : Prf PRAAx [] (F f) := by
    apply LeanProofs.IPRA.ind _ (show (F f).QF from trivial)
    · simp only [F,Fm.subst_eq,subRect,Syn.subst_var,Syn.inst_zero,Syn.inst_one]
      exact (outerZero _ _ _).eqTrans (innerZero _ _ _).eqSymm
    · simp only [F,Fm.subst_eq,subRect,Syn.subst_var,Syn.repl_zero,repl_one]
      let i : PTm (k+2) := Syn.var 0
      let j : PTm (k+2) := Syn.var 1
      let x : Env k (k+2) := tail2
      have ih : Prf PRAAx [F f] (F f) := Prf.hyp0
      exact (outerStep f i j x).eqTrans ((congrAdd ih (twice f j i x).eqSymm).eqTrans
        (innerStep (swapF f) j i x).eqSymm)
  have out := LeanProofs.IPRA.inst (Γ := Γ) p (pairEnv i j x)
  simp only [F,Fm.subst_eq,subRect,tail2,Syn.subst_var] at out
  exact out
#print axioms interchange
end GRHPort.RectangularSums
