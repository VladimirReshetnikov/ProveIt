import DiskBridge

/-! Quantifier-free induction for a coded state and an indexed PR transition.
    Acceptance is nonzero, the exact polarity of neg DiskPort.diskAt. -/
namespace GRHPort.DiskIteration
open LeanProofs.ConciseIPRA LeanProofs.IPRA
open LeanProofs.ConciseIPRA.PTm (app zero succ)
open scoped Fm
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
variable {n : Nat} {Γ : List (Fm PTm n)}

abbrev oneArg (t : PTm n) : Fin 1 → PTm n := fun _ => t
abbrev args (k x seed : PTm n) : Fin 3 → PTm n :=
  Fin.cases k (Fin.cases x (oneArg seed))

/-- Variable order in the step is counter, current state, original seed. -/
def next (f : PR 3) (k x seed : PTm n) := app f (args k x seed)
abbrev state (f : PR 3) (k seed : PTm n) :=
  app (.prec (.proj (0 : Fin 1)) f) (Fin.cases k (oneArg seed))
def ok (b : PR 1) (x : PTm n) : Fm PTm n := (app b (oneArg x) ≐ zero) ⟶ Fm.bot

theorem stateZero (f : PR 3) (seed : PTm n) : Prf PRAAx Γ (state f zero seed ≐ seed) :=
  (PRA.precZero (.proj 0) f (oneArg seed)).eqTrans (PRA.proj 0 (oneArg seed))

theorem stateNext (f : PR 3) (k seed : PTm n) :
    Prf PRAAx Γ (state f (succ k) seed ≐ next f k (state f k seed) seed) :=
  PRA.precSucc (.proj 0) f k (oneArg seed)

private theorem transport (b : PR 1) {x y : PTm n} (h : Prf PRAAx Γ (x ≐ y))
    (accepted : Prf PRAAx Γ (ok b x)) : Prf PRAAx Γ (ok b y) := by
  apply Prf.impI
  apply Prf.impE accepted.wk
  exact (congrApp b (fun _ => h.wk)).eqTrans Prf.hyp0

private theorem subState {m : Nat} (σ : Fin n → PTm m) (f : PR 3) (k seed : PTm n) :
    Syn.subst σ (state f k seed) = state f (Syn.subst σ k) (Syn.subst σ seed) := by
  change app _ _ = app _ _
  congr 1; funext i
  exact Fin.cases rfl (fun _ => rfl) i

private theorem subNext {m : Nat} (σ : Fin n → PTm m) (f : PR 3) (k x seed : PTm n) :
    Syn.subst σ (next f k x seed) = next f (Syn.subst σ k) (Syn.subst σ x) (Syn.subst σ seed) := by
  change app _ _ = app _ _
  congr 1; funext i
  refine Fin.cases rfl (fun j => ?_) i
  exact Fin.cases rfl (fun _ => rfl) j

private theorem subOk {m : Nat} (σ : Fin n → PTm m) (b : PR 1) (x : PTm n) :
    (ok b x).subst σ = ok b (Syn.subst σ x) := by simp [ok,oneArg]

abbrev stepLaw (b : PR 1) (f : PR 3) : Fm PTm 3 :=
  ok b (Syn.var 1) ⟶ ok b (next f (Syn.var 0) (Syn.var 1) (Syn.var 2))

private abbrev invariant (b : PR 1) (f : PR 3) : Fm PTm 2 :=
  ok b (Syn.var 1) ⟶ ok b (state f (Syn.var 0) (Syn.var 1))

/-- A proof of the single uniform step implies a proof at every depth, in iPRA.
    The transition and its empty-context preservation theorem are inputs. -/
theorem iterateAccepted (b : PR 1) (f : PR 3)
    (pres : Prf PRAAx [] (stepLaw b f)) (k seed : PTm n) :
    Prf PRAAx Γ (ok b seed ⟶ ok b (state f k seed)) := by
  have full : Prf PRAAx [] (invariant b f) := by
    apply LeanProofs.IPRA.ind (invariant b f) (show (invariant b f).QF from
      ⟨⟨trivial,trivial⟩,⟨trivial,trivial⟩⟩)
    · simp only [invariant,Fm.subst_imp,subOk,subState,Syn.subst_var,Syn.inst_zero,Syn.inst_one]
      apply Prf.impI
      exact transport b (stateZero f _).eqSymm Prf.hyp0
    · simp only [invariant,Fm.subst_imp,subOk,subState,Syn.subst_var,Syn.repl_zero]
      apply Prf.impI
      let i : PTm 2 := Syn.var 0
      let z : PTm 2 := Syn.var 1
      let Δ := ok b z :: [invariant b f]
      have cur : Prf PRAAx Δ (ok b (state f i z)) := .impE Prf.hyp1 Prf.hyp0
      have one := LeanProofs.IPRA.inst (Γ := Δ) pres (args i (state f i z) z)
      simp only [stepLaw,Fm.subst_imp,subOk,subNext,Syn.subst_var] at one
      exact transport b (stateNext f i z).eqSymm (.impE one cur)
  have out := LeanProofs.IPRA.inst (Γ := Γ) full (Fin.cases k (oneArg seed))
  simp only [invariant,Fm.subst_imp,subOk,subState,Syn.subst_var] at out
  exact out

/-- The literal disk checker, with the repository's nonzero acceptance formula. -/
theorem diskIterate (f : PR 3) (pres : Prf PRAAx [] (stepLaw DiskPort.d_bad_disk.code f))
    (k seed : PTm n) :
    Prf PRAAx Γ (((DiskPort.diskAt seed) ⟶ Fm.bot) ⟶
       ((DiskPort.diskAt (state f k seed)) ⟶ Fm.bot)) :=
  iterateAccepted DiskPort.d_bad_disk.code f pres k seed

/-- Close the seed, state and index variables in the single-step law. -/
def allSteps (b : PR 1) (f : PR 3) (n : Nat) : Fm PTm n :=
  .all (.all (.all (ok b (Syn.var 1) ⟶
       ok b (next f (Syn.var 0) (Syn.var 1) (Syn.var 2)))))

private theorem allStepsShift (b : PR 1) (f : PR 3) (m : Nat) :
    (allSteps b f m).shift = allSteps b f (m+1) := by
  simp [allSteps,Fm.shift,subOk,subNext,Syn.up]

private theorem allStepsAt (b : PR 1) (f : PR 3) (i x z : PTm n)
    (h : Prf PRAAx Γ (allSteps b f n)) :
    Prf PRAAx Γ (ok b x ⟶ ok b (next f i x z)) := by
  have t := Prf.allE i (Prf.allE x (Prf.allE z h))
  simpa [subOk,subNext,Syn.up,Syn.inst,Syn.subst_shift,Syn.subst_subst] using t

/-- A closed object implication, universally quantified in the seed and depth.
    Its induction matrix only tests the seed and the current state. -/
theorem closedIteration (b : PR 1) (f : PR 3) : Prf (n := 0) PRAAx []
    (allSteps b f 0 ⟶ Fm.all (Fm.all (invariant b f))) := by
  apply Prf.impI
  apply Prf.allI
  simp only [List.map_cons,List.map_nil,allStepsShift]
  apply PRA.qfInd (invariant b f) (show (invariant b f).QF from
    ⟨⟨trivial,trivial⟩,⟨trivial,trivial⟩⟩)
  · simp only [invariant,Fm.subst_imp,subOk,subState,Syn.subst_var,Syn.inst_zero,Syn.inst_one]
    apply Prf.impI
    exact transport b (stateZero f _).eqSymm Prf.hyp0
  · simp only [invariant,Fm.subst_imp,subOk,subState,Syn.subst_var,Syn.repl_zero,
      List.map_cons,List.map_nil,allStepsShift]
    apply Prf.impI
    let i : PTm 2 := Syn.var 0
    let z : PTm 2 := Syn.var 1
    let Δ := ok b z :: invariant b f :: [allSteps b f 2]
    have cur : Prf PRAAx Δ (ok b (state f i z)) := .impE Prf.hyp1 Prf.hyp0
    have h : Prf PRAAx Δ (allSteps b f 2) := LeanProofs.IPRA.hyp2
    exact transport b (stateNext f i z).eqSymm
      (.impE (allStepsAt b f i (state f i z) z h) cur)

theorem closedDiskIteration (f : PR 3) : Prf (n := 0) PRAAx []
    (allSteps DiskPort.d_bad_disk.code f 0 ⟶ Fm.all (Fm.all
      ((DiskPort.diskAt (Syn.var 1) ⟶ Fm.bot) ⟶
       (DiskPort.diskAt (state f (Syn.var 0) (Syn.var 1)) ⟶ Fm.bot)))) :=
  closedIteration DiskPort.d_bad_disk.code f

#print axioms closedDiskIteration
#print axioms closedIteration
#print axioms stateZero
#print axioms stateNext
#print axioms iterateAccepted
#print axioms diskIterate
end GRHPort.DiskIteration
