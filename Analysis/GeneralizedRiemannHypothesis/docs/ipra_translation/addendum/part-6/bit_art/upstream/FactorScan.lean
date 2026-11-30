import ObjectEndpoint
namespace GRHPort.Scan
open LeanProofs.ConciseIPRA LeanProofs.IPRA
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann PacketLanguage PacketPolynomial
open LeanProofs.ConciseIPRA.PTm (app zero succ)
open LeanProofs.IPRA.PTm (num monus)
open scoped Fm
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
variable {k n : Nat} {Γ : List (Fm PTm n)}
abbrev Env (k n : Nat) := Fin k → PTm n
abbrev push {α : Type} {k : Nat} (x : α) (e : Fin k → α) : Fin (k+1) → α := Fin.cases x e
abbrev pair {α : Type} (a b : α) : Fin 2 → α := push a (fun _ => b)
abbrev emp : Fin 0 → PTm n := Fin.elim0
private theorem two (i : Fin 2) : i=0 ∨ i=1 := by omega

theorem numRead (j : Nat) (env : Env k n) :
    Prf PRAAx Γ (app (numeral j) env ≐ num j) := by
  induction j with
  | zero => exact zeroK_eq _
  | succ a ih => exact (PRA.comp .succ _ _).eqTrans (congrSucc ih)

theorem addRead (env : Env 2 n) :
    Prf PRAAx Γ (app addR env ≐ env 0 + env 1) := by
  have e : app addR env = env 0 + env 1 := by
    change app Sym.add env = app Sym.add _
    congr 1
    funext i
    rcases two i with h|h <;> subst i <;> rfl
  rw [e]; exact .eqRefl _

private theorem mulSym : mulR = Sym.mul := by
  unfold mulR Sym.mul binary
  congr 2
  funext i; rcases two i with h|h <;> subst i <;> rfl

theorem mulRead (env : Env 2 n) :
    Prf PRAAx Γ (app mulR env ≐ env 0 * env 1) := by
  have e : app mulR env = env 0 * env 1 := by
    rw [mulSym]; change app Sym.mul env = app Sym.mul _
    congr 1; funext i; rcases two i with h|h <;> subst i <;> rfl
  rw [e]; exact .eqRefl _

private theorem subSym : reversedSub = Sym.rsub := by
  unfold reversedSub Sym.rsub; congr 2
  funext i; have h : i=0 := by omega
  subst i; rfl

theorem subRead (env : Env 2 n) :
    Prf PRAAx Γ (app subR env ≐ monus (env 0) (env 1)) := by
  refine (PRA.comp reversedSub _ env).eqTrans ?_
  rw [subSym]
  apply congrApp; intro i
  rcases two i with h|h <;> subst i <;> exact PRA.proj _ _

abbrev atStep (f : PR (k+1)) : PR (k+2) :=
  .comp f (Fin.cases (.proj 0) (fun i => .proj i.succ.succ))

theorem stepRead (f : PR (k+1)) (i a : PTm n) (x : Env k n) :
    Prf PRAAx Γ (app (atStep f) (push i (push a x)) ≐ app f (push i x)) := by
  refine (PRA.comp f _ _).eqTrans (congrApp f ?_)
  intro j; refine Fin.cases ?_ (fun t => ?_) j
  · exact PRA.proj 0 _
  · exact PRA.proj t.succ.succ _

abbrev sumSym (f : PR (k+1)) : PR (k+1) :=
  .prec zeroR (binary addR (.proj 1) (atStep f))
abbrev sumPrefix (f : PR (k+1)) (i : PTm n) (x : Env k n) :=
  app (sumSym f) (push i x)
theorem sumZero (f : PR (k+1)) (x : Env k n) :
    Prf PRAAx Γ (sumPrefix f zero x ≐ zero) :=
  (PRA.precZero _ _ _).eqTrans (zeroK_eq _)
theorem sumNext (f : PR (k+1)) (i : PTm n) (x : Env k n) :
    Prf PRAAx Γ (sumPrefix f (succ i) x ≐ sumPrefix f i x + app f (push i x)) :=
  (PRA.precSucc _ _ i x).eqTrans <| (PRA.comp addR _ _).eqTrans <|
    (addRead _).eqTrans (congrAdd (PRA.proj 1 _) (stepRead f i _ x))

abbrev prodSym (f : PR (k+1)) : PR (k+1) :=
  .prec (numeral 1) (binary mulR (.proj 1) (atStep f))
abbrev prodPrefix (f : PR (k+1)) (i : PTm n) (x : Env k n) :=
  app (prodSym f) (push i x)
theorem prodZero (f : PR (k+1)) (x : Env k n) :
    Prf PRAAx Γ (prodPrefix f zero x ≐ num 1) :=
  (PRA.precZero _ _ _).eqTrans (numRead 1 _)
theorem prodNext (f : PR (k+1)) (i : PTm n) (x : Env k n) :
    Prf PRAAx Γ (prodPrefix f (succ i) x ≐ prodPrefix f i x * app f (push i x)) :=
  (PRA.precSucc _ _ i x).eqTrans <| (PRA.comp mulR _ _).eqTrans <|
    (mulRead _).eqTrans (congrMul (PRA.proj 1 _) (stepRead f i _ x))

theorem ofBound (g : PR (k+1)) (bound : PR k) (x : Env k n)
    (b : PTm n) (h : Prf PRAAx Γ (app bound x ≐ b)) :
    Prf PRAAx Γ (app (.comp g (Fin.cases bound (fun i => .proj i))) x ≐ app g (push b x)) := by
  refine (PRA.comp g _ _).eqTrans (congrApp g ?_)
  intro i; exact Fin.cases h (fun j => PRA.proj j x) i

abbrev terms {ctx : List String} (e : E ctx) (x : Env ctx.length n) := app (program ctx e) x
abbrev reads {ctx : List String} (e : E ctx) (x : Env ctx.length n) (y : PTm n) :=
  Prf PRAAx Γ (terms e x ≐ y)

theorem sumRead {ctx : List String} (name : String) (bound : E ctx) (body : E (name::ctx))
    (x : Env ctx.length n) (b : PTm n) (h : reads (Γ := Γ) bound x b) :
    reads (Γ := Γ) (sumTo name bound body) x (sumPrefix (program _ body) b x) :=
  ofBound _ _ _ b h

theorem prodRead {ctx : List String} (name : String) (bound : E ctx) (body : E (name::ctx))
    (x : Env ctx.length n) (b : PTm n) (h : reads (Γ := Γ) bound x b) :
    reads (Γ := Γ) (prodTo name bound body) x (prodPrefix (program _ body) b x) :=
  ofBound _ _ _ b h

def layer : E ["t","p","k","d","w"] :=
  eqB (modE (v "k") (v "t"+1)) 0 * (v "t"+1) *
    (sumTo "a" (powE (v "p") (v "t"+1)) <|
      call irred [v "p",v "t"+1,v "a"] *
      call divides [v "p",v "t"+1,v "a",v "d",v "w"])

theorem factorRead (x : Env 4 n) :
    Prf PRAAx Γ (app factorSum x ≐ sumPrefix (program _ layer) (x 2) x) :=
  sumRead "t" (v "d") layer x (x 2) (PRA.proj 2 _)

abbrev liftEnv : Env k (k+1) := fun j => Syn.var j.succ
abbrev count : PTm (k+1) := Syn.var 0

/-- The same fixed PR symbol R is used at every prefix. Local evidence is
object-theoretic and has no analytic or semantic premise. -/
theorem residual (f R : PR (k+1)) (B : PR k)
    (init : Prf PRAAx [] (app R (push zero Syn.var) ≐ app B Syn.var))
    (consume : Prf PRAAx [] (app f (push count liftEnv) +
      app R (push (succ count) liftEnv) ≐ app R (push count liftEnv)))
    (i : PTm n) (x : Env k n) :
    Prf PRAAx Γ (sumPrefix f i x + app R (push i x) ≐ app B x) := by
  let at' (j : PTm (k+1)) := app R (push j liftEnv)
  let invariant : Fm PTm (k+1) :=
    sumPrefix f count liftEnv + at' count ≐ app B liftEnv
  have substEnv (σ : Env (k+1) n) (y : PTm (k+1)) :
      (fun a => Syn.subst σ (push y liftEnv a)) =
        push (Syn.subst σ y) (fun j => σ j.succ) := by
    funext a; exact Fin.cases rfl (fun _ => rfl) a
  have h : Prf PRAAx [] invariant := by
    apply LeanProofs.IPRA.ind invariant trivial
    · change Prf PRAAx [] ((sumPrefix f count liftEnv + at' count ≐ app B liftEnv).subst _)
      simp only [Fm.subst_eq, PTm.subst_add, sumPrefix, at', PTm.subst_app]
      have e : (fun a => Syn.subst (Syn.inst (zero : PTm k)) (push (count : PTm (k+1)) liftEnv a)) =
            push zero Syn.var := by funext a; exact Fin.cases rfl (fun _ => rfl) a
      rw [e]
      exact (congrAdd (sumZero f _) (.eqRefl _)).eqTrans ((zero_add _).eqTrans init)
    · change Prf PRAAx [invariant] ((sumPrefix f count liftEnv + at' count ≐ app B liftEnv).subst _)
      simp only [Fm.subst_eq, PTm.subst_add, sumPrefix, at', PTm.subst_app]
      have e : (fun a => Syn.subst (Syn.repl (succ (count : PTm (k+1)))) (push count liftEnv a)) =
            push (succ count) liftEnv := by funext a; exact Fin.cases rfl (fun _ => rfl) a
      rw [e]
      exact (congrAdd (sumNext f _ _) (.eqRefl _)).eqTrans <|
        (add_assoc _ _ _).eqTrans <| (congrAdd (.eqRefl _) consume.ofNil).eqTrans Prf.hyp0
  have out := LeanProofs.IPRA.inst (Γ := Γ) h (push i x)
  change Prf PRAAx Γ ((sumPrefix f count liftEnv + at' count ≐ app B liftEnv).subst _) at out
  simp only [Fm.subst_eq, PTm.subst_add, sumPrefix, at', PTm.subst_app, substEnv] at out
  have a : (fun j : Fin k => push i x j.succ) = x := by funext j; rfl
  have b : (fun j : Fin k => Syn.subst (push i x) (liftEnv j)) = x := by funext j; rfl
  rw [a,b] at out
  exact out

theorem factorBound (R : PR 5)
    (init : Prf PRAAx [] (app R (push zero Syn.var) ≐ Syn.var 2))
    (consume : Prf PRAAx [] (app (program _ layer) (push count liftEnv) +
      app R (push (succ count) liftEnv) ≐ app R (push count liftEnv)))
    (x : Env 4 n) : Prf PRAAx Γ (le (app factorSum x) (x 2)) := by
  have h := residual (Γ := Γ) (program _ layer) R (.proj 2)
    (init.eqTrans (PRA.proj 2 _).eqSymm) consume (x 2) x
  exact le_of_eq_add (((PRA.proj 2 x).eqSymm.eqTrans h.eqSymm).eqTrans
    (congrAdd (factorRead x).eqSymm (.eqRefl _)))

#print axioms factorBound
end GRHPort.Scan
