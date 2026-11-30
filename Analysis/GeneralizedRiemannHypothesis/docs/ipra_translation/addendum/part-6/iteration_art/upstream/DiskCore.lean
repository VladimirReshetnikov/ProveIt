import ArithmeticBase
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.PacketLanguage
namespace DiskPort

/-- A scoped primitive-recursive symbol and a certified executable interpretation. -/
structure Op (n : Nat) where
  code : PR n
  run : (Fin n → Nat) → Nat
  correct : ∀ e, value code e = run e

/-- A fold body sees its counter, accumulator and the original environment. -/
inductive Expr : Nat → Type where
  | var {n} (i : Fin n) : Expr n
  | num {n} (v : Nat) : Expr n
  | call {n k} (f : Op k) (xs : Fin k → Expr n) : Expr n
  | branch {n} (c yes no : Expr n) : Expr n
  | bind {n} (x : Expr n) (y : Expr (n+1)) : Expr n
  | loop {n} (bound seed : Expr n) (step : Expr (n+2)) : Expr n

def compile {n} : Expr n → PR n
  | .var i => .proj i
  | .num v => numeral v
  | .call f xs => .comp f.code (fun i => compile (xs i))
  | .branch c yes no => .comp pickR (Fin.cases (compile c) (Fin.cases (compile yes) (fun _ => compile no)))
  | .bind x y => .comp (compile y) (Fin.cases (compile x) (fun i => .proj i))
  | .loop b z s => .comp (.prec (compile z) (compile s))
      (Fin.cases (compile b) (fun i => .proj i))

@[noinline] def strictBind {α : Type} (x : Nat) (body : Nat → α) : α := body x

def interpret {n} : Expr n → (Fin n → Nat) → Nat
  | .var i, e => e i
  | .num v, _ => v
  | .call f xs, e =>
    let args := Vector.ofFn (fun i => interpret (xs i) e)
    f.run (fun i => args[i.val])
  | .branch c yes no, e => if interpret c e = 0 then interpret no e else interpret yes e
  | .bind x y, e => strictBind (interpret x e) (fun v => interpret y (Fin.cases v e))
  | .loop b z s, e =>
    Nat.rec (interpret z e) (fun j a => interpret s (Fin.cases j (Fin.cases a e))) (interpret b e)

private theorem extend_ok {n} (f : PR n) (e : Fin n → Nat) :
  (fun i => value (Fin.cases f (fun j => PR.proj j) i) e) = Fin.cases (value f e) e := by
  funext i
  refine Fin.cases rfl (fun j => ?_) i
  simp

theorem compile_correct {n} (e : Expr n) (a : Fin n → Nat) :
    value (compile e) a = interpret e a := by
  induction e with
  | var => simp [compile, interpret]
  | num v => exact value_numeral v a
  | call f xs ih => simp [compile, interpret, value, f.correct, ih]
  | branch c yes no hc hy hn =>
    simp [compile, interpret, value, pick_ok, hc, hy, hn]
  | bind x y hx hy =>
    rw [compile, value, extend_ok, interpret, strictBind, hy, hx]
  | loop b z s hb hz hs =>
    rw [compile, value, extend_ok, value, interpret]
    simp only [Fin.cases_succ, Fin.cases_zero, hb, hz, hs]

def asOp {n} (e : Expr n) : Op n := ⟨compile e, interpret e,compile_correct e⟩
def o_addR : Op 2 := ⟨addR,_,value_addR⟩
def o_mulR : Op 2 := ⟨mulR,_,value_mulR⟩
def o_subR : Op 2 := ⟨subR,_,value_subR⟩
def o_powR : Op 2 := ⟨powR,_,value_powR⟩
def o_maxR : Op 2 := ⟨maxR,_,value_maxR⟩
def o_isZeroR : Op 1 := ⟨isZeroR,_,value_isZeroR⟩
def o_quotientR : Op 2 := ⟨quotientR,_,value_quotientR⟩
def o_remR : Op 2 := ⟨remR,_,rem_ok⟩
def o_ltR : Op 2 := ⟨ltR,_,lt_ok⟩
def o_leR : Op 2 := ⟨leR,_,le_ok⟩
def o_eqR : Op 2 := ⟨eqR,_,eq_ok⟩
def o_pickR : Op 3 := ⟨pickR,_,pick_ok⟩
def o_bitlenR : Op 1 := ⟨bitlenR,_,bits_ok⟩
def o_gcdR : Op 2 := ⟨gcdR,_,gcd_ok⟩
def o_sqrtR : Op 1 := ⟨sqrtR,_,sqrt_ok⟩
end DiskPort
