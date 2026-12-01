import Std
notation "ℕ" => Nat
namespace LeanProofs.ConciseIPRA
/-- Primitive recursive function symbols of a given arity. -/
inductive PR : ℕ → Type
  | zero : PR 0
  | succ : PR 1
  | proj {k : ℕ} (i : Fin k) : PR k
  | comp {m k : ℕ} (f : PR m) (gs : Fin m → PR k) : PR k
  | prec {k : ℕ} (f : PR k) (g : PR (k + 2)) : PR (k + 1)
/-- Case analysis on `Fin (n + 2)` at index `1`, which `simp` writes as a numeral. -/
@[simp] theorem finCases_one {α : Sort _} {n : ℕ} (a : α) (f : Fin (n + 1) → α) :
    (Fin.cases a f : Fin (n + 2) → α) 1 = f 0 := rfl
end LeanProofs.ConciseIPRA
@[simp] private theorem recZeroCompat {f : Nat → Sort u} (z : f 0)
    (s : (n : Nat) → f n → f (n+1)) : Nat.rec z s 0 = z := rfl

/-! Imported from the packet `analytic-number-theory/riemann_hypotheses_ipra_2026-11-20`,
`PacketLanguage.lean`: the namespace is placed under `LeanProofs.IPRA.AnalyticNumberTheory.Riemann`, the imports
are rewritten to the library, and axioms are audited in `Checks/Axioms.lean`. -/

/-! A small front end for constructing the repository's actual PR symbols.
Names below are checked against their finite scope at elaboration. A bounded
aggregate adds a counter to the scope; compilation supplies the accumulator
separately, so nested ranges can read every outer parameter. -/
namespace LeanProofs.IPRA.AnalyticNumberTheory.Riemann.PacketLanguage
open LeanProofs.ConciseIPRA

abbrev R := PR
def zeroR {n : Nat} : R n := .comp .zero Fin.elim0
def sucR {n : Nat} (f : R n) : R n := .comp .succ (fun _ => f)
def numeral {n : Nat} : Nat → R n
  | 0 => zeroR
  | k+1 => sucR (numeral k)
def binary {n : Nat} (f : R 2) (x y : R n) : R n :=
  .comp f (Fin.cases x (fun _ => y))
def addR : R 2 := .prec (.proj 0) (sucR (.proj 1))
def mulR : R 2 := .prec zeroR (binary addR (.proj 1) (.proj 2))
def predR : R 1 := .prec .zero (.proj 0)
def reversedSub : R 2 := .prec (.proj 0) (.comp predR (fun _ => .proj 1))
def subR : R 2 := binary reversedSub (.proj 1) (.proj 0)
def powR : R 2 := binary
  (.prec (numeral 1) (binary mulR (.proj 1) (.proj 2))) (.proj 1) (.proj 0)
def isZeroR : R 1 := .prec (numeral 1) zeroR
def clipR : R 1 := .prec .zero (numeral 1)
def maxR : R 2 := binary addR (.proj 0) (binary subR (.proj 1) (.proj 0))

inductive Aggregate where
  | total | product | maximum | someBit | everyBit

inductive E : List String → Type where
  | var {ctx : List String} (i : Fin ctx.length) : E ctx
  | num {ctx : List String} (k : Nat) : E ctx
  | app {ctx : List String} {k : Nat} (f : PR k) (args : Fin k → E ctx) : E ctx
  | agg {ctx : List String} (kind : Aggregate) (name : String) (bound : E ctx) (body : E (name :: ctx)) : E ctx

def program (ctx : List String) : E ctx → R ctx.length
  | .var i => .proj i
  | .num k => numeral k
  | .app f args => .comp f (fun i => program ctx (args i))
  | .agg kind name bound body =>
    let b := program (name :: ctx) body
    let atStep : R (ctx.length + 2) :=
      .comp b (Fin.cases (.proj 0) (fun i => .proj i.succ.succ))
    let acc : R (ctx.length + 2) := .proj 1
    let init : R ctx.length := match kind with
      | .product | .everyBit => numeral 1
      | _ => zeroR
    let step := match kind with
      | .total => binary addR acc atStep
      | .product => binary mulR acc atStep
      | .maximum => binary maxR acc atStep
      | .someBit => .comp clipR (fun _ => binary addR acc atStep)
      | .everyBit => binary mulR acc (.comp clipR (fun _ => atStep))
    .comp (.prec init step) (Fin.cases (program ctx bound) (fun i => .proj i))

variable {ctx : List String}
def v (name : String) (h : ctx.idxOf name < ctx.length := by decide) : E ctx :=
  .var ⟨ctx.idxOf name, h⟩
def call {k : Nat} (f : R k) (args : List (E ctx)) (h : args.length = k := by rfl) : E ctx :=
  .app f (fun i => args[i.val]'(h ▸ i.isLt))

instance {k : Nat} : OfNat (E ctx) k := ⟨.num k⟩
instance : Add (E ctx) := ⟨fun a b => call addR [a,b]⟩
instance : Sub (E ctx) := ⟨fun a b => call subR [a,b]⟩
instance : Mul (E ctx) := ⟨fun a b => call mulR [a,b]⟩
def powE (a b : E ctx) := call powR [a,b]
instance : HPow (E ctx) (E ctx) (E ctx) := ⟨fun a b => call powR [a,b]⟩
def leB (a b : E ctx) : E ctx := call isZeroR [a-b]
def eqB (a b : E ctx) : E ctx := leB a b * leB b a
def iteE (test yes no : E ctx) : E ctx := call clipR [test] * yes + call isZeroR [test] * no

def sumTo (j : String) (b : E ctx) (s : E (j::ctx)) := E.agg .total j b s
def prodTo (j : String) (b : E ctx) (s : E (j::ctx)) := E.agg .product j b s
def maxTo (j : String) (b : E ctx) (s : E (j::ctx)) := E.agg .maximum j b s
def anyTo (j : String) (b : E ctx) (s : E (j::ctx)) := E.agg .someBit j b s
def allTo (j : String) (b : E ctx) (s : E (j::ctx)) := E.agg .everyBit j b s

/-- Quotient by positive b is the largest candidate i ≤ a with i*b ≤ a.
Division by zero gives zero; the residual a - (a / 0) * 0 equals a. -/
def quotientR := program ["a","b"] <|
  iteE (v "b") (maxTo "i" (v "a"+1) (v "i" * leB (v "i"*v "b") (v "a"))) 0
def divE (a b : E ctx) := call quotientR [a,b]
def modE (a b : E ctx) := a - divE a b * b
def digitE (word base index : E ctx) := modE (divE word (base ^ index)) base

/-- Floor of the binary logarithm on positive integers, totalized at zero. -/
def logCode := program ["x"] <|
  maxTo "i" (v "x" + 1) (v "i" * leB (powE 2 (v "i")) (v "x"))
def primeCode := program ["p"] <|
  leB 2 (v "p") * allTo "i" (v "p" - 2)
    (eqB (eqB (modE (v "p") (v "i"+2)) 0) 0)
end LeanProofs.IPRA.AnalyticNumberTheory.Riemann.PacketLanguage

/-! Imported from the packet `analytic-number-theory/riemann_hypotheses_ipra_2026-11-20`,
`CompilerSemantics.lean`: the namespace is placed under `LeanProofs.IPRA.AnalyticNumberTheory.Riemann`, the imports
are rewritten to the library, and axioms are audited in `Checks/Axioms.lean`. -/

/-! Semantics in the standard natural numbers. The compiler theorem checks
    the indexing of nested loops against an independent interpretation of
    the source expressions. It is a theorem about syntax and evaluation. -/
namespace LeanProofs.IPRA.AnalyticNumberTheory.Riemann.PacketLanguage
open LeanProofs.ConciseIPRA

/-- Interpretation of a fixed, well-founded PR syntax tree. This Lean
    metatheoretic function is not a primitive recursive universal evaluator. -/
def value : {k : Nat} → PR k → (Fin k → Nat) → Nat
  | _, .zero, _ => 0
  | _, .succ, e => e 0 + 1
  | _, .proj i, e => e i
  | _, .comp f gs, e => value f (fun i => value (gs i) e)
  | _, .prec f g, e =>
    let params := fun i => e i.succ
    Nat.rec (value f params)
      (fun j a => value g (Fin.cases j (Fin.cases a params))) (e 0)

private theorem value_comp {m k} (f : R m) (g : Fin m → R k) (e : Fin k → Nat) :
    value (.comp f g) e = value f (fun i => value (g i) e) := by rw [value]

private theorem value_prec {k} (f : R k) (g : R (k+2)) (e : Fin (k+1) → Nat) :
    value (.prec f g) e = Nat.rec (value f (fun i => e i.succ))
      (fun j a => value g (Fin.cases j (Fin.cases a (fun i => e i.succ)))) (e 0) := by rw [value]

@[simp] theorem value_proj {k} (i : Fin k) (e : Fin k → Nat) : value (.proj i) e = e i := by rw [value]
@[simp] theorem value_zeroR {k} (e : Fin k → Nat) : value zeroR e = 0 := by simp [zeroR, value_comp, value]
@[simp] theorem value_sucR {k} (f : R k) (e : Fin k → Nat) : value (sucR f) e = value f e + 1 := by
  simp [sucR, value_comp, value]
@[simp] theorem value_numeral {k} (n : Nat) (e : Fin k → Nat) :
    value (numeral n) e = n := by induction n <;> simp [numeral, *]

private def pairEnv (a b : Nat) : Fin 2 → Nat := Fin.cases a (fun _ => b)

private theorem value_binary {n} (f : R 2) (x y : R n) (e : Fin n → Nat) :
    value (binary f x y) e = value f (pairEnv (value x e) (value y e)) := by
  rw [binary, value_comp]
  congr 1
  funext i
  refine Fin.cases rfl (fun _ => rfl) i

@[simp] private theorem pairEnv_zero (a b : Nat) : pairEnv a b 0 = a := rfl
@[simp] private theorem pairEnv_one (a b : Nat) : pairEnv a b 1 = b := rfl

private theorem twoCases {α : Sort _} {n : Nat} (a : α) (g : Fin (n+2) → α) :
    (Fin.cases a g : Fin (n+3) → α) 2 = g 1 := rfl

theorem value_addR (e : Fin 2 → Nat) : value addR e = e 0 + e 1 := by
  simp only [addR, value_prec, value_proj, value_sucR, finCases_one, Fin.cases_zero]
  generalize e 0 = x
  induction x with
  | zero => simp
  | succ j ih => simpa [Nat.succ_add] using congrArg Nat.succ ih

theorem value_mulR (e : Fin 2 → Nat) : value mulR e = e 0 * e 1 := by
  simp only [mulR, value_prec, value_zeroR, value_binary, value_addR, pairEnv_zero, pairEnv_one,
    value_proj, twoCases, finCases_one, Fin.cases_zero]
  change Nat.rec (motive := fun _ => Nat) 0 (fun _ a => a + e 1) (e 0) = _
  generalize e 0 = x
  induction x with
  | zero => simp
  | succ j ih => exact (congrArg (· + e 1) ih).trans (Nat.succ_mul j (e 1)).symm

theorem value_predR (e : Fin 1 → Nat) : value predR e = (e 0).pred := by
  simp only [predR, value_prec, value_proj, Fin.cases_zero]
  cases e 0 <;> rfl

private theorem value_revSub (e : Fin 2 → Nat) : value reversedSub e = e 1 - e 0 := by
  simp only [reversedSub, value_prec, value_comp, value_proj, value_predR, finCases_one]
  change Nat.rec (motive := fun _ => Nat) (e 1) (fun _ a => a.pred) (e 0) = _
  generalize e 0 = x
  induction x with
  | zero => rfl
  | succ j ih => change (Nat.rec (motive := fun _ => Nat) (e 1) (fun _ a => a.pred) j).pred = e 1 - (j + 1)
                 rw [ih, Nat.pred_eq_sub_one, Nat.sub_sub]

theorem value_subR (e : Fin 2 → Nat) : value subR e = e 0 - e 1 := by
  simp [subR, value_binary, value_revSub]

theorem value_powR (e : Fin 2 → Nat) : value powR e = e 0 ^ e 1 := by
  simp only [powR, value_binary, pairEnv_zero, pairEnv_one, value_prec, value_numeral,
    value_mulR, value_proj, twoCases, finCases_one, Fin.cases_zero]
  change Nat.rec (motive := fun _ => Nat) 1 (fun _ a => a * e 0) (e 1) = _
  generalize e 1 = x
  induction x with
  | zero => rfl
  | succ j ih => exact (congrArg (· * e 0) ih).trans (Nat.pow_succ (e 0) j).symm

def bit (x : Nat) := if x = 0 then 0 else 1

theorem value_clipR (e : Fin 1 → Nat) : value clipR e = bit (e 0) := by
  rw [clipR, value_prec]
  cases e 0 <;> simp [bit, value]

theorem value_isZeroR (e : Fin 1 → Nat) : value isZeroR e = (if e 0 = 0 then 1 else 0) := by
  rw [isZeroR, value_prec]
  cases e 0 <;> simp

theorem value_maxR (e : Fin 2 → Nat) : value maxR e = max (e 0) (e 1) := by
  simp only [maxR, value_binary, value_addR, value_subR, value_proj, pairEnv_zero, pairEnv_one]
  omega

/-- Left fold over 0,1,...,n−1. -/
def overRange (initial : Nat) (update : Nat → Nat → Nat) (n : Nat) : Nat :=
  Nat.rec initial (fun j a => update j a) n

def Aggregate.initial : Aggregate → Nat
  | .product | .everyBit => 1
  | _ => 0

def Aggregate.combine : Aggregate → Nat → Nat → Nat
  | .total, a, b => a+b
  | .product, a, b => a*b
  | .maximum, a, b => max a b
  | .someBit, a, b => bit (a+b)
  | .everyBit, a, b => a * bit b

/-- A direct interpreter of the source language. Its loop body sees the
    counter followed by the old environment; it never sees the accumulator. -/
def denote {ctx : List String} : E ctx → (Fin ctx.length → Nat) → Nat
  | .var i, e => e i
  | .num n, _ => n
  | .app f args, e => value f (fun i => denote (args i) e)
  | .agg k _ b s, e =>
    overRange k.initial (fun i a => k.combine a (denote s (Fin.cases i e))) (denote b e)

private theorem value_cons {n k : Nat} (r : R n) (rs : Fin k → R n) (e : Fin n → Nat) :
    (fun i => value (Fin.cases r rs i) e) = Fin.cases (value r e) (fun i => value (rs i) e) := by
  funext i
  exact Fin.cases rfl (fun _ => rfl) i

private def aggInit {n : Nat} : Aggregate → R n
  | .product | .everyBit => numeral 1
  | _ => zeroR

private def aggStep {n : Nat} (kind : Aggregate) (body : R (n+1)) : R (n+2) :=
  let arg : R (n+2) := .comp body (Fin.cases (.proj 0) (fun i => .proj i.succ.succ))
  let acc : R (n+2) := .proj 1
  match kind with
  | .total => binary addR acc arg
  | .product => binary mulR acc arg
  | .maximum => binary maxR acc arg
  | .someBit => .comp clipR (fun _ => binary addR acc arg)
  | .everyBit => binary mulR acc (.comp clipR (fun _ => arg))

private theorem program_agg {ctx} (k : Aggregate) (name : String)
    (b : E ctx) (s : E (name::ctx)) :
    program ctx (.agg k name b s) =
      .comp (.prec (aggInit k) (aggStep k (program _ s)))
        (Fin.cases (program _ b) (fun i => .proj i)) := by cases k <;> rfl

private theorem aggInit_ok {n} (k : Aggregate) (e : Fin n → Nat) :
    value (aggInit k) e = k.initial := by cases k <;> simp [aggInit, Aggregate.initial]

private theorem aggStep_ok {n} (k : Aggregate) (b : R (n+1)) (i a : Nat) (e : Fin n → Nat) :
    value (aggStep k b) (Fin.cases i (Fin.cases a e)) =
      k.combine a (value b (Fin.cases i e)) := by
  cases k <;> simp only [aggStep, Aggregate.combine, value_binary, value_addR, value_mulR,
    value_maxR, value_clipR, pairEnv_zero, pairEnv_one, value_proj, finCases_one,
    Fin.cases_zero, value_comp, value_cons, Fin.cases_succ]

/-- Compilation preserves the value at every assignment and for any nesting
    of the five bounded aggregates. -/
theorem value_program {ctx : List String} (s : E ctx) (e : Fin ctx.length → Nat) :
    value (program ctx s) e = denote s e := by
  induction s with
  | var i => exact value_proj i e
  | num n => exact value_numeral n e
  | app f args ih =>
    change value (.comp f (fun i => program _ (args i))) e = _
    simp only [value_comp, denote, ih]
  | agg k name b s hb hs =>
    rw [program_agg, value_comp, value_cons, value_prec]
    simp only [value_proj, Fin.cases_succ, Fin.cases_zero, hb, denote, overRange,
      aggInit_ok, aggStep_ok, hs]

end LeanProofs.IPRA.AnalyticNumberTheory.Riemann.PacketLanguage

/-! Imported from the packet `analytic-number-theory/riemann_hypotheses_ipra_2026-11-20`,
`PolynomialCode.lean`: the namespace is placed under `LeanProofs.IPRA.AnalyticNumberTheory.Riemann`, the imports
are rewritten to the library, and axioms are audited in `Checks/Axioms.lean`. -/

/-!
The primitive-recursive symbols compiled here use the five constructors of
ProveIt's PR syntax. A degree-e monic polynomial over F_p is represented by
a base-p word for the e coefficients below the leading 1.
-/
namespace LeanProofs.IPRA.AnalyticNumberTheory.Riemann.PacketPolynomial

open LeanProofs.ConciseIPRA PacketLanguage

/-- Base-p encoding of the reduction of the lower coefficients. The leading
monomial is implicit. H+2 is the base of the two input words. -/
def residueWord : PR 5 := program ["d","H","u","v","p"] <|
  sumTo "i" (v "d") <|
    (modE
      (digitE (v "u") (v "H"+2) (v "i") +
        v "p" - modE (digitE (v "v") (v "H"+2) (v "i")) (v "p"))
      (v "p")) * powE (v "p") (v "i")

/-- Read coefficient j of the monic polynomial (d,w) at base p. -/
def monicAt : PR 4 := program ["p","d","w","j"] <|
  iteE (eqB (v "j") (v "d")) 1
    (iteE (leB (v "j"+1) (v "d")) (digitE (v "w") (v "p") (v "j")) 0)

/-- Compare (e,a)(h,b) with (e+h,w) coefficient by coefficient. -/
def productEquals : PR 6 := program ["p","e","a","h","b","w"] <|
  allTo "j" (v "e"+v "h"+1) <|
    eqB
      (modE
        (sumTo "i" (v "j"+1) <|
          call monicAt [v "p",v "e",v "a",v "i"] *
          call monicAt [v "p",v "h",v "b",v "j"-v "i"])
        (v "p"))
      (call monicAt [v "p",v "e"+v "h",v "w",v "j"])

/-- Test if the monic (e,a) divides the monic (d,w), by enumerating
the p^(d−e) possible monic quotients. -/
def divides : PR 5 := program ["p","e","a","d","w"] <|
  leB (v "e") (v "d") *
    (anyTo "b" (powE (v "p") (v "d"-v "e")) <|
      call productEquals [v "p",v "e",v "a",v "d"-v "e",v "b",v "w"])

/-- A positive-degree monic polynomial is irreducible iff it has no proper
monic divisor of positive degree. -/
def irred : PR 3 := program ["p","e","a"] <|
  leB 1 (v "e") *
    (allTo "t" (v "e"-1) <|
      allTo "b" (powE (v "p") (v "t"+1)) <|
        eqB (call divides [v "p",v "t"+1,v "b",v "e",v "a"]) 0)

/-- Sum the degrees of the distinct factors of F of degree dividing k. -/
def factorSum : PR 4 := program ["p","k","d","w"] <|
  sumTo "t" (v "d") <|
    eqB (modE (v "k") (v "t"+1)) 0 * (v "t"+1) *
      (sumTo "a" (powE (v "p") (v "t"+1)) <|
        call irred [v "p",v "t"+1,v "a"] *
        call divides [v "p",v "t"+1,v "a",v "d",v "w"])

/-- At a prime p and k>0 this is deg gcd(F, X^(p^k)-X). For k=0 it is
deg gcd(F,0)=d. Values at p<2 are totalized to zero. -/
def rootDegree : PR 6 := program ["d","H","u","v","p","k"] <|
  iteE (leB 2 (v "p"))
    (iteE (eqB (v "k") 0) (v "d")
      (call factorSum [v "p",v "k",v "d",
        call residueWord [v "d",v "H",v "u",v "v",v "p"]]))
    0

end LeanProofs.IPRA.AnalyticNumberTheory.Riemann.PacketPolynomial

/-! Imported from the packet `analytic-number-theory/riemann_hypotheses_ipra_2026-11-20`,
`Hypotheses.lean`: the namespace is placed under `LeanProofs.IPRA.AnalyticNumberTheory.Riemann`, the imports
are rewritten to the library, and axioms are audited in `Checks/Axioms.lean`. -/

/-! The three primary statements. The bit tested by each closed equality is a
truncated excess (zero precisely when the requested inequality holds). -/
namespace LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA
open LeanProofs.ConciseIPRA
open PacketLanguage

/-- Integer whose logarithm is the polynomial Chebyshev sum. -/
def primeProduct : PR 5 := program ["d","H","u","v","x"] <|
  prodTo "p" (v "x"+1) (iteE (call primeCode [v "p"])
    (prodTo "j" (call logCode [v "x"]) (iteE
      (leB (powE (v "p") (v "j"+1)) (v "x"))
      (powE (v "p") (call PacketPolynomial.rootDegree
        [v "d",v "H",v "u",v "v",v "p",v "j"+1])) 1)) 1)

def logProduct : PR 5 := program ["d","H","u","v","x"] <|
  call logCode [call primeProduct [v "d",v "H",v "u",v "v",v "x"]]

def dyadicGap : PR 5 := program ["d","H","u","v","n"] <|
  let a := call logProduct [v "d",v "H",v "u",v "v",2*v "n"]
  let b := 2*call logProduct [v "d",v "H",v "u",v "v",v "n"]
  (a-b)+(b-a)

def allowance : PR 3 := program ["d","H","n"] <|
  1000 * powE (v "d"+1) 4 * powE (v "H"+2) 2 *
    powE (1 + call logCode [2*v "n"]) 2

/-- Ordered external arguments d−1, H, u, v, n−100. Every variable ranges
over all naturals. The zero-test is the arithmetic matrix of all three sentences. -/
def excess : PR 5 := program ["degreeOffset","H","u","v","start"] <|
  let d := v "degreeOffset" + 1
  let n := v "start" + 100
  powE (call dyadicGap [d,v "H",v "u",v "v",n]) 2 -
    n * powE (call allowance [d,v "H",n]) 2
end LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA

/-! Imported from the packet `analytic-number-theory/riemann_hypotheses_ipra_2026-11-20`,
`ArithmeticReading.lean`: the namespace is placed under `LeanProofs.IPRA.AnalyticNumberTheory.Riemann`, the imports
are rewritten to the library, and axioms are audited in `Checks/Axioms.lean`. -/
namespace LeanProofs.IPRA.AnalyticNumberTheory.Riemann.PacketLanguage

variable {ctx : List String}
theorem ev_add (a b : E ctx) (e) :
    denote (a+b) e = denote a e + denote b e := by
  change value addR _ = _
  rw [value_addR]
  rfl
theorem ev_mul (a b : E ctx) (e) :
    denote (a*b) e = denote a e * denote b e := by
  change value mulR _ = _
  rw [value_mulR]
  rfl
theorem ev_sub (a b : E ctx) (e) :
    denote (a-b) e = denote a e - denote b e := by
  change value subR _ = _
  rw [value_subR]
  rfl
private theorem ev_le (a b : E ctx) (e) :
    denote (leB a b) e = (if denote a e ≤ denote b e then 1 else 0) := by
  change value isZeroR _ = _
  rw [value_isZeroR]
  change (if denote (a-b) e = 0 then 1 else 0) = _
  simp [ev_sub, Nat.sub_eq_zero_iff_le]
private theorem ev_clip (a : E ctx) (e) :
    denote (call clipR [a]) e = bit (denote a e) := by
  apply value_clipR
private theorem ev_zero (a : E ctx) (e) :
    denote (call isZeroR [a]) e = (if denote a e = 0 then 1 else 0) := by
  apply value_isZeroR
private theorem ev_ite (t a b : E ctx) (e) :
    denote (iteE t a b) e = (if denote t e = 0 then denote b e else denote a e) := by
  simp only [iteE, ev_add, ev_mul, ev_clip, ev_zero, bit]
  split <;> simp
private theorem ev_maxTo (name : String) (k : E ctx) (s : E (name::ctx)) (e) :
    denote (maxTo name k s) e =
      overRange 0 (fun i a => max a (denote s (Fin.cases i e))) (denote k e) := rfl

/-- Exclusive scan of the integers satisfying a monotone upper threshold. -/
private theorem maximum_prefix (h n : Nat) :
    overRange 0 (fun i a => max a (if i ≤ h then i else 0)) (n+1) = min n h := by
  induction n with
  | zero => simp [overRange]
  | succ n ih =>
    change max (overRange 0 (fun i a => max a (if i ≤ h then i else 0)) (n+1)) (if n+1 ≤ h then n+1 else 0) = _
    rw [ih]
    split <;> omega

private def quotScan (a b n : Nat) : Nat :=
  overRange 0 (fun i acc => max acc (if i*b ≤ a then i else 0)) n

private theorem quotScan_succ (a b n : Nat) (hb : 0 < b) :
    quotScan a b (n+1) = min n (a/b) := by
  simpa only [quotScan, ← Nat.le_div_iff_mul_le hb] using maximum_prefix (a / b) n


private theorem quotScan_eq (a b : Nat) (hb : 0 < b) : quotScan a b (a+1) = a/b := by
  rw [quotScan_succ a b a hb, Nat.min_eq_right (Nat.div_le_self a b)]

theorem value_quotientR (e : Fin 2 → Nat) : value quotientR e = e 0 / e 1 := by
  unfold quotientR
  rw [value_program]
  simp only [ev_ite, ev_maxTo, ev_add, ev_mul, ev_le]
  change (if e 1 = 0 then 0 else overRange 0 (fun i acc =>
    max acc (i * (if i*(e 1) ≤ e 0 then 1 else 0))) (e 0+1)) = _
  have hf : (fun i acc : Nat => max acc (i * (if i*(e 1) ≤ e 0 then 1 else 0))) =
      (fun i acc => max acc (if i*(e 1) ≤ e 0 then i else 0)) := by
    funext i acc; split <;> simp
  rw [hf]
  split
  · rename_i h; simp [h]
  · rename_i h; exact quotScan_eq _ _ (Nat.pos_of_ne_zero h)

theorem denote_divE (a b : E ctx) (e) :
    denote (divE a b) e = denote a e / denote b e := by
  change value quotientR _ = _
  rw [value_quotientR]
  rfl

theorem denote_modE (a b : E ctx) (e) :
    denote (modE a b) e = denote a e % denote b e := by
  simp only [modE, ev_sub, ev_mul, denote_divE]
  rw [Nat.mod_eq_sub_mul_div, Nat.mul_comm (denote b e)]


theorem ev_pow (a b : E ctx) (e) :
    denote (powE a b) e = denote a e ^ denote b e := by
  change value powR _ = _
  rw [value_powR]
  rfl

/-- The compiled binary-logarithm symbol computes Lean's floor logarithm. -/
theorem value_logCode (e : Fin 1 → Nat) : value logCode e = (e 0).log2 := by
  unfold logCode
  rw [value_program]
  simp only [ev_maxTo, ev_add, ev_mul, ev_le, ev_pow]
  change overRange 0 (fun i a => max a (i * if 2 ^ i ≤ e 0 then 1 else 0)) (e 0+1) = _
  by_cases h : e 0 = 0
  · rw [h]; rfl
  · have he : (fun i a : Nat => max a (i * if 2 ^ i ≤ e 0 then 1 else 0)) =
        (fun i a => max a (if i ≤ (e 0).log2 then i else 0)) := by
      funext i a
      simp only [← Nat.le_log2 h]
      split <;> simp
    rw [he, maximum_prefix, Nat.min_eq_right (Nat.log2_le_self _)]

end LeanProofs.IPRA.AnalyticNumberTheory.Riemann.PacketLanguage

/-! Standard-natural arithmetic at the end of the packet estimate.
This is a Lean theorem in Nat, separate from the scalar object derivations. -/

namespace DyadicEndpoint

/-- The natural absolute difference used in the dyadic-gap definition. -/
def gap (hi lo : Nat) : Nat := (hi - 2*lo) + (2*lo - hi)

theorem cancel (hi lo center e f : Nat)
    (hhu : hi ≤ 2*center + e) (hhl : 2*center ≤ hi + e)
    (hlu : lo ≤ center + f) (hll : center ≤ lo + f) :
    gap hi lo ≤ e + 2*f := by
  unfold gap
  omega

theorem square_budget (d h allowance n : Nat)
    (hd : d ≤ h*allowance) (hn : h*h ≤ n) :
    d^2 - n*allowance^2 = 0 := by
  apply Nat.sub_eq_zero_of_le
  calc
    d^2 = d*d := by simp [Nat.pow_succ]
    _ ≤ (h*allowance)*(h*allowance) := Nat.mul_le_mul hd hd
    _ = (h*h)*(allowance*allowance) := by ac_rfl
    _ ≤ n*(allowance*allowance) := Nat.mul_le_mul_right _ hn
    _ = n*allowance^2 := by simp [Nat.pow_succ]

theorem degree_budget (m : Nat) (hm : 1 ≤ m) :
    16*m ≤ (m+1)^4 := by
  cases m with
  | zero => omega
  | succ m =>
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
    grind

/-- Both log error enclosures use the same rounded center.  Numerals here
are large enough even for the 6500-per-character contour variant. -/
theorem packet_budget (m n L h hi lo center : Nat)
    (hm : 1 ≤ m) (hn : h*h ≤ n)
    (hhu : hi ≤ 2*center + 22500*(m*h*L^2))
    (hhl : 2*center ≤ hi + 22500*(m*h*L^2))
    (hlu : lo ≤ center + 15500*(m*h*L^2))
    (hll : center ≤ lo + 15500*(m*h*L^2)) :
    (gap hi lo)^2 - n*(4000*(m+1)^4*L^2)^2 = 0 := by
  apply square_budget _ h _ _ _ hn
  have hgap := cancel _ _ _ _ _ hhu hhl hlu hll
  have hc : 53500*m ≤ 4000*(m+1)^4 := by
    have := degree_budget m hm
    omega
  calc
    gap hi lo ≤ 22500*(m*h*L^2) + 2*(15500*(m*h*L^2)) := hgap
    _ = (53500*m)*(h*L^2) := by simp only [Nat.mul_assoc]; omega
    _ ≤ (4000*(m+1)^4)*(h*L^2) := Nat.mul_le_mul_right _ hc
    _ = h*(4000*(m+1)^4*L^2) := by ac_rfl

#print axioms packet_budget
end DyadicEndpoint
namespace PinnedPacket
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open PacketLanguage RiemannIPRA

def args5 (a b c d e : Nat) : Fin 5 → Nat :=
  Fin.cases a (Fin.cases b (Fin.cases c (Fin.cases d (fun _ => e))))
def args3 (a b c : Nat) : Fin 3 → Nat :=
  Fin.cases a (Fin.cases b (fun _ => c))

private theorem call5 {ctx} (f : PR 5) (a b c d z : E ctx) (ρ) :
    denote (call f [a,b,c,d,z]) ρ = value f
      (args5 (denote a ρ) (denote b ρ) (denote c ρ) (denote d ρ) (denote z ρ)) := by
  change value f _ = _
  congr 1
  funext i
  refine Fin.cases rfl (fun j => Fin.cases rfl (fun k => Fin.cases rfl
    (fun l => Fin.cases rfl (fun u => Fin.cases rfl (fun z => z.elim0) u) l) k) j) i

private theorem call3 {ctx} (f : PR 3) (a b c : E ctx) (ρ) :
    denote (call f [a,b,c]) ρ = value f (args3 (denote a ρ) (denote b ρ) (denote c ρ)) := by
  change value f _ = _
  congr 1
  funext i
  exact Fin.cases rfl (fun j => Fin.cases rfl (fun u => Fin.cases rfl (fun z => z.elim0) u) j) i

private theorem logCall {ctx} (x : E ctx) (ρ) :
    denote (call logCode [x]) ρ = (denote x ρ).log2 := by
  change value logCode _ = _
  rw [value_logCode]
  rfl

def bits (m x : Nat) : Nat := (value primeProduct (args5 m 0 0 1 x)).log2

private theorem bits_eq (m x : Nat) :
    value logProduct (args5 m 0 0 1 x) = bits m x := by
  unfold logProduct
  rw [value_program, logCall, call5]
  rfl

private theorem dyadic_eq (m n : Nat) :
    value dyadicGap (args5 m 0 0 1 n) = DyadicEndpoint.gap (bits m (2*n)) (bits m n) := by
  unfold dyadicGap
  rw [value_program]
  simp only [ev_add,ev_sub,ev_mul,call5]
  change (value logProduct (args5 m 0 0 1 (2*n)) - 2*value logProduct (args5 m 0 0 1 n)) +
    (2*value logProduct (args5 m 0 0 1 n) - value logProduct (args5 m 0 0 1 (2*n))) = _
  simp only [bits_eq,DyadicEndpoint.gap]

private theorem allowance_eq (m n : Nat) :
    value allowance (args3 m 0 n) = 4000*(m+1)^4*(1+(2*n).log2)^2 := by
  unfold allowance
  rw [value_program]
  simp only [ev_mul,ev_add,ev_pow,logCall]
  change 1000*(m+1)^4*(0+2)^2*(1+(2*n).log2)^2 = _
  have h (a : Nat) : 1000*a*4 = 4000*a := by omega
  rw [show (0+2:Nat)^2=4 from rfl, h]

theorem excess_eq (d t : Nat) :
    let m := d+1
    let n := t+100
    value excess (args5 d 0 0 1 t) = (DyadicEndpoint.gap (bits m (2*n)) (bits m n))^2 -
      n*(4000*(m+1)^4*(1+(2*n).log2)^2)^2 := by
  unfold excess
  rw [value_program]
  simp only [ev_sub,ev_mul,ev_pow,call5,call3,ev_add]
  change (value dyadicGap (args5 (d+1) 0 0 1 (t+100)))^2 -
    (t+100)*(value allowance (args3 (d+1) 0 (t+100)))^2 = _
  rw [dyadic_eq,allowance_eq]

theorem localized_excess_zero (d t h center : Nat) :
    let m := d+1
    let n := t+100
    let L := 1+(2*n).log2
    let hi := bits m (2*n)
    let lo := bits m n
    h*h ≤ n →
    hi ≤ 2*center + 22500*(m*h*L^2) → 2*center ≤ hi + 22500*(m*h*L^2) →
    lo ≤ center + 15500*(m*h*L^2) → center ≤ lo + 15500*(m*h*L^2) →
    value excess (args5 d 0 0 1 t) = 0 := by
  intro m n L hi lo hn hhu hhl hlu hll
  rw [excess_eq]
  exact DyadicEndpoint.packet_budget m n L h hi lo center (by dsimp [m]; omega) hn hhu hhl hlu hll

#print axioms localized_excess_zero
end PinnedPacket
