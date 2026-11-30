import IPRADerivations.Core.Order
import IPRADerivations.AnalyticNumberTheory.Riemann.Hypotheses

/-!
# GRH in iPRA, step 1: the compiled excess read inside the object theory

Start of the Lean formalization of the iPRA proof of Dirichlet GRH planned in
`Analysis/GeneralizedRiemannHypothesis/docs/ipra_translation` (obligations F0 and E1 of
its ledger, `provenance/obligations.tsv`). The target is the closed judgment

  `Prf PRAAx [] RiemannIPRA.GRH`

for the literal sentence of `AnalyticNumberTheory/Riemann/Hypotheses`: for all `d₀, t`,
`excess (d₀, 0, 0, 1, t) = 0`, where `excess` is a primitive recursive symbol compiled from
the packet language. With `m = d₀ + 1` and `n = t + 100`, its standard value is
`D² ∸ n A²`, where `D = |b(A_m(2n)) − 2 b(A_m(n))|` is the dyadic gap of the binary logarithms
of the compiled prime products and `A` is the allowance `1000 (m+1)⁴ 2² (1 + b(2n))²`.

This module proves that reading *inside* iPRA, for arbitrary terms `d, t` under arbitrary
hypotheses (`readExcess`): the compiled symbol equals `D·D ∸ n·(A·A)` as an object equation,
with the calls to `logProduct` and `allowance` kept as atoms (`hiTm`, `loTm`, `budgetTm`).
It is the Lake-library form of `GRHPort.Compiler.readExcess` in
`docs/ipra_translation/formal/lean/PacketEndpoint.lean`, which was checked there against a
standalone reconstruction of the library; here it is checked against the library itself.

The reading lemmas (`Reads`, `readAdd`, `readMul`, `readSub`, `readSquare`, `readCall3`,
`readCall5`) follow the packet compiler `PacketLanguage.program` one constructor at a time:
the packet's `addR`, `mulR`, `subR`, `powR` are identified with the library's `+`, `*`, `∸`
and squaring by their defining equations.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open LeanProofs.ConciseIPRA
open LeanProofs.IPRA
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open PacketLanguage RiemannIPRA
open scoped Fm
open LeanProofs.ConciseIPRA.PTm (app zero succ)
open LeanProofs.IPRA.PTm (monus num)

variable {k : Nat} {Γ : List (Fm PTm k)} {ctx : List String}

/-- Argument vectors written as the packet compiler writes them. -/
abbrev pair {α : Type} (a b : α) : Fin 2 → α := Fin.cases a (fun _ => b)
abbrev three {α : Type} (a b c : α) : Fin 3 → α := Fin.cases a (Fin.cases b (fun _ => c))
abbrev five {α : Type} (a b c d t : α) : Fin 5 → α :=
  Fin.cases a (Fin.cases b (Fin.cases c (Fin.cases d (fun _ => t))))

private theorem casesOne (i : Fin 1) : i = 0 := by omega
private theorem casesTwo (i : Fin 2) : i = 0 ∨ i = 1 := by omega
private theorem casesThree (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by omega
private theorem casesFive (i : Fin 5) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega

/-! ## The packet's arithmetic symbols are the library's -/

private theorem addCore (w : Fin 2 → PTm k) : Γ ⊢[PRAAx] app addR w ≐ w 0 + w 1 := by
  have e : app addR w = w 0 + w 1 := by
    change app Sym.add w = app Sym.add _
    congr 1
    funext i
    rcases casesTwo i with h | h <;> subst i <;> rfl
  rw [e]; exact .eqRefl _

private theorem mulSym : mulR = Sym.mul := by
  unfold mulR Sym.mul binary
  congr 2
  funext i; rcases casesTwo i with h | h <;> subst i <;> rfl

private theorem mulCore (w : Fin 2 → PTm k) : Γ ⊢[PRAAx] app mulR w ≐ w 0 * w 1 := by
  have e : app mulR w = w 0 * w 1 := by
    rw [mulSym]
    change app Sym.mul w = app Sym.mul _
    congr 1
    funext i; rcases casesTwo i with h | h <;> subst i <;> rfl
  rw [e]; exact .eqRefl _

private theorem subSym : reversedSub = Sym.rsub := by
  unfold reversedSub Sym.rsub
  congr 2
  funext i
  rcases casesOne i with h; subst i; rfl

private theorem subCore (w : Fin 2 → PTm k) : Γ ⊢[PRAAx] app subR w ≐ monus (w 0) (w 1) := by
  refine (PRA.comp reversedSub _ w).eqTrans ?_
  rw [subSym]
  apply congrApp
  intro i
  rcases casesTwo i with h | h <;> subst i <;> exact PRA.proj _ _

/-! ## Reading compiled expressions -/

/-- The compiled expression `e`, applied to the argument terms `w`, equals the term `x`. -/
abbrev Reads (e : E ctx) (w : Fin ctx.length → PTm k) (x : PTm k) :=
  Γ ⊢[PRAAx] app (program ctx e) w ≐ x

theorem readVar (i : Fin ctx.length) (w : Fin ctx.length → PTm k) :
    Reads (Γ := Γ) (.var i) w (w i) := PRA.proj _ _

theorem readNumeral {j : Nat} (z : Nat) (w : Fin j → PTm k) :
    Γ ⊢[PRAAx] app (numeral z) w ≐ num z := by
  induction z with
  | zero => exact zeroK_eq _
  | succ a ih => exact (PRA.comp .succ _ _).eqTrans (congrSucc ih)

theorem readNum (z : Nat) (w : Fin ctx.length → PTm k) :
    Reads (Γ := Γ) (.num z) w (num z) := readNumeral _ _

theorem readAdd {a b : E ctx} {w} {x y : PTm k}
    (ha : Reads (Γ := Γ) a w x) (hb : Reads (Γ := Γ) b w y) :
    Reads (Γ := Γ) (a + b) w (x + y) :=
  (PRA.comp addR _ _).eqTrans ((addCore _).eqTrans (congrAdd ha hb))

theorem readMul {a b : E ctx} {w} {x y : PTm k}
    (ha : Reads (Γ := Γ) a w x) (hb : Reads (Γ := Γ) b w y) :
    Reads (Γ := Γ) (a * b) w (x * y) :=
  (PRA.comp mulR _ _).eqTrans ((mulCore _).eqTrans (congrMul ha hb))

theorem readSub {a b : E ctx} {w} {x y : PTm k}
    (ha : Reads (Γ := Γ) a w x) (hb : Reads (Γ := Γ) b w y) :
    Reads (Γ := Γ) (a - b) w (monus x y) :=
  (PRA.comp subR _ _).eqTrans ((subCore _).eqTrans (congrMonus ha hb))

private abbrev powStep : PR 3 := binary mulR (.proj 1) (.proj 2)
private abbrev powAux : PR 2 := .prec (numeral 1) powStep

private theorem powerZero (x : PTm k) :
    Γ ⊢[PRAAx] app powAux (pair zero x) ≐ succ zero :=
  (PRA.precZero (numeral 1) powStep (fun _ => x)).eqTrans (readNumeral 1 _)

private theorem powerSucc (u x : PTm k) :
    Γ ⊢[PRAAx] app powAux (pair (succ u) x) ≐ app powAux (pair u x) * x := by
  refine (PRA.precSucc (numeral 1) powStep u (fun _ => x)).eqTrans ?_
  refine (PRA.comp mulR _ _).eqTrans ((mulCore _).eqTrans ?_)
  exact congrMul (PRA.proj _ _) (PRA.proj _ _)

private theorem squareCore (x : PTm k) :
    Γ ⊢[PRAAx] app powR (pair x (num 2)) ≐ x * x := by
  refine (PRA.comp powAux _ _).eqTrans ?_
  refine (congrApp (ts := _) (us := pair (num 2) x) powAux ?_).eqTrans ?_
  · intro i; rcases casesTwo i with h | h <;> subst i <;> exact PRA.proj _ _
  · refine (powerSucc _ _).eqTrans (congrMul ?_ (.eqRefl _))
    exact (powerSucc _ _).eqTrans ((congrMul (powerZero _) (.eqRefl _)).eqTrans (one_mul _))

theorem readSquare {a : E ctx} {w} {x : PTm k} (h : Reads (Γ := Γ) a w x) :
    Reads (Γ := Γ) (powE a 2) w (x * x) := by
  refine (PRA.comp powR _ _).eqTrans ?_
  refine (congrApp (us := pair x (num 2)) powR ?_).eqTrans (squareCore _)
  intro i; rcases casesTwo i with e | e <;> subst i
  · exact h
  · exact readNum 2 _

theorem readCall3 (g : PR 3) {a b c : E ctx} {w} {x y z : PTm k}
    (ha : Reads (Γ := Γ) a w x) (hb : Reads (Γ := Γ) b w y) (hc : Reads (Γ := Γ) c w z) :
    Reads (Γ := Γ) (call g [a, b, c]) w (app g (three x y z)) := by
  refine (PRA.comp g _ _).eqTrans (congrApp g ?_)
  intro i; rcases casesThree i with e | e | e <;> subst i <;> first | exact ha | exact hb | exact hc

theorem readCall5 (g : PR 5) {a b c d t : E ctx} {w} {x y z u r : PTm k}
    (ha : Reads (Γ := Γ) a w x) (hb : Reads (Γ := Γ) b w y) (hc : Reads (Γ := Γ) c w z)
    (hd : Reads (Γ := Γ) d w u) (ht : Reads (Γ := Γ) t w r) :
    Reads (Γ := Γ) (call g [a, b, c, d, t]) w (app g (five x y z u r)) := by
  refine (PRA.comp g _ _).eqTrans (congrApp g ?_)
  intro i; rcases casesFive i with e | e | e | e | e <;> subst i <;>
    first | exact ha | exact hb | exact hc | exact hd | exact ht

theorem readTwoMul {a : E ctx} {w} {x : PTm k} (h : Reads (Γ := Γ) a w x) :
    Reads (Γ := Γ) (2 * a) w (x + x) :=
  (readMul (readNum 2 _) h).eqTrans ((succ_mul _ _).eqTrans (congrAdd (one_mul _) (.eqRefl _)))

/-! ## The terms of the endpoint -/

/-- `b(A_m(x))`: the compiled binary logarithm of the prime product at cutoff `x`, for the
cyclotomic parameters `(m, H, u, v) = (m, 0, 0, 1)` of the sentence. -/
abbrev bitsTm (m x : PTm k) := app logProduct (five m zero zero (succ zero) x)
/-- The compiled allowance `1000 (m+1)⁴ (H+2)² (1 + b(2n))²` at `H = 0`. -/
abbrev allowTm (m n : PTm k) := app allowance (three m zero n)
/-- `|a − 2b|`, written with truncated subtraction. -/
abbrev gapTm (a b : PTm k) := monus a (b + b) + monus (b + b) a

/-- `m = d₀ + 1`. -/
abbrev degreeTm (d : PTm k) := d + num 1
/-- `n = t + 100`. -/
abbrev cutoffTm (t : PTm k) := t + num 100
/-- `b(A_m(2n))`. -/
abbrev hiTm (d t : PTm k) := bitsTm (degreeTm d) (num 2 * cutoffTm t)
/-- `b(A_m(n))`. -/
abbrev loTm (d t : PTm k) := bitsTm (degreeTm d) (cutoffTm t)
/-- The allowance `A` at `(m, n)`. -/
abbrev budgetTm (d t : PTm k) := allowTm (degreeTm d) (cutoffTm t)

theorem readGap (m n : PTm k) :
    Γ ⊢[PRAAx] app dyadicGap (five m zero zero (succ zero) n) ≐
      gapTm (bitsTm m (num 2 * n)) (bitsTm m n) := by
  unfold dyadicGap
  let v0 : Fin 5 → PTm k := five m zero zero (succ zero) n
  let vs := ["d", "H", "u", "v", "n"]
  let high : E vs := call logProduct [v "d", v "H", v "u", v "v", 2 * v "n"]
  let low : E vs := call logProduct [v "d", v "H", v "u", v "v", v "n"]
  have hi : Reads (Γ := Γ) high v0 (bitsTm m (num 2 * n)) :=
    readCall5 _ (readVar _ _) (readVar _ _) (readVar _ _) (readVar _ _)
      (readMul (readNum _ _) (readVar _ _))
  have lo : Reads (Γ := Γ) low v0 (bitsTm m n) :=
    readCall5 _ (readVar _ _) (readVar _ _) (readVar _ _) (readVar _ _) (readVar _ _)
  exact readAdd (readSub hi (readTwoMul lo)) (readSub (readTwoMul lo) hi)

/-- The compiled excess as an object equation, for arbitrary terms `d, t` under arbitrary
hypotheses: `excess(d, 0, 0, 1, t) = D·D ∸ n·(A·A)` with `n = t + 100`,
`D = |b(A_m(2n)) − 2 b(A_m(n))|` and `A` the allowance. -/
theorem readExcess (d t : PTm k) :
    let n := cutoffTm t
    let D := gapTm (hiTm d t) (loTm d t)
    let A := budgetTm d t
    Γ ⊢[PRAAx] app excess (five d zero zero (succ zero) t) ≐ monus (D * D) (n * (A * A)) := by
  unfold excess
  let env : Fin 5 → PTm k := five d zero zero (succ zero) t
  let vs := ["degreeOffset", "H", "u", "v", "start"]
  let degree : E vs := v "degreeOffset" + 1
  let cut : E vs := v "start" + 100
  let delta : E vs := call dyadicGap [degree, v "H", v "u", v "v", cut]
  let budget : E vs := call allowance [degree, v "H", cut]
  have hd : Reads (Γ := Γ) degree env (degreeTm d) := readAdd (readVar _ _) (readNum _ _)
  have hn : Reads (Γ := Γ) cut env (cutoffTm t) := readAdd (readVar _ _) (readNum _ _)
  have hab : Reads (Γ := Γ) delta env (gapTm (hiTm d t) (loTm d t)) :=
    (readCall5 _ hd (readVar _ _) (readVar _ _) (readVar _ _) hn).eqTrans (readGap _ _)
  have hA : Reads (Γ := Γ) budget env (budgetTm d t) := readCall3 _ hd (readVar _ _) hn
  exact readSub (readSquare hab) (readMul hn (readSquare hA))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
