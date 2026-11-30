import ObjectEndpoint

namespace GRHPort.Compiler
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open PacketLanguage RiemannIPRA
open scoped Fm
open LeanProofs.ConciseIPRA.PTm (app zero succ)
open LeanProofs.IPRA.PTm (monus num)

variable {k : Nat} {Γ : List (Fm PTm k)} {ctx : List String}
private abbrev pair {α : Type} (a b : α) : Fin 2 → α := Fin.cases a (fun _ => b)
private abbrev five {α : Type} (a b c d t : α) : Fin 5 → α :=
  Fin.cases a (Fin.cases b (Fin.cases c (Fin.cases d (fun _ => t))))
private abbrev three {α : Type} (a b c : α) : Fin 3 → α := Fin.cases a (Fin.cases b (fun _ => c))

private theorem casesTwo (i : Fin 2) : i=0 ∨ i=1 := by omega
private theorem casesOne (i : Fin 1) : i=0 := by omega
private theorem casesThree (i : Fin 3) : i=0 ∨ i=1 ∨ i=2 := by omega
private theorem casesFive (i : Fin 5) : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega

private theorem addCore (v : Fin 2 → PTm k) :
    Prf PRAAx Γ (app addR v ≐ v 0 + v 1) := by
  have e : app addR v = v 0 + v 1 := by
    change app Sym.add v = app Sym.add _
    congr 1
    funext i
    rcases casesTwo i with h | h <;> subst i <;> rfl
  rw [e]; exact .eqRefl _

private theorem mulSym : mulR = Sym.mul := by
  unfold mulR Sym.mul binary
  congr 2
  funext i; rcases casesTwo i with h|h <;> subst i <;> rfl

private theorem mulCore (v : Fin 2 → PTm k) :
    Prf PRAAx Γ (app mulR v ≐ v 0 * v 1) := by
  have e : app mulR v = v 0 * v 1 := by
    rw [mulSym]
    change app Sym.mul v = app Sym.mul _
    congr 1
    funext i; rcases casesTwo i with h|h <;> subst i <;> rfl
  rw [e]; exact .eqRefl _

private theorem subSym : reversedSub = Sym.rsub := by
  unfold reversedSub Sym.rsub
  congr 2
  funext i
  rcases casesOne i with h; subst i; rfl

private theorem subCore (v : Fin 2 → PTm k) :
    Prf PRAAx Γ (app subR v ≐ monus (v 0) (v 1)) := by
  refine (PRA.comp reversedSub _ v).eqTrans ?_
  rw [subSym]
  apply congrApp
  intro i
  rcases casesTwo i with h|h <;> subst i <;> exact PRA.proj _ _

private abbrev Reads (e : E ctx) (v : Fin ctx.length → PTm k) (x : PTm k) :=
  Prf PRAAx Γ (app (program ctx e) v ≐ x)

private theorem readVar (i : Fin ctx.length) (v : Fin ctx.length → PTm k) :
    Reads (Γ := Γ) (.var i) v (v i) := PRA.proj _ _

private theorem readNumPR {j : Nat} (z : Nat) (v : Fin j → PTm k) :
    Prf PRAAx Γ (app (numeral z) v ≐ num z) := by
  induction z with
  | zero => exact zeroK_eq _
  | succ a ih => exact (PRA.comp .succ _ _).eqTrans (congrSucc ih)

private theorem readNum (z : Nat) (v : Fin ctx.length → PTm k) :
    Reads (Γ := Γ) (.num z) v (num z) := readNumPR _ _

private theorem readAdd {a b : E ctx} {v} {x y : PTm k}
    (ha : Reads (Γ := Γ) a v x) (hb : Reads (Γ := Γ) b v y) :
    Reads (Γ := Γ) (a+b) v (x+y) :=
  (PRA.comp addR _ _).eqTrans ((addCore _).eqTrans (congrAdd ha hb))

private theorem readMul {a b : E ctx} {v} {x y : PTm k}
    (ha : Reads (Γ := Γ) a v x) (hb : Reads (Γ := Γ) b v y) :
    Reads (Γ := Γ) (a*b) v (x*y) :=
  (PRA.comp mulR _ _).eqTrans ((mulCore _).eqTrans (congrMul ha hb))

private theorem readSub {a b : E ctx} {v} {x y : PTm k}
    (ha : Reads (Γ := Γ) a v x) (hb : Reads (Γ := Γ) b v y) :
    Reads (Γ := Γ) (a-b) v (monus x y) :=
  (PRA.comp subR _ _).eqTrans ((subCore _).eqTrans (congrMonus ha hb))

private abbrev powStep : PR 3 := binary mulR (.proj 1) (.proj 2)
private abbrev powAux : PR 2 := .prec (numeral 1) powStep

private theorem powerZero (x : PTm k) : Prf PRAAx Γ (app powAux (pair zero x) ≐ succ zero) :=
  (PRA.precZero (numeral 1) powStep (fun _ => x)).eqTrans (readNumPR 1 _)

private theorem powerSucc (u x : PTm k) :
    Prf PRAAx Γ (app powAux (pair (succ u) x) ≐ app powAux (pair u x) * x) := by
  refine (PRA.precSucc (numeral 1) powStep u (fun _ => x)).eqTrans ?_
  refine (PRA.comp mulR _ _).eqTrans ((mulCore _).eqTrans ?_)
  exact congrMul (PRA.proj _ _) (PRA.proj _ _)

private theorem squareCore (x : PTm k) :
    Prf PRAAx Γ (app powR (pair x (num 2)) ≐ x*x) := by
  refine (PRA.comp powAux _ _).eqTrans ?_
  refine (congrApp (ts := _) (us := pair (num 2) x) powAux ?_).eqTrans ?_
  · intro i; rcases casesTwo i with h|h <;> subst i <;> exact PRA.proj _ _
  · refine (powerSucc _ _).eqTrans (congrMul ?_ (.eqRefl _))
    exact (powerSucc _ _).eqTrans ((congrMul (powerZero _) (.eqRefl _)).eqTrans (one_mul _))

private theorem readSquare {a : E ctx} {v} {x : PTm k} (h : Reads (Γ := Γ) a v x) :
    Reads (Γ := Γ) (powE a 2) v (x*x) := by
  refine (PRA.comp powR _ _).eqTrans ?_
  refine (congrApp (us := pair x (num 2)) powR ?_).eqTrans (squareCore _)
  intro i; rcases casesTwo i with e|e <;> subst i
  · exact h
  · exact readNum 2 _

private theorem readCall3 (g : PR 3) {a b c : E ctx} {v} {x y z : PTm k}
    (ha : Reads (Γ := Γ) a v x) (hb : Reads (Γ := Γ) b v y) (hc : Reads (Γ := Γ) c v z) :
    Reads (Γ := Γ) (call g [a,b,c]) v (app g (three x y z)) := by
  refine (PRA.comp g _ _).eqTrans (congrApp g ?_)
  intro i; rcases casesThree i with e|e|e <;> subst i <;> first | exact ha | exact hb | exact hc

private theorem readCall5 (g : PR 5) {a b c d t : E ctx} {v} {x y z u w : PTm k}
    (ha : Reads (Γ := Γ) a v x) (hb : Reads (Γ := Γ) b v y) (hc : Reads (Γ := Γ) c v z)
    (hd : Reads (Γ := Γ) d v u) (ht : Reads (Γ := Γ) t v w) :
    Reads (Γ := Γ) (call g [a,b,c,d,t]) v (app g (five x y z u w)) := by
  refine (PRA.comp g _ _).eqTrans (congrApp g ?_)
  intro i; rcases casesFive i with e|e|e|e|e <;> subst i <;>
    first | exact ha | exact hb | exact hc | exact hd | exact ht

private theorem readTwoMul {a : E ctx} {v} {x : PTm k} (h : Reads (Γ := Γ) a v x) :
    Reads (Γ := Γ) (2*a) v (x+x) :=
  (readMul (readNum 2 _) h).eqTrans ((succ_mul _ _).eqTrans (congrAdd (one_mul _) (.eqRefl _)))

abbrev bitsTm (m x : PTm k) := app logProduct (five m zero zero (succ zero) x)
abbrev allowTm (m n : PTm k) := app allowance (three m zero n)
abbrev gapTm (a b : PTm k) := monus a (b+b) + monus (b+b) a

private theorem readGap (m n : PTm k) :
    Prf PRAAx Γ (app dyadicGap (five m zero zero (succ zero) n) ≐
      gapTm (bitsTm m (num 2*n)) (bitsTm m n)) := by
  unfold dyadicGap
  let v0 : Fin 5 → PTm k := five m zero zero (succ zero) n
  let vs := ["d","H","u","v","n"]
  let high : E vs := call logProduct [v "d",v "H",v "u",v "v",2*v "n"]
  let low : E vs := call logProduct [v "d",v "H",v "u",v "v",v "n"]
  have hi : Reads (Γ := Γ) high v0 (bitsTm m (num 2*n)) :=
    readCall5 _ (readVar _ _) (readVar _ _) (readVar _ _) (readVar _ _) (readMul (readNum _ _) (readVar _ _))
  have lo : Reads (Γ := Γ) low v0 (bitsTm m n) :=
    readCall5 _ (readVar _ _) (readVar _ _) (readVar _ _) (readVar _ _) (readVar _ _)
  exact readAdd (readSub hi (readTwoMul lo)) (readSub (readTwoMul lo) hi)

abbrev degreeTm (d : PTm k) := d + num 1
abbrev cutoffTm (t : PTm k) := t + num 100
abbrev hiTm (d t : PTm k) := bitsTm (degreeTm d) (num 2 * cutoffTm t)
abbrev loTm (d t : PTm k) := bitsTm (degreeTm d) (cutoffTm t)
abbrev budgetTm (d t : PTm k) := allowTm (degreeTm d) (cutoffTm t)

/-- The compiled excess in the actual object equality, with the packet log and
allowance calls left as source symbols. All comparisons are internal. -/
theorem readExcess (d t : PTm k) :
    let n := cutoffTm t
    let D := gapTm (hiTm d t) (loTm d t)
    let A := budgetTm d t
    Prf PRAAx Γ (app excess (five d zero zero (succ zero) t) ≐ monus (D*D) (n*(A*A))) := by
  unfold excess
  let env : Fin 5 → PTm k := five d zero zero (succ zero) t
  let vs := ["degreeOffset","H","u","v","start"]
  let degree : E vs := v "degreeOffset" + 1
  let cut : E vs := v "start" + 100
  let delta : E vs := call dyadicGap [degree,v "H",v "u",v "v",cut]
  let budget : E vs := call allowance [degree,v "H",cut]
  have hd : Reads (Γ := Γ) degree env (degreeTm d) := readAdd (readVar _ _) (readNum _ _)
  have hn : Reads (Γ := Γ) cut env (cutoffTm t) := readAdd (readVar _ _) (readNum _ _)
  have hab : Reads (Γ := Γ) delta env (gapTm (hiTm d t) (loTm d t)) :=
    (readCall5 _ hd (readVar _ _) (readVar _ _) (readVar _ _) hn).eqTrans (readGap _ _)
  have hA : Reads (Γ := Γ) budget env (budgetTm d t) := readCall3 _ hd (readVar _ _) hn
  exact readSub (readSquare hab) (readMul hn (readSquare hA))

/-- Assemble the universal packet directly under its two original binders.
Witnesses are four terms with exactly those two free numerical variables.
The inputs are proof objects for the six open inequalities, with empty
hypothesis context. -/
theorem packet_from_enclosures (M e f h : PTm 2)
    (hhu : Prf PRAAx [] (le (hiTm (Syn.var 1) (Syn.var 0)) ((M+M)+e)))
    (hhl : Prf PRAAx [] (le (M+M) (hiTm (Syn.var 1) (Syn.var 0)+e)))
    (hlu : Prf PRAAx [] (le (loTm (Syn.var 1) (Syn.var 0)) (M+f)))
    (hll : Prf PRAAx [] (le M (loTm (Syn.var 1) (Syn.var 0)+f)))
    (hR : Prf PRAAx [] (le ((f+f)+e) (h*budgetTm (Syn.var 1) (Syn.var 0))))
    (hh : Prf PRAAx [] (le (h*h) (cutoffTm (Syn.var 0)))) :
    Prf PRAAx [] RiemannIPRA.GRH := by
  refine .allI (.allI ?_)
  exact (readExcess (Syn.var 1) (Syn.var 0)).eqTrans
    (GRHPort.object_endpoint _ _ M e f h _ _ hhu hhl hlu hll hR hh)

#print axioms readExcess
#print axioms packet_from_enclosures
end GRHPort.Compiler
