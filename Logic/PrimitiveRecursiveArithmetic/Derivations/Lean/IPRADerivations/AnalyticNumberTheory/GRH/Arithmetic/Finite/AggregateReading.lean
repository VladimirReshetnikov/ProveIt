import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Bounds.ExcessReading
import IPRADerivations.Core.Signum
import IPRADerivations.Core.Powers
import IPRADerivations.Core.BoundedSums
import IPRADerivations.Core.CommonLemmas

/-!
# GRH in iPRA, step 3: bounded aggregates and tests of the packet language, read in iPRA

`GRH/Primes/Bounds/ExcessReading` reads the arithmetic constructors of the packet compiler
(`PacketLanguage.program`) inside iPRA. This module reads the remaining ones, so that any
compiled packet expression can be turned into object equations about library terms:

* the bounded aggregates `sumTo`, `prodTo`, `maxTo`, `anyTo`, `allTo`. `readAgg` replaces the
  compiled aggregate by its running value `aggAt kind body B w` at the bound `B`. The running
  value satisfies `aggAt … 0 = 0` (or `1` for products and conjunctions, `agg_zero`), and one
  successor equation per kind: `agg_sum_succ`, `agg_prod_succ`, `agg_max_succ`, `agg_any_succ`, `agg_all_succ`.
  Here `bodyAt body j w` is the compiled body at the index `j`;
* the clipping and zero-test symbols `clipR`, `isZeroR` as the library's `sg x` and `1 ∸ x`
  (`clip_eq_sg`, `isZero_eq`), and with them `leB`, `eqB`, `iteE` (`readLeB`, `readEqB`,
  `readIte`);
* the packet power `powR` as the library's `pw` (`powR_eq`, `readPow`).

The running value is kept as a primitive recursive symbol applied to the bound and the
environment, which is the form that quantifier-free induction (`ipra_ind`) works with.
Nothing here depends on the GRH sentence itself: these are readings of the compiler.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open LeanProofs.ConciseIPRA
open LeanProofs.IPRA
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open PacketLanguage
open LeanProofs.IPRA.Signum (sg sg_zero sg_succ)
open scoped Fm
open LeanProofs.ConciseIPRA.PTm (app zero succ)
open LeanProofs.IPRA.PTm (monus num pred)
open LeanProofs.ConciseIPRA.Syn (var)

variable {k : Nat} {Γ : List (Fm PTm k)} {ctx : List String}

/-! ## Argument vectors -/

theorem vec1_cases (x : PTm k) : (![x] : Fin 1 → PTm k) = Fin.cases x Fin.elim0 := by
  funext i; fin_cases i; rfl

theorem pair_vec (a b : PTm k) : (pair a b : Fin 2 → PTm k) = ![a, b] := by
  funext i; rcases casesTwo i with h | h <;> subst i <;> rfl

theorem vec2_cases (a b : PTm k) : (![a, b] : Fin 2 → PTm k) = Fin.cases a ![b] := by
  funext i; rcases casesTwo i with h | h <;> subst i <;> rfl

private theorem readUnaryApp {m : Nat} (f : PR 1) (g : Fin 1 → PR m) (w : Fin m → PTm k)
    {x : PTm k} (h : Γ ⊢[PRAAx] app (g 0) w ≐ x) :
    Γ ⊢[PRAAx] app (.comp f g) w ≐ ap1 f x := by
  refine (PRA.comp f g w).eqTrans (congrApp (us := ![x]) f ?_)
  intro i; rcases casesOne i with e; subst i; exact h

private theorem readBinaryApp {m : Nat} (f : PR 2) (g : Fin 2 → PR m) (w : Fin m → PTm k)
    {x y : PTm k} (hx : Γ ⊢[PRAAx] app (g 0) w ≐ x) (hy : Γ ⊢[PRAAx] app (g 1) w ≐ y) :
    Γ ⊢[PRAAx] app (.comp f g) w ≐ app f (pair x y) := by
  refine (PRA.comp f g w).eqTrans (congrApp f ?_)
  intro i; rcases casesTwo i with e | e <;> subst i
  · exact hx
  · exact hy

/-- A compiled binary combination `binary f x y` is `f` applied to the two values. -/
theorem readBinary {m : Nat} (f : PR 2) (x y : PR m) (w : Fin m → PTm k) :
    Γ ⊢[PRAAx] app (binary f x y) w ≐ app f (pair (app x w) (app y w)) :=
  readBinaryApp f _ w (.eqRefl _) (.eqRefl _)

/-- A one-argument call. -/
theorem readCall1 (g : PR 1) {a : E ctx} {w} {x : PTm k} (ha : Reads (Γ := Γ) a w x) :
    Reads (Γ := Γ) (call g [a]) w (ap1 g x) :=
  readUnaryApp g _ w ha

/-- A two-argument call. -/
theorem readCall2 (g : PR 2) {a b : E ctx} {w} {x y : PTm k}
    (ha : Reads (Γ := Γ) a w x) (hb : Reads (Γ := Γ) b w y) :
    Reads (Γ := Γ) (call g [a, b]) w (ap2 g x y) := by
  show Γ ⊢[PRAAx] _ ≐ app g ![x, y]
  rw [← pair_vec]
  exact readBinaryApp g _ w ha hb

/-! ## Clipping and the zero test -/

theorem clip_zero : Γ ⊢[PRAAx] ap1 clipR (zero : PTm k) ≐ zero := by
  unfold ap1; rw [vec1_cases]
  exact PRA.precZero .zero (numeral 1) Fin.elim0

theorem clip_succ (y : PTm k) : Γ ⊢[PRAAx] ap1 clipR (succ y) ≐ succ zero := by
  unfold ap1; rw [vec1_cases]
  exact (PRA.precSucc .zero (numeral 1) y Fin.elim0).eqTrans (readNumeral 1 _)

/-- `clipR` is the signum `sg x = 1 ∸ (1 ∸ x)`. -/
theorem clip_eq_sg (x : PTm k) : Γ ⊢[PRAAx] ap1 clipR x ≐ sg x := by
  refine .orE (zero_or_succ x) ?_ ?_
  · have h : ((x ≐ zero) :: Γ) ⊢[PRAAx] x ≐ zero := Prf.hyp0
    exact (congrAp1 clipR h).eqTrans (clip_zero.eqTrans (sg_zero.eqSymm.eqTrans
      (congrMonus (.eqRefl _) (congrMonus (.eqRefl _) h)).eqSymm))
  · have h : ((x ≐ succ (pred x)) :: Γ) ⊢[PRAAx] x ≐ succ (pred x) := Prf.hyp0
    exact (congrAp1 clipR h).eqTrans ((clip_succ _).eqTrans ((sg_succ _).eqSymm.eqTrans
      (congrMonus (.eqRefl _) (congrMonus (.eqRefl _) h)).eqSymm))

theorem isZero_zero : Γ ⊢[PRAAx] ap1 isZeroR (zero : PTm k) ≐ succ zero := by
  unfold ap1; rw [vec1_cases]
  exact (PRA.precZero (numeral 1) zeroR Fin.elim0).eqTrans (readNumeral 1 _)

theorem isZero_succ (y : PTm k) : Γ ⊢[PRAAx] ap1 isZeroR (succ y) ≐ zero := by
  unfold ap1; rw [vec1_cases]
  exact (PRA.precSucc (numeral 1) zeroR y Fin.elim0).eqTrans (readNumeral 0 _)

/-- `isZeroR` is `1 ∸ x`. -/
theorem isZero_eq (x : PTm k) : Γ ⊢[PRAAx] ap1 isZeroR x ≐ monus (succ zero) x := by
  refine .orE (zero_or_succ x) ?_ ?_
  · have h : ((x ≐ zero) :: Γ) ⊢[PRAAx] x ≐ zero := Prf.hyp0
    exact (congrAp1 isZeroR h).eqTrans (isZero_zero.eqTrans
      ((monus_zero _).eqSymm.eqTrans (congrMonus (.eqRefl _) h).eqSymm))
  · have h : ((x ≐ succ (pred x)) :: Γ) ⊢[PRAAx] x ≐ succ (pred x) := Prf.hyp0
    refine (congrAp1 isZeroR h).eqTrans ((isZero_succ _).eqTrans ?_)
    exact ((succ_monus_succ _ _).eqTrans (zero_monus _)).eqSymm.eqTrans (congrMonus (.eqRefl _) h).eqSymm

/-- The comparison bit `[x ≤ y] = 1 ∸ (x ∸ y)`. -/
abbrev leBit (x y : PTm k) : PTm k := monus (succ zero) (monus x y)

theorem readLeB {a b : E ctx} {w} {x y : PTm k}
    (ha : Reads (Γ := Γ) a w x) (hb : Reads (Γ := Γ) b w y) :
    Reads (Γ := Γ) (leB a b) w (leBit x y) :=
  (readCall1 isZeroR (readSub ha hb)).eqTrans (isZero_eq _)

theorem readEqB {a b : E ctx} {w} {x y : PTm k}
    (ha : Reads (Γ := Γ) a w x) (hb : Reads (Γ := Γ) b w y) :
    Reads (Γ := Γ) (eqB a b) w (leBit x y * leBit y x) :=
  readMul (readLeB ha hb) (readLeB hb ha)

theorem readIte {t a b : E ctx} {w} {s x y : PTm k}
    (ht : Reads (Γ := Γ) t w s) (ha : Reads (Γ := Γ) a w x) (hb : Reads (Γ := Γ) b w y) :
    Reads (Γ := Γ) (iteE t a b) w (sg s * x + monus (succ zero) s * y) :=
  readAdd (readMul ((readCall1 clipR ht).eqTrans (clip_eq_sg _)) ha)
    (readMul ((readCall1 isZeroR ht).eqTrans (isZero_eq _)) hb)

/-- Weights `1, 0` select the first term. -/
theorem weighted_select_left {a b X Y : PTm k} (ha : Γ ⊢[PRAAx] a ≐ succ zero) (hb : Γ ⊢[PRAAx] b ≐ zero) :
    Γ ⊢[PRAAx] a * X + b * Y ≐ X :=
  (congrAdd (mul_eq_of_left_one ha) (mul_eq_zero_of_left hb)).eqTrans (add_zero _)

/-- Weights `0, 1` select the second term. -/
theorem weighted_select_right {a b X Y : PTm k} (ha : Γ ⊢[PRAAx] a ≐ zero) (hb : Γ ⊢[PRAAx] b ≐ succ zero) :
    Γ ⊢[PRAAx] a * X + b * Y ≐ Y :=
  (congrAdd (mul_eq_zero_of_left ha) (mul_eq_of_left_one hb)).eqTrans (zero_add _)

theorem leBit_of_le {x y : PTm k} (h : Γ ⊢[PRAAx] le x y) : Γ ⊢[PRAAx] leBit x y ≐ succ zero :=
  (congrMonus (.eqRefl _) h).eqTrans (monus_zero _)

theorem leBit_of_lt {x y : PTm k} (h : Γ ⊢[PRAAx] lt y x) : Γ ⊢[PRAAx] leBit x y ≐ zero :=
  Common.one_le_monus_of_lt y x h

/-- A positive comparison bit gives the comparison itself. -/
theorem le_of_leBit_pos {x y : PTm k} (h : Γ ⊢[PRAAx] le (succ zero) (leBit x y)) :
    Γ ⊢[PRAAx] le x y :=
  .orE (lt_or_le y x)
    (lt_irrefl zero _ (le_congr (.eqRefl _) (leBit_of_lt Prf.hyp0) h.wk))
    Prf.hyp0

/-! ## Powers -/

private abbrev powEqF : Fm PTm 2 := ap2 powAux (var 0) (var 1) ≐ ap2 powF (var 0) (var 1)

private theorem powAux_zero (x : PTm k) : Γ ⊢[PRAAx] ap2 powAux zero x ≐ succ zero := by
  have h := powerZero (Γ := Γ) x
  rw [pair_vec] at h
  exact h

private theorem powAux_succ (u x : PTm k) :
    Γ ⊢[PRAAx] ap2 powAux (succ u) x ≐ ap2 powAux u x * x := by
  have h := powerSucc (Γ := Γ) u x
  rw [pair_vec, pair_vec] at h
  exact h

private theorem pow_eq₀ : ([] : List (Fm PTm 2)) ⊢[PRAAx] powEqF := by
  ipra_ind [subst_ap2]
  · exact (powAux_zero _).eqTrans (pow_zero' _).eqSymm
  · exact (powAux_succ _ _).eqTrans ((congrMul Prf.hyp0 (.eqRefl _)).eqTrans (pow_succ' _ _).eqSymm)

/-- The packet's power symbol is the library's `pw`. -/
theorem powR_eq (x y : PTm k) : Γ ⊢[PRAAx] app powR (pair x y) ≐ pw x y := by
  refine (PRA.comp powAux _ _).eqTrans ?_
  refine (congrApp (us := ![y, x]) powAux ?_).eqTrans ?_
  · intro i; rcases casesTwo i with h | h <;> subst i <;> exact PRA.proj _ _
  · have h := inst (Γ := Γ) pow_eq₀ ![y, x]
    simp at h
    exact h

theorem readPow {a b : E ctx} {w} {x y : PTm k}
    (ha : Reads (Γ := Γ) a w x) (hb : Reads (Γ := Γ) b w y) :
    Reads (Γ := Γ) (powE a b) w (pw x y) :=
  (readBinaryApp powR _ w ha hb).eqTrans (powR_eq x y)

/-! ## Bounded aggregates -/

/-- The initial value of an aggregate. -/
def aggInitR (L : Nat) : Aggregate → R L
  | .total => zeroR
  | .product => numeral 1
  | .maximum => zeroR
  | .someBit => zeroR
  | .everyBit => numeral 1

/-- The body of an aggregate, called at the counter with the outer environment. -/
def atStepR {L : Nat} (b : R (L + 1)) : R (L + 2) :=
  .comp b (Fin.cases (.proj 0) (fun i => .proj i.succ.succ))

/-- The update of an aggregate: counter, accumulator, environment. -/
def aggStepR {L : Nat} (b : R (L + 1)) : Aggregate → R (L + 2)
  | .total => binary addR (.proj 1) (atStepR b)
  | .product => binary mulR (.proj 1) (atStepR b)
  | .maximum => binary maxR (.proj 1) (atStepR b)
  | .someBit => .comp clipR (fun _ => binary addR (.proj 1) (atStepR b))
  | .everyBit => binary mulR (.proj 1) (.comp clipR (fun _ => atStepR b))

/-- The compiled aggregate is the recursion `aggInitR`, `aggStepR` evaluated at the bound. -/
theorem program_agg (kind : Aggregate) (name : String) (bound : E ctx) (body : E (name :: ctx)) :
    program ctx (.agg kind name bound body) =
      .comp (.prec (aggInitR ctx.length kind) (aggStepR (program (name :: ctx) body) kind))
        (Fin.cases (program ctx bound) (fun i => .proj i)) := by
  cases kind <;> rfl

/-- Substitution acts pointwise on an argument list with a counter at its head. -/
theorem subst_counter_args {L m : Nat} (σ : Fin k → PTm m) (j : PTm k) (w : Fin L → PTm k) :
    (fun i : Fin (L + 1) => Syn.subst σ (Fin.cases (motive := fun _ => PTm k) j w i)) =
      Fin.cases (Syn.subst σ j) (fun i => Syn.subst σ (w i)) := by
  funext i
  exact Fin.cases rfl (fun _ => rfl) i

theorem subst_counter_app {L m : Nat} (σ : Fin k → PTm m) (P : PR (L + 1)) (j : PTm k)
    (w : Fin L → PTm k) :
    Syn.subst σ (app P (Fin.cases j w)) =
      app P (Fin.cases (Syn.subst σ j) (fun i => Syn.subst σ (w i))) := by
  rw [ConciseIPRA.PTm.subst_app, subst_counter_args]

/-- The running value of an aggregate after `j` steps. -/
abbrev aggAt (kind : Aggregate) {name : String} (body : E (name :: ctx)) (j : PTm k)
    (w : Fin ctx.length → PTm k) : PTm k :=
  app (.prec (aggInitR ctx.length kind) (aggStepR (program (name :: ctx) body) kind)) (Fin.cases j w)

/-- Congruence of a running aggregate in its bound. -/
theorem aggAt_bound_congr (kind : Aggregate) {name : String} (body : E (name :: ctx))
    (w : Fin ctx.length → PTm k) {J J' : PTm k} (h : Γ ⊢[PRAAx] J ≐ J') :
    Γ ⊢[PRAAx] aggAt kind body J w ≐ aggAt kind body J' w := by
  refine congrApp _ (fun i => ?_)
  refine Fin.cases ?_ (fun j => ?_) i
  · exact h
  · exact .eqRefl _

/-- The compiled body at the counter value `j`. -/
abbrev bodyAt {name : String} (body : E (name :: ctx)) (j : PTm k) (w : Fin ctx.length → PTm k) :
    PTm k :=
  app (program (name :: ctx) body) (Fin.cases j w)

/-- Substitute a running aggregate's counter and its environment. -/
theorem subst_aggAt {m : Nat} (σ : Fin k → PTm m) (kind : Aggregate) {name : String}
    (body : E (name :: ctx)) (j : PTm k) (w : Fin ctx.length → PTm k) :
    Syn.subst σ (aggAt kind body j w) =
      aggAt kind body (Syn.subst σ j) (fun i => Syn.subst σ (w i)) :=
  subst_counter_app σ _ j w

/-- Substitute a compiled body's counter and its environment. -/
theorem subst_bodyAt {m : Nat} (σ : Fin k → PTm m) {name : String}
    (body : E (name :: ctx)) (j : PTm k) (w : Fin ctx.length → PTm k) :
    Syn.subst σ (bodyAt body j w) =
      bodyAt body (Syn.subst σ j) (fun i => Syn.subst σ (w i)) :=
  subst_counter_app σ _ j w

theorem readAgg (kind : Aggregate) (name : String) {bound : E ctx} (body : E (name :: ctx))
    {w : Fin ctx.length → PTm k} {B : PTm k} (hB : Reads (Γ := Γ) bound w B) :
    Reads (Γ := Γ) (.agg kind name bound body) w (aggAt kind body B w) := by
  show Γ ⊢[PRAAx] app (program ctx (.agg kind name bound body)) w ≐ _
  rw [program_agg]
  refine (PRA.comp _ _ _).eqTrans (congrApp _ ?_)
  intro i
  refine Fin.cases ?_ (fun i => ?_) i
  · exact hB
  · exact PRA.proj i w

theorem agg_zero_total {name : String} (body : E (name :: ctx)) (w : Fin ctx.length → PTm k) :
    Γ ⊢[PRAAx] aggAt .total body zero w ≐ zero :=
  (PRA.precZero _ _ w).eqTrans (readNumeral 0 _)

theorem agg_zero_product {name : String} (body : E (name :: ctx)) (w : Fin ctx.length → PTm k) :
    Γ ⊢[PRAAx] aggAt .product body zero w ≐ succ zero :=
  (PRA.precZero _ _ w).eqTrans (readNumeral 1 _)

theorem agg_zero_maximum {name : String} (body : E (name :: ctx)) (w : Fin ctx.length → PTm k) :
    Γ ⊢[PRAAx] aggAt .maximum body zero w ≐ zero :=
  (PRA.precZero _ _ w).eqTrans (readNumeral 0 _)

theorem agg_zero_someBit {name : String} (body : E (name :: ctx)) (w : Fin ctx.length → PTm k) :
    Γ ⊢[PRAAx] aggAt .someBit body zero w ≐ zero :=
  (PRA.precZero _ _ w).eqTrans (readNumeral 0 _)

theorem agg_zero_everyBit {name : String} (body : E (name :: ctx)) (w : Fin ctx.length → PTm k) :
    Γ ⊢[PRAAx] aggAt .everyBit body zero w ≐ succ zero :=
  (PRA.precZero _ _ w).eqTrans (readNumeral 1 _)

/-- The body called inside the update reads the counter and the outer environment. -/
theorem readAtStep {L : Nat} (b : R (L + 1)) (j acc : PTm k) (w : Fin L → PTm k) :
    Γ ⊢[PRAAx] app (atStepR b) (Fin.cases j (Fin.cases acc w)) ≐ app b (Fin.cases j w) := by
  refine (PRA.comp _ _ _).eqTrans (congrApp b ?_)
  intro i
  refine Fin.cases ?_ (fun i => ?_) i
  · exact PRA.proj (0 : Fin (L + 2)) _
  · exact PRA.proj i.succ.succ _

/-- The accumulator slot of the update. -/
theorem readAcc {L : Nat} (j acc : PTm k) (w : Fin L → PTm k) :
    Γ ⊢[PRAAx] app (.proj (1 : Fin (L + 2))) (Fin.cases j (Fin.cases acc w)) ≐ acc :=
  PRA.proj _ _

private theorem readAggBinary {L : Nat} (f : PR 2) (b : R (L + 1)) (j acc : PTm k)
    (w : Fin L → PTm k) :
    Γ ⊢[PRAAx] app (binary f (.proj 1) (atStepR b)) (Fin.cases j (Fin.cases acc w)) ≐
      app f (pair acc (app b (Fin.cases j w))) :=
  readBinaryApp f _ _ (readAcc j acc w) (readAtStep b j acc w)

theorem maxCore (u : Fin 2 → PTm k) : Γ ⊢[PRAAx] app maxR u ≐ u 0 + monus (u 1) (u 0) := by
  refine (readBinary addR _ _ u).eqTrans ((addCore _).eqTrans (congrAdd (PRA.proj 0 u) ?_))
  exact (readBinary subR _ _ u).eqTrans ((subCore _).eqTrans (congrMonus (PRA.proj 1 u) (PRA.proj 0 u)))

theorem agg_sum_succ {name : String} (body : E (name :: ctx)) (j : PTm k) (w : Fin ctx.length → PTm k) :
    Γ ⊢[PRAAx] aggAt .total body (succ j) w ≐ aggAt .total body j w + bodyAt body j w := by
  refine (PRA.precSucc _ _ j w).eqTrans ((readAggBinary addR _ j _ w).eqTrans (addCore _))

theorem agg_prod_succ {name : String} (body : E (name :: ctx)) (j : PTm k) (w : Fin ctx.length → PTm k) :
    Γ ⊢[PRAAx] aggAt .product body (succ j) w ≐ aggAt .product body j w * bodyAt body j w := by
  refine (PRA.precSucc _ _ j w).eqTrans ((readAggBinary mulR _ j _ w).eqTrans (mulCore _))

theorem agg_max_succ {name : String} (body : E (name :: ctx)) (j : PTm k) (w : Fin ctx.length → PTm k) :
    Γ ⊢[PRAAx] aggAt .maximum body (succ j) w ≐
      aggAt .maximum body j w + monus (bodyAt body j w) (aggAt .maximum body j w) := by
  refine (PRA.precSucc _ _ j w).eqTrans ((readAggBinary maxR _ j _ w).eqTrans (maxCore _))

/-- A zero entry leaves the running maximum unchanged. -/
theorem agg_max_succ_of_zero {name : String} (body : E (name :: ctx)) (j : PTm k)
    (w : Fin ctx.length → PTm k) (h : Γ ⊢[PRAAx] bodyAt body j w ≐ zero) :
    Γ ⊢[PRAAx] aggAt .maximum body (succ j) w ≐ aggAt .maximum body j w :=
  (agg_max_succ body j w).eqTrans
    ((congrAdd (.eqRefl _) ((congrMonus h (.eqRefl _)).eqTrans (zero_monus _))).eqTrans (add_zero _))

/-- An entry at least as large as the running maximum becomes the next maximum. -/
theorem agg_max_succ_of_le {name : String} (body : E (name :: ctx)) (j : PTm k)
    (w : Fin ctx.length → PTm k) {v : PTm k} (hv : Γ ⊢[PRAAx] bodyAt body j w ≐ v)
    (h : Γ ⊢[PRAAx] le (aggAt .maximum body j w) v) :
    Γ ⊢[PRAAx] aggAt .maximum body (succ j) w ≐ v :=
  (agg_max_succ body j w).eqTrans
    ((congrAdd (.eqRefl _) (congrMonus hv (.eqRefl _))).eqTrans (eq_add_of_le h).eqSymm)

theorem agg_any_succ {name : String} (body : E (name :: ctx)) (j : PTm k) (w : Fin ctx.length → PTm k) :
    Γ ⊢[PRAAx] aggAt .someBit body (succ j) w ≐ sg (aggAt .someBit body j w + bodyAt body j w) := by
  refine (PRA.precSucc _ _ j w).eqTrans ((readUnaryApp clipR _ _ ?_).eqTrans (clip_eq_sg _))
  exact (readAggBinary addR _ j _ w).eqTrans (addCore _)

theorem agg_all_succ {name : String} (body : E (name :: ctx)) (j : PTm k) (w : Fin ctx.length → PTm k) :
    Γ ⊢[PRAAx] aggAt .everyBit body (succ j) w ≐ aggAt .everyBit body j w * sg (bodyAt body j w) := by
  refine (PRA.precSucc _ _ j w).eqTrans ((readBinaryApp mulR _ _ (readAcc j _ w) ?_).eqTrans (mulCore _))
  exact (readUnaryApp clipR _ _ (readAtStep _ j _ w)).eqTrans (clip_eq_sg _)

/-! ## The maximum of accepted indices -/

/-- At bound `J`, the maximum `M` is accepted and below `J`.
  Either `M + 1` reaches the bound or that next index fails the threshold. -/
abbrev maxThresholdSpec {m : Nat} (f : PR (m + 1)) (p : Fin m → PTm k) (x J M : PTm k) : Fm PTm k :=
  le (app f (Fin.cases M p)) x ⋏
    (lt M J ⋏ (le J (succ M) ⋎ lt x (app f (Fin.cases (succ M) p))))

private theorem threshold_congr {m : Nat} (f : PR (m + 1)) (p : Fin m → PTm k)
    {i i' : PTm k} (h : Γ ⊢[PRAAx] i ≐ i') : Γ ⊢[PRAAx] app f (Fin.cases i p) ≐ app f (Fin.cases i' p) :=
  congrApp f (Fin.cases h (fun _ => .eqRefl _))

/-- Scan the indices below `succ J` with body `i · [f(i, p) ≤ x]`, when zero is accepted. -/
theorem agg_max_threshold {m : Nat} {name : String} (b : E (name :: ctx)) (w : Fin ctx.length → PTm k)
    (f : PR (m + 1)) (p : Fin m → PTm k) (x J : PTm k)
    (h0 : Γ ⊢[PRAAx] le (app f (Fin.cases zero p)) x)
    (hb0 : Γ ⊢[PRAAx] bodyAt b zero w ≐ zero)
    (hb : Γ.map Fm.shift ⊢[PRAAx] bodyAt b (succ (var 0)) (fun i => Syn.shift (w i)) ≐
      succ (var 0) * leBit (app f (Fin.cases (succ (var 0)) (fun i => Syn.shift (p i)))) (Syn.shift x)) :
    Γ ⊢[PRAAx] maxThresholdSpec f p x (succ J) (aggAt .maximum b (succ J) w) := by
  let ws : Fin ctx.length → PTm (k + 1) := fun i => Syn.shift (w i)
  let ps : Fin m → PTm (k + 1) := fun i => Syn.shift (p i)
  let j : PTm (k + 1) := succ (var 0)
  let M := aggAt .maximum b j ws
  let P := maxThresholdSpec f ps (Syn.shift x) j M
  have atBound : Γ ⊢[PRAAx] P.subst (Syn.inst J) := by
    refine qfIndUpTo J (P := P) ⟨le_QF _ _, lt_QF _ _, le_QF _ _, lt_QF _ _⟩ ?_ ?_
    · simp only [P, M, j, ws, ps, maxThresholdSpec, Fm.subst_and, Fm.subst_or, subst_le, subst_lt,
        subst_counter_app, ConciseIPRA.PTm.subst_succ, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift]
      have hM := (agg_max_succ_of_zero b zero w hb0).eqTrans (agg_zero_maximum b w)
      exact .andI (le_congr (threshold_congr f p hM).eqSymm (.eqRefl _) h0)
        (.andI (lt_congr hM.eqSymm (.eqRefl _) (le_refl _))
          (.orI₁ (le_congr (.eqRefl _) (congrSucc hM).eqSymm (le_refl _))))
    · simp only [P, M, j, ws, ps, maxThresholdSpec, Fm.subst_and, Fm.subst_or, subst_le, subst_lt,
        subst_counter_app, ConciseIPRA.PTm.subst_succ, Syn.subst_var, Syn.repl_zero, subst_repl_shift]
      refine .impI ?_
      let Δ := lt (var 0) (Syn.shift J) :: P :: Γ.map Fm.shift
      let T := fun i : PTm (k + 1) => app f (Fin.cases i ps)
      let y := Syn.shift x
      have ih : Δ ⊢[PRAAx] P := Prf.hyp1
      have hlt : Δ ⊢[PRAAx] lt M j := ih.andE₂.andE₁
      have entry : Δ ⊢[PRAAx] bodyAt b j ws ≐ j * leBit (T j) y := hb.wk.wk
      refine .orE (lt_or_le y (T j)) ?_ ?_
      · have hx : (lt y (T j) :: Δ) ⊢[PRAAx] lt y (T j) := Prf.hyp0
        have hz := entry.wk.eqTrans ((congrMul (.eqRefl j) (leBit_of_lt hx)).eqTrans (mul_zero _))
        have he := agg_max_succ_of_zero b j ws hz
        refine .andI (le_congr (threshold_congr f ps he).eqSymm (.eqRefl _) ih.andE₁.wk)
          (.andI (lt_congr he.eqSymm (.eqRefl _) (le_trans hlt.wk (le_succ_self _))) (.orI₂ ?_))
        refine .orE ih.andE₂.andE₂.wk ?_ ?_
        · have hj : (le j (succ M) :: lt y (T j) :: Δ) ⊢[PRAAx] succ M ≐ j :=
            le_antisymm hlt.wk.wk Prf.hyp0
          exact lt_congr (.eqRefl _) (threshold_congr f ps ((congrSucc he.wk).eqTrans hj)).eqSymm hx.wk
        · exact lt_congr (.eqRefl _) (threshold_congr f ps (congrSucc he.wk)).eqSymm Prf.hyp0
      · have hx : (le (T j) y :: Δ) ⊢[PRAAx] le (T j) y := Prf.hyp0
        have hj := entry.wk.eqTrans ((congrMul (.eqRefl j) (leBit_of_le hx)).eqTrans (Common.mul_one_right _))
        have he := agg_max_succ_of_le b j ws hj (le_of_lt hlt.wk)
        exact .andI (le_congr (threshold_congr f ps he).eqSymm (.eqRefl _) hx)
          (.andI (lt_congr he.eqSymm (.eqRefl _) (le_refl _))
            (.orI₁ (le_congr (.eqRefl _) (congrSucc he).eqSymm (le_refl _))))
  simpa only [P, M, j, ws, ps, maxThresholdSpec, Fm.subst_and, Fm.subst_or, subst_le, subst_lt,
    subst_counter_app, ConciseIPRA.PTm.subst_succ, Syn.subst_var, Syn.inst_zero,
    Syn.subst_inst_shift] using atBound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
