import ClosedAdapter
@[simp] private theorem recZeroCompat {f : Nat → Sort u} (z : f 0)
    (s : (n : Nat) → f n → f (n+1)) : Nat.rec z s 0 = z := rfl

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

def pickR := program ["c","yes","no"] <| iteE (v "c") (v "yes") (v "no")
def leR := program ["a","b"] <| leB (v "a") (v "b")
def eqR := program ["a","b"] <| eqB (v "a") (v "b")
def ltR := program ["a","b"] <| leB (v "a"+1) (v "b")
def remR := program ["a","b"] <| modE (v "a") (v "b")
def bitlenR := program ["a"] <| iteE (v "a") (call logCode [v "a"]+1) 0
def sqrtR := program ["a"] <| maxTo "j" (v "a"+1) ((v "j")*leB (v "j"*v "j") (v "a"))
def gcdR := program ["a","b"] <| maxTo "j" (call maxR [v "a",v "b"]+1)
    ((v "j") * eqB (modE (v "a") (v "j")) 0 * eqB (modE (v "b") (v "j")) 0)

theorem pick_ok (e) : value pickR e = if e 0 = 0 then e 2 else e 1 := by
  rw [pickR,value_program,ev_ite]; rfl
theorem le_ok (e) : value leR e = if e 0 ≤ e 1 then 1 else 0 := by
  rw [leR,value_program,ev_le]; rfl
private theorem eq_ok' (x y : E ctx) (e) :
    denote (eqB x y) e = if denote x e = denote y e then 1 else 0 := by
  simp only [eqB,ev_mul,ev_le]; split <;> split <;> split <;> omega
theorem eq_ok (e) : value eqR e = if e 0 = e 1 then 1 else 0 := by
  rw [eqR,value_program,eq_ok']; rfl
theorem lt_ok (e) : value ltR e = if e 0 < e 1 then 1 else 0 := by
  rw [ltR,value_program,ev_le,ev_add]; rfl
theorem rem_ok (e) : value remR e = e 0 % e 1 := by
  rw [remR,value_program,denote_modE]; rfl
theorem bits_ok (e) : value bitlenR e = if e 0 = 0 then 0 else (e 0).log2 + 1 := by
  rw [bitlenR,value_program,ev_ite,ev_add]
  change (if e 0 = 0 then 0 else value logCode _ + 1) = _
  rw [value_logCode]; rfl

private theorem scan_upper (f : Nat → Nat) (bound h : Nat) (hf : ∀ i < bound, f i ≤ h) :
    overRange 0 (fun i a => max a (f i)) bound ≤ h := by
  induction bound with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    change max _ _ ≤ _
    exact Nat.max_le.mpr ⟨ih (fun i hi => hf i (by omega)),hf k (by omega)⟩
private theorem scan_row (f : Nat → Nat) (bound j : Nat) (hj : j < bound) :
    f j ≤ overRange 0 (fun i a => max a (f i)) bound := by
  induction bound with
  | zero => omega
  | succ k ih =>
    change _ ≤ max _ _
    by_cases he : j=k
    · subst j; exact Nat.le_max_right _ _
    · exact Nat.le_trans (ih (by omega)) (Nat.le_max_left _ _)

theorem sqrt_ok (e) : value sqrtR e = (e 0).sqrt := by
  rw [sqrtR,value_program,ev_maxTo,ev_add]
  simp only [ev_mul,ev_le]
  let x := e 0
  let f := fun j : Nat => j * (if j*j ≤ x then 1 else 0)
  change overRange 0 (fun j a => max a (f j)) (x+1) = x.sqrt
  apply Nat.le_antisymm
  · apply scan_upper; intro i hi; dsimp [f]; split
    · rename_i h; simp only [Nat.mul_one]
      apply Nat.le_of_not_gt; intro hg
      exact (Nat.not_le_of_gt (Nat.lt_succ_sqrt x)) (Nat.le_trans (Nat.mul_le_mul hg hg) h)
    · simp
  · have h := Nat.le_trans (Nat.le_mul_self x.sqrt) (Nat.sqrt_le x)
    have hr := scan_row f (x+1) x.sqrt (by omega)
    simpa [f,Nat.sqrt_le] using hr

theorem gcd_ok (e) : value gcdR e = (e 0).gcd (e 1) := by
  rw [gcdR,value_program,ev_maxTo,ev_add]
  simp only [ev_mul,eq_ok',denote_modE]
  let x := e 0
  let y := e 1
  let f := fun j : Nat => j * (if x%j=0 then 1 else 0) * (if y%j=0 then 1 else 0)
  have hmax : denote (call maxR [v "a",v "b"] : E ["a","b"]) e = max x y := value_maxR _
  rw [hmax]
  change overRange 0 (fun j a => max a (f j)) (max x y+1) = x.gcd y
  by_cases hz : x=0 ∧ y=0
  · obtain ⟨hx,hy⟩ := hz; simp [f,hx,hy,overRange]
  have hp : 0 < x.gcd y := by
    by_cases h : x=0
    · exact Nat.gcd_pos_of_pos_right _ (by omega)
    · exact Nat.gcd_pos_of_pos_left _ (by omega)
  apply Nat.le_antisymm
  · apply scan_upper; intro i hi; dsimp [f]
    split <;> split <;> simp_all only [Nat.mul_zero,Nat.mul_one,Nat.zero_le]
    apply Nat.le_of_dvd hp
    apply Nat.dvd_gcd <;> apply Nat.dvd_of_mod_eq_zero <;> assumption
  · have h : x.gcd y ≤ max x y := by
      by_cases h : x=0
      · rw [h]; simp
      · exact Nat.le_trans (Nat.gcd_le_left _ (by omega)) (Nat.le_max_left _ _)
    have hr := scan_row f (max x y+1) (x.gcd y) (by omega)
    simpa [f,Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_left x y),
      Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right x y)] using hr

end LeanProofs.IPRA.AnalyticNumberTheory.Riemann.PacketLanguage
