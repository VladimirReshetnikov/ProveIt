import PacketEndpoint
namespace LeanProofs.IPRA

open LeanProofs.ConciseIPRA
open Syn
open scoped Fm
open ConciseIPRA.PTm (app zero succ)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Explicit definitions -/

/-- The symbol computing an open term. -/
def PTm.toPR {k : ℕ} : PTm k → PR k
  | .var i => .proj i
  | .app f ts => .comp f fun j => PTm.toPR (ts j)

theorem toPR_eq {k : ℕ} (e : PTm k) (ts : Fin k → PTm n) :
    Γ ⊢[PRAAx] app (PTm.toPR e) ts ≐ Syn.subst ts e := by
  induction e with
  | var i => simpa [PTm.toPR] using PRA.proj (Γ := Γ) i ts
  | app f es ih => exact (PRA.comp f _ ts).eqTrans (congrApp f ih)

/-! ## Definitions by primitive recursion -/

/-- `h(0, x⃗) = base(x⃗)`, `h(y + 1, x⃗) = step(y, h(y, x⃗), x⃗)`. -/
def recDef {k : ℕ} (base : PTm k) (step : PTm (k + 2)) : PR (k + 1) :=
  .prec (PTm.toPR base) (PTm.toPR step)

theorem rec_zero {k : ℕ} (base : PTm k) (step : PTm (k + 2)) (xs : Fin k → PTm n) :
    Γ ⊢[PRAAx] app (recDef base step) (Fin.cases zero xs) ≐ Syn.subst xs base :=
  (PRA.precZero _ _ xs).eqTrans (toPR_eq base xs)

theorem rec_succ {k : ℕ} (base : PTm k) (step : PTm (k + 2)) (y : PTm n) (xs : Fin k → PTm n) :
    Γ ⊢[PRAAx] app (recDef base step) (Fin.cases (succ y) xs)
      ≐ Syn.subst (Fin.cases y (Fin.cases (app (recDef base step) (Fin.cases y xs)) xs)) step :=
  (PRA.precSucc _ _ y xs).eqTrans (toPR_eq step _)
/-- `f(a)`. -/
def ap1 (f : PR 1) (a : PTm n) : PTm n := app f (vecEntry a Fin.elim0)
/-- A unary recursion `h(0) = c`, `h(y + 1) = step(y, h(y))`. -/
def rec1 (c : PTm 0) (step : PTm 2) : PR 1 := recDef c step

theorem rec1_zero (c : PTm 0) (step : PTm 2) :
    Γ ⊢[PRAAx] ap1 (rec1 c step) zero ≐ Syn.subst Fin.elim0 c :=
  rec_zero c step Fin.elim0

theorem rec1_succ (c : PTm 0) (step : PTm 2) (y : PTm n) :
    Γ ⊢[PRAAx] ap1 (rec1 c step) (succ y) ≐ Syn.subst (vecEntry y (vecEntry (ap1 (rec1 c step) y) Fin.elim0)) step :=
  rec_succ c step y Fin.elim0

@[simp] theorem subst_ap1 {l : Nat} (σ : Fin n → PTm l) (f : PR 1) (a : PTm n) :
    Syn.subst σ (ap1 f a) = ap1 f (Syn.subst σ a) := by
  change app f _ = app f _
  congr 1; funext i
  have e : i = 0 := (by omega)
  subst i; rfl
open PTm (pred monus)
/-- `a < b`. -/
def lt (a b : PTm n) : Fm PTm n := le (succ a) b
theorem le_antisymm {a b : PTm n} (h₁ : Γ ⊢[PRAAx] le a b) (h₂ : Γ ⊢[PRAAx] le b a) :
    Γ ⊢[PRAAx] a ≐ b := by
  have m := monus_max (Γ := Γ) a b
  refine (zero_add a).eqSymm.eqTrans ?_
  refine (congrAdd h₂ (.eqRefl a)).eqSymm.eqTrans ?_
  exact m.eqSymm.eqTrans ((congrAdd h₁ (.eqRefl b)).eqTrans (zero_add b))
theorem lt_congr {a a' b b' : PTm n} (h₁ : Γ ⊢[PRAAx] a ≐ a') (h₂ : Γ ⊢[PRAAx] b ≐ b')
    (h : Γ ⊢[PRAAx] lt a b) : Γ ⊢[PRAAx] lt a' b' :=
  le_congr (congrSucc h₁) h₂ h

theorem lt_or_eq_of_le {a b : PTm n} (h : Γ ⊢[PRAAx] le a b) : Γ ⊢[PRAAx] lt a b ⋎ (a ≐ b) := by
  have e := eq_add_of_le h
  refine .orE (zero_or_succ (monus b a)) ?_ ?_
  · exact .orI₂ ((add_zero a).eqSymm.eqTrans ((congrAdd (.eqRefl a) Prf.hyp0).eqSymm.eqTrans e.wk.eqSymm))
  · refine .orI₁ (le_of_eq_add (d := pred (monus b a)) ?_)
    refine e.wk.eqTrans ?_
    exact (congrAdd (.eqRefl a) Prf.hyp0).eqTrans ((add_succ _ _).eqTrans (succ_add _ _).eqSymm)

@[simp] theorem rootSubstLe {l : Nat} (σ : Fin n → PTm l) (a b : PTm n) :
   (le a b).subst σ = le (Syn.subst σ a) (Syn.subst σ b) := by simp [le]
@[simp] theorem rootSubstLt {l : Nat} (σ : Fin n → PTm l) (a b : PTm n) :
   (lt a b).subst σ = lt (Syn.subst σ a) (Syn.subst σ b) := by simp [lt]

/-- The numeral `1`. -/
abbrev one : PTm n := succ zero

/-! ## The equality test -/

/-- `eqb a b = 1` if `a = b` and `0` otherwise. -/
def eqb (a b : PTm n) : PTm n := monus one (monus a b + monus b a)


theorem eqb_of_eq {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) : Γ ⊢[PRAAx] eqb a b ≐ one := by
  unfold eqb
  refine (congrMonus (.eqRefl _) ?_).eqTrans (monus_zero _)
  refine (congrAdd (congrMonus h (.eqRefl b)) (congrMonus h.eqSymm (.eqRefl a))).eqTrans ?_
  exact (congrAdd (monus_self b) (monus_self a)).eqTrans (add_zero _)

theorem add_eq_zero_left {x y : PTm n} (h : Γ ⊢[PRAAx] x + y ≐ zero) : Γ ⊢[PRAAx] x ≐ zero := by
  refine .orE (zero_or_succ x) Prf.hyp0 ?_
  exact succ_ne_zero' _ ((succ_add _ _).eqSymm.eqTrans
    ((congrAdd Prf.hyp0 (.eqRefl y)).eqSymm.eqTrans h.wk))

theorem eqb_of_ne {a b : PTm n} (h : Γ ⊢[PRAAx] neg (a ≐ b)) : Γ ⊢[PRAAx] eqb a b ≐ zero := by
  unfold eqb
  refine .orE (zero_or_succ (monus a b + monus b a)) ?_ ?_
  · refine .botE _ (.impE h.wk (le_antisymm ?_ ?_))
    · exact add_eq_zero_left Prf.hyp0
    · exact add_eq_zero_left ((add_comm _ _).eqTrans Prf.hyp0)
  · exact (congrMonus (.eqRefl _) Prf.hyp0).eqTrans
      ((succ_monus_succ _ _).eqTrans (zero_monus _))

/-! ## The integer square root -/

/-- The step term of `isqrt`: variables `0 = z`, `1 = isqrt z`. -/
abbrev isqrtStep : PTm 2 := var 1 + eqb ((var 1 + one) * (var 1 + one)) (succ (var 0))

/-- `isqrt`. -/
abbrev isqrtF : PR 1 := rec1 zero isqrtStep

/-- `isqrt z`. -/
abbrev isqrt (z : PTm n) : PTm n := ap1 isqrtF z

theorem isqrt_zero : Γ ⊢[PRAAx] isqrt (zero : PTm n) ≐ zero := by
  simpa using rec1_zero (Γ := Γ) zero isqrtStep

theorem isqrt_succ (z : PTm n) :
    Γ ⊢[PRAAx] isqrt (succ z) ≐ isqrt z + eqb ((isqrt z + one) * (isqrt z + one)) (succ z) := by
  have h := rec1_succ (Γ := Γ) zero isqrtStep z
  simpa [isqrt, isqrtF, isqrtStep, eqb, one] using h

/-- The invariant `(isqrt z)² ≤ z < (isqrt z + 1)²`. -/
abbrev isqrtInv : Fm PTm 1 :=
  le (isqrt (var 0) * isqrt (var 0)) (var 0) ⋏
    lt (var 0) ((isqrt (var 0) + one) * (isqrt (var 0) + one))

private theorem nextSq (w : PTm n) : Prf PRAAx Γ (lt (w*w) ((w+one)*(w+one))) := by
  have e : Prf PRAAx Γ (((w+one)*(w+one)) ≐ succ (w*w)+(w+w)) := by
    refine (congrMul (succ_eq_add_one _).eqSymm (succ_eq_add_one _).eqSymm).eqTrans ?_
    refine (succ_mul w (succ w)).eqTrans ?_
    refine (congrAdd (mul_succ w w) (.eqRefl _)).eqTrans ?_
    exact (add_succ (w*w+w) w).eqTrans ((congrSucc (add_assoc _ _ _)).eqTrans (succ_add _ _).eqSymm)
  exact le_congr (.eqRefl _) e.eqSymm (le_add_right _ _)

private theorem rootSpec : ([] : List (Fm PTm 1)) ⊢[PRAAx] isqrtInv := by
  refine ind isqrtInv ⟨trivial,trivial⟩ ?_ ?_
  · simp only [isqrtInv, Fm.subst_and, rootSubstLe, rootSubstLt, subst_ap1,
      PTm.subst_add, PTm.subst_mul, Syn.subst_var, Syn.inst_zero, ConciseIPRA.PTm.subst_succ,
      ConciseIPRA.PTm.subst_zero]
    have e := isqrt_zero (Γ := ([] : List (Fm PTm 0)))
    refine .andI ?_ ?_
    · exact le_congr (((congrMul e e).eqTrans (mul_zero _)).eqSymm) (.eqRefl _) (le_refl _)
    · have ez := (congrAdd e (.eqRefl one)).eqTrans (zero_add _)
      exact le_congr (.eqRefl _) ((congrMul ez ez).eqTrans (one_mul _)).eqSymm (le_refl one)
  · simp only [isqrtInv, Fm.subst_and, rootSubstLe, rootSubstLt, subst_ap1,
      PTm.subst_add, PTm.subst_mul, Syn.subst_var, Syn.repl_zero, ConciseIPRA.PTm.subst_succ,
      ConciseIPRA.PTm.subst_zero]
    have hI₁ : [isqrtInv] ⊢[PRAAx] le (isqrt (var 0) * isqrt (var 0)) (var 0) := .andE₁ Prf.hyp0
    have hI₂ : [isqrtInv] ⊢[PRAAx] lt (var 0) ((isqrt (var 0) + one) * (isqrt (var 0) + one)) :=
      .andE₂ Prf.hyp0
    have hs := isqrt_succ (Γ := [isqrtInv]) (var 0)
    refine .orE (eq_or_ne ((isqrt (var 0) + one) * (isqrt (var 0) + one)) (succ (var 0))) ?_ ?_
    · -- (r + 1)² = S v, so r' = r + 1.
      have hE : ((_ : Fm PTm 1) :: [isqrtInv]) ⊢[PRAAx] (isqrt (var 0) + one) * (isqrt (var 0) + one) ≐ succ (var 0) := Prf.hyp0
      have hr : ((_ : Fm PTm 1) :: [isqrtInv]) ⊢[PRAAx] isqrt (succ (var 0)) ≐ isqrt (var 0) + one :=
        hs.wk.eqTrans (congrAdd (.eqRefl _) (eqb_of_eq hE))
      refine .andI ?_ ?_
      · exact le_congr ((congrMul hr hr).eqTrans hE).eqSymm (.eqRefl _) (le_refl _)

      · have eu := congrAdd hr.eqSymm (.eqRefl one)
        exact lt_congr hE (congrMul eu eu) (nextSq _)
    · -- (r + 1)² ≠ S v, so r' = r.
      have hN : ((_ : Fm PTm 1) :: [isqrtInv]) ⊢[PRAAx] neg ((isqrt (var 0) + one) * (isqrt (var 0) + one) ≐ succ (var 0)) :=
        Prf.hyp0
      have hr : ((_ : Fm PTm 1) :: [isqrtInv]) ⊢[PRAAx] isqrt (succ (var 0)) ≐ isqrt (var 0) :=
        hs.wk.eqTrans ((congrAdd (.eqRefl _) (eqb_of_ne hN)).eqTrans (add_zero _))
      refine .andI ?_ ?_
      · exact le_congr (congrMul hr hr).eqSymm (.eqRefl _) (le_trans hI₁.wk (le_succ_self _))
      · refine .orE (lt_or_eq_of_le hI₂.wk) ?_ ?_
        · exact lt_congr (.eqRefl _)
            (congrMul (congrAdd hr.wk.eqSymm (.eqRefl _)) (congrAdd hr.wk.eqSymm (.eqRefl _))) Prf.hyp0
        · exact .botE _ (.impE hN.wk Prf.hyp0.eqSymm)

theorem isqrt_le (z : PTm n) : Γ ⊢[PRAAx] le (isqrt z * isqrt z) z := by
  have h := inst (Γ := Γ) rootSpec (vecEntry z Fin.elim0)
  simp [isqrtInv] at h
  exact .andE₁ h

theorem lt_isqrt_succ_sq (z : PTm n) : Γ ⊢[PRAAx] lt z ((isqrt z + one) * (isqrt z + one)) := by
  have h := inst (Γ := Γ) rootSpec (vecEntry z Fin.elim0)
  simp [isqrtInv] at h
  exact .andE₂ h

end LeanProofs.IPRA

namespace GRHPort.Compiler
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open scoped Fm
open LeanProofs.ConciseIPRA.PTm (zero)

abbrev lowAt := loTm (Syn.var 1 : PTm 2) (Syn.var 0)
abbrev highAt := hiTm (Syn.var 1 : PTm 2) (Syn.var 0)
abbrev rootAt := isqrt (cutoffTm (Syn.var 0 : PTm 2))
abbrev priceAt := rootAt * budgetTm (Syn.var 1 : PTm 2) (Syn.var 0)

/-- The two remaining object statements are a signed pair of dyadic
inequalities about the literal prime products at n and 2n. The fixed root
has been proved to be the floor square root internally. -/
theorem packet_from_signed_bounds
    (forward : Prf PRAAx [] (le highAt ((lowAt+lowAt)+priceAt)))
    (backward : Prf PRAAx [] (le (lowAt+lowAt) (highAt+priceAt))) :
    Prf PRAAx [] RiemannIPRA.GRH := by
  apply packet_from_enclosures lowAt priceAt zero rootAt forward backward
  · exact le_congr (.eqRefl _) (add_zero _).eqSymm (le_refl lowAt)
  · exact le_congr (.eqRefl _) (add_zero _).eqSymm (le_refl lowAt)
  · have e : Prf PRAAx [] ((zero+zero)+priceAt ≐ priceAt) :=
      (congrAdd (zero_add zero) (.eqRefl _)).eqTrans (zero_add _)
    exact le_congr e.eqSymm (.eqRefl _) (le_refl priceAt)
  · exact isqrt_le _

#print axioms LeanProofs.IPRA.isqrt_le
#print axioms LeanProofs.IPRA.lt_isqrt_succ_sq
#print axioms packet_from_signed_bounds
end GRHPort.Compiler
