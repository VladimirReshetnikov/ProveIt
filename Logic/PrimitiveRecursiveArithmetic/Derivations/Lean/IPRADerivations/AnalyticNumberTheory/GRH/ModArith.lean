import IPRADerivations.AnalyticNumberTheory.GRH.Convolution

/-!
# GRH in iPRA, step 21: arithmetic modulo a positive divisor

Coefficients of polynomials modulo `p` are compared after reduction, so the convolution algebra
needs remainders to respect sums, products and finite sums. For a divisor `M = c + 1`:

* `rem_add_rems`: `(x + y) rem M = ((x rem M) + (y rem M)) rem M`;
* `rem_mul_rems`: `(x · y) rem M = ((x rem M) · (y rem M)) rem M`;
* `rem_add_congr`, `rem_mul_congr`: equal remainders of the summands (factors) give equal
  remainders of the sum (product);
* `rem_sum_congr`: library sums `Σ_{i<N} f(i, x)` and `Σ_{i<N} g(i, y)` have equal remainders when
  their terms do, below `N`.

All of them come from the library's division with remainder (`div_mod_at`, `div_mod_add_mul`).
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open LeanProofs.ConciseIPRA
open LeanProofs.IPRA
open scoped Fm
open scoped LeanProofs.IPRA.Atoms
open LeanProofs.ConciseIPRA.PTm (app zero succ)
open LeanProofs.IPRA.PTm (monus num pred)
open LeanProofs.ConciseIPRA.Syn (var)

variable {k : Nat} {Γ : List (Fm PTm k)}

/-- Adding a multiple of the divisor does not change the remainder. -/
theorem rem_add_mul' {x M c q : PTm k} (hM : Γ ⊢[PRAAx] M ≐ succ c) :
    Γ ⊢[PRAAx] rem (x + M * q) M ≐ rem x M :=
  Prf.andE₂ (Division.div_mod_add_mul hM)

theorem rem_add_rems (x y : PTm k) {M c : PTm k} (hM : Γ ⊢[PRAAx] M ≐ succ c) :
    Γ ⊢[PRAAx] rem (x + y) M ≐ rem (rem x M + rem y M) M := by
  have dx := Prf.andE₁ (div_mod_at (x := x) hM)
  have dy := Prf.andE₁ (div_mod_at (x := y) hM)
  have e : Γ ⊢[PRAAx] x + y ≐ (rem x M + rem y M) + M * (quo x M + quo y M) := by
    ipra_lc natEq dx + natEq dy
  exact (congrAp2 remF e (.eqRefl _)).eqTrans (rem_add_mul' hM)

theorem rem_mul_rems (x y : PTm k) {M c : PTm k} (hM : Γ ⊢[PRAAx] M ≐ succ c) :
    Γ ⊢[PRAAx] rem (x * y) M ≐ rem (rem x M * rem y M) M := by
  have dx := Prf.andE₁ (div_mod_at (x := x) hM)
  have dy := Prf.andE₁ (div_mod_at (x := y) hM)
  have e : Γ ⊢[PRAAx] x * y ≐ rem x M * rem y M +
      M * (quo x M * y + rem x M * quo y M) := by
    ipra_lc 𝔞 y * natEq dx + 𝔞 (rem x M) * natEq dy
  exact (congrAp2 remF e (.eqRefl _)).eqTrans (rem_add_mul' hM)

theorem rem_add_congr {x x' y y' M c : PTm k} (hM : Γ ⊢[PRAAx] M ≐ succ c)
    (hx : Γ ⊢[PRAAx] rem x M ≐ rem x' M) (hy : Γ ⊢[PRAAx] rem y M ≐ rem y' M) :
    Γ ⊢[PRAAx] rem (x + y) M ≐ rem (x' + y') M :=
  (rem_add_rems x y hM).eqTrans ((congrAp2 remF (congrAdd hx hy) (.eqRefl _)).eqTrans
    (rem_add_rems x' y' hM).eqSymm)

theorem rem_mul_congr {x x' y y' M c : PTm k} (hM : Γ ⊢[PRAAx] M ≐ succ c)
    (hx : Γ ⊢[PRAAx] rem x M ≐ rem x' M) (hy : Γ ⊢[PRAAx] rem y M ≐ rem y' M) :
    Γ ⊢[PRAAx] rem (x * y) M ≐ rem (x' * y') M :=
  (rem_mul_rems x y hM).eqTrans ((congrAp2 remF (congrMul hx hy) (.eqRefl _)).eqTrans
    (rem_mul_rems x' y' hM).eqSymm)

/-- A remainder of a remainder. -/
theorem rem_rem' (x : PTm k) {M c : PTm k} (hM : Γ ⊢[PRAAx] M ≐ succ c) :
    Γ ⊢[PRAAx] rem (rem x M) M ≐ rem x M :=
  Division.rem_idempotent hM

/-- Library sums with termwise equal remainders have equal remainders. -/
theorem rem_sum_congr (f g : PTm 2) (x y N : PTm k) {M c : PTm k} (hM : Γ ⊢[PRAAx] M ≐ succ c)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      (rem (inst2 f (var 0) (Syn.shift x)) (Syn.shift M) ≐ rem (inst2 g (var 0) (Syn.shift y)) (Syn.shift M)))) :
    Γ ⊢[PRAAx] rem (ap2 (sumF f) N x) M ≐ rem (ap2 (sumF g) N y) M := by
  let P : Fm PTm (k + 1) :=
    rem (ap2 (sumF f) (var 0) (Syn.shift x)) (Syn.shift M) ≐ rem (ap2 (sumF g) (var 0) (Syn.shift y)) (Syn.shift M)
  have hMs : Γ.map Fm.shift ⊢[PRAAx] Syn.shift M ≐ succ (Syn.shift c) := by
    simpa only [Syn.shift, ConciseIPRA.PTm.subst_succ] using Order.shift_eq hM
  have atBound : Γ ⊢[PRAAx] P.subst (Syn.inst N) := by
    refine qfIndUpTo N trivial ?_ ?_
    · simp only [P, rem, Fm.subst_eq, subst_ap2, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift]
      exact congrAp2 remF ((sum_zero f x).eqTrans (sum_zero g y).eqSymm) (.eqRefl _)
    · simp only [P, rem, Fm.subst_eq, subst_ap2, Syn.subst_var, Syn.repl_zero, subst_repl_shift]
      refine .impI ?_
      let Δ : List (Fm PTm (k + 1)) := lt (var 0) (Syn.shift N) :: P :: Γ.map Fm.shift
      have ih : Δ ⊢[PRAAx] rem (ap2 (sumF f) (var 0) (Syn.shift x)) (Syn.shift M) ≐
          rem (ap2 (sumF g) (var 0) (Syn.shift y)) (Syn.shift M) := Prf.hyp1
      have ht : Δ ⊢[PRAAx] rem (inst2 f (var 0) (Syn.shift x)) (Syn.shift M) ≐
          rem (inst2 g (var 0) (Syn.shift y)) (Syn.shift M) := .impE h.allOpen.wk.wk Prf.hyp0
      have hMΔ : Δ ⊢[PRAAx] Syn.shift M ≐ succ (Syn.shift c) := hMs.wk.wk
      exact (congrAp2 remF (sum_succ' f (var 0) _) (.eqRefl _)).eqTrans
        ((rem_add_congr hMΔ ih ht).eqTrans (congrAp2 remF (sum_succ' g (var 0) _) (.eqRefl _)).eqSymm)
  simpa [P] using atBound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
