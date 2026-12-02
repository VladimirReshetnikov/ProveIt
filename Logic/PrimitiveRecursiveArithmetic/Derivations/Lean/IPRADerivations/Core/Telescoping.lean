import IPRADerivations.Core.SumLemmas
import IPRADerivations.Core.LinearCombination

/-!
# Telescoping sums

* `tele_nat`: `∑_{i<N} a(i+1) + a(0) = ∑_{i<N} a(i) + a(N)`;
* `tele_signed`: for a signed sequence `p − q` given by its positive and negative parts,
  `∑_{i<N} ((p − q)(i+1) − (p − q)(i)) = (p − q)(N) − (p − q)(0)`, written without subtraction:
  `∑_{i<N} (p(i+1) + q(i)) + p(0) + q(N) = ∑_{i<N} (p(i) + q(i+1)) + p(N) + q(0)`;
* `closed_signed`: if `(p − q)(N) = (p − q)(0)`, the two sums are equal, i.e. the sum of the
  differences around a closed chain is zero.
-/

set_option linter.unusedSimpArgs false

namespace LeanProofs.IPRA

open LeanProofs.ConciseIPRA
open Syn
open scoped Fm
open ConciseIPRA.PTm (app zero succ)
open LeanProofs.IPRA.PTm (num monus pred)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- `∑_{i<N} a(i+1) + a(0) = ∑_{i<N} a(i) + a(N)`. -/
theorem tele_nat (a : PTm 2) (N x : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF (shiftBody a)) N x + inst2 a zero x ≐ ap2 (sumF a) N x + inst2 a N x :=
  sum_shift_balance a N x

/-- The body `p(i+1) + q(i)`. -/
abbrev upB (p q : PTm 2) : PTm 2 := addBody (shiftBody p) q
/-- The body `p(i) + q(i+1)`. -/
abbrev dnB (p q : PTm 2) : PTm 2 := addBody p (shiftBody q)

theorem tele_signed_base (p q : PTm 2) (x : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF (upB p q)) zero x + inst2 p zero x + inst2 q zero x ≐
      ap2 (sumF (dnB p q)) zero x + inst2 p zero x + inst2 q zero x := by
  ipra_lc natEq (sum_zero (Γ := Γ) (upB p q) x) - natEq (sum_zero (Γ := Γ) (dnB p q) x)

theorem tele_signed_step (p q : PTm 2) {N x : PTm n}
    (ih : Γ ⊢[PRAAx] ap2 (sumF (upB p q)) N x + inst2 p zero x + inst2 q N x ≐
      ap2 (sumF (dnB p q)) N x + inst2 p N x + inst2 q zero x) :
    Γ ⊢[PRAAx] ap2 (sumF (upB p q)) (succ N) x + inst2 p zero x + inst2 q (succ N) x ≐
      ap2 (sumF (dnB p q)) (succ N) x + inst2 p (succ N) x + inst2 q zero x := by
  have s₁ := sum_succ' (Γ := Γ) (upB p q) N x
  rw [inst2_addBody, inst2_shiftBody] at s₁
  have s₂ := sum_succ' (Γ := Γ) (dnB p q) N x
  rw [inst2_addBody, inst2_shiftBody] at s₂
  ipra_lc natEq ih + natEq s₁ - natEq s₂

/-- Signed telescoping:
`∑_{i<N} (p(i+1) + q(i)) + p(0) + q(N) = ∑_{i<N} (p(i) + q(i+1)) + p(N) + q(0)`. -/
theorem tele_signed (p q : PTm 2) (N x : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF (upB p q)) N x + inst2 p zero x + inst2 q N x ≐
      ap2 (sumF (dnB p q)) N x + inst2 p N x + inst2 q zero x := by
  have pBalance := natEq (sum_shift_balance (Γ := Γ) p N x)
  have qBalance := natEq (sum_shift_balance (Γ := Γ) q N x)
  ipra_lc natEq (sum_add (Γ := Γ) (shiftBody p) q N x) + pBalance -
    qBalance - natEq (sum_add (Γ := Γ) p (shiftBody q) N x)

/-- Around a closed chain, `(p − q)(N) = (p − q)(0)`, the differences sum to zero. -/
theorem closed_signed (p q : PTm 2) {N x : PTm n}
    (hc : Γ ⊢[PRAAx] inst2 p N x + inst2 q zero x ≐ inst2 p zero x + inst2 q N x) :
    Γ ⊢[PRAAx] ap2 (sumF (upB p q)) N x ≐ ap2 (sumF (dnB p q)) N x := by
  refine add_right_cancel (c := inst2 p zero x + inst2 q N x) ?_
  have t := natEq (tele_signed (Γ := Γ) p q N x); have c := natEq hc
  apply deriveNat; ipra_simps
  linear_combination t + c

end LeanProofs.IPRA
