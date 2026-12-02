import IPRADerivations.AnalyticNumberTheory.GRH.Convolution
import IPRADerivations.DiophantineNumberTheory.ModularCertificate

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

These are the positive-modulus laws from `Division` and `ModularCertificate`.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open LeanProofs.ConciseIPRA
open LeanProofs.IPRA
open scoped Fm
open LeanProofs.ConciseIPRA.PTm (app zero succ)
open LeanProofs.IPRA.PTm (monus num pred)
open LeanProofs.ConciseIPRA.Syn (var)

variable {k : Nat} {Γ : List (Fm PTm k)}

/-- Adding a multiple of the divisor does not change the remainder. -/
theorem rem_add_mul' {x M c q : PTm k} (hM : Γ ⊢[PRAAx] M ≐ succ c) :
    Γ ⊢[PRAAx] rem (x + M * q) M ≐ rem x M :=
  Prf.andE₂ (Division.div_mod_add_mul hM)

theorem rem_add_congr {x x' y y' M c : PTm k} (hM : Γ ⊢[PRAAx] M ≐ succ c)
    (hx : Γ ⊢[PRAAx] rem x M ≐ rem x' M) (hy : Γ ⊢[PRAAx] rem y M ≐ rem y' M) :
    Γ ⊢[PRAAx] rem (x + y) M ≐ rem (x' + y') M :=
  DiophantineNumberTheory.ModularCertificate.rem_add_congr (Common.pos_of_succ hM) hx hy

theorem rem_mul_congr {x x' y y' M c : PTm k} (hM : Γ ⊢[PRAAx] M ≐ succ c)
    (hx : Γ ⊢[PRAAx] rem x M ≐ rem x' M) (hy : Γ ⊢[PRAAx] rem y M ≐ rem y' M) :
    Γ ⊢[PRAAx] rem (x * y) M ≐ rem (x' * y') M :=
  DiophantineNumberTheory.ModularCertificate.rem_mul_congr2 (Common.pos_of_succ hM) hx hy

/-- A remainder of a remainder. -/
theorem rem_rem' (x : PTm k) {M c : PTm k} (hM : Γ ⊢[PRAAx] M ≐ succ c) :
    Γ ⊢[PRAAx] rem (rem x M) M ≐ rem x M :=
  Division.rem_idempotent hM

/-- An exact readback as a remainder also gives equality after reduction. -/
theorem rem_eq_of_eq_rem {x y M c : PTm k} (hM : Γ ⊢[PRAAx] M ≐ succ c)
    (h : Γ ⊢[PRAAx] x ≐ rem y M) : Γ ⊢[PRAAx] rem x M ≐ rem y M :=
  (congrAp2 remF h (.eqRefl _)).eqTrans (rem_rem' y hM)

theorem rem_add_rems (x y : PTm k) {M c : PTm k} (hM : Γ ⊢[PRAAx] M ≐ succ c) :
    Γ ⊢[PRAAx] rem (x + y) M ≐ rem (rem x M + rem y M) M :=
  rem_add_congr hM (rem_rem' x hM).eqSymm (rem_rem' y hM).eqSymm

theorem rem_mul_rems (x y : PTm k) {M c : PTm k} (hM : Γ ⊢[PRAAx] M ≐ succ c) :
    Γ ⊢[PRAAx] rem (x * y) M ≐ rem (rem x M * rem y M) M :=
  rem_mul_congr hM (rem_rem' x hM).eqSymm (rem_rem' y hM).eqSymm

/-- Library sums with termwise equal remainders have equal remainders. -/
theorem rem_sum_congr (f g : PTm 2) (x y N : PTm k) {M c : PTm k} (hM : Γ ⊢[PRAAx] M ≐ succ c)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      (rem (inst2 f (var 0) (Syn.shift x)) (Syn.shift M) ≐ rem (inst2 g (var 0) (Syn.shift y)) (Syn.shift M)))) :
    Γ ⊢[PRAAx] rem (ap2 (sumF f) N x) M ≐ rem (ap2 (sumF g) N y) M :=
  DiophantineNumberTheory.ModularCertificate.sum_congr_mod f g (Common.pos_of_succ hM) h

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
