import IPRADerivations.AnalyticNumberTheory.GRH.CertifiedLowerBound
import IPRADerivations.AnalyticNumberTheory.GRH.TwistTail

/-!
# GRH in iPRA, step 72: a passing certificate for the twisted vector

The auxiliary twist of the translation report (`chapters/disks.tex`, `dsk:group-twist`) is certified with the
`φ(Q)`-dimensional twisted vector `U^κ_N = (twTabPB rwG, twTabMB rwG)` of `GRH/TwistVector`, read at
`twPar N Q y d` with the evaluator weights `w_n = rootWeight K a b n` (`GRH/EvaluatorTail.rwG`,
`y = ⟨K, ⟨a, b⟩⟩`). At the principal character modulo `Q` (`χ⁺ = gaUnitB`, `χ⁻ = 0`, `t = Q`) its evaluation is
the weighted `κ·χ₀` series (`tw_eval_principal_pos/neg`; no regularization), and `GRH/TwistTail.twist_eval_cauchy`
bounds the change from `N` to `M ≥ N` by `2dQ · w_{N+1}`. This module mirrors
`GRH/CertifiedLowerBound.quad_certified_lower` (step 70): for an arbitrary signed certificate `V = (vp, vm)` with
parameter `v`, if

  `D · ‖c · e − U^κ_N ∗ V‖₁ + ‖V‖₁ · E ≤ D · c` and `‖V‖₁ ≥ 1`,

then for every `M ≥ N`, `E ≤ D · |Â^κ_M(χ₀)| + D · (2dQ · w_{N+1})`, with `|Â^κ_M(χ₀)|` the distance of the two
evaluations of `U^κ_M`.

**Results** (in the order of the targets).

1. `gaUnit_mulP`, `gaUnit_mulM`, `gaUnit_bound`, `gaUnit_oneP`, `gaUnit_oneM`: the five real-character hypotheses
   of `ga_cert_test` for the principal character `(gaUnitB, 0)` modulo `Q ≥ 1` (`q = t = Q`), transferred from
   `QuadraticCharacter.prin_*`: `gaUnitB` and `prinP` read the same bit `[gcd(x, q) = 1]` (`inst2_gaUnitB`,
   `inst2_prinP`), and `prinM` and `0` both read `0` (`inst2_prinM`, `GroupAlgebraEval.gev_inst2_zero`).
2. `twist_cert_value`: `ga_cert_test` at `U^κ_N` and the principal character modulo `Q`:
   `E ≤ D · |evP U^κ_N − evM U^κ_N|` (the evaluation is used as is).
3. `twist_certified_lower`: for `N ≤ M`, `E ≤ D · |evP U^κ_M − evM U^κ_M| + D · (2 (d Q) · w_{N+1})`, from 2,
   `twist_eval_cauchy` at `N ≤ M`, `CertifiedLowerBound.absd_cross_le` and `mul_le_mul_left`.
-/

set_option linter.unusedSimpArgs false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open LeanProofs.ConciseIPRA
open LeanProofs.IPRA
open LeanProofs.IPRA.AnalyticNumberTheory.AbsDiff (absd absd_le le_absd_l le_absd_r)
open scoped Fm
open scoped LeanProofs.IPRA.Atoms
open LeanProofs.ConciseIPRA.PTm (app zero succ)
open LeanProofs.IPRA.PTm (monus num pred)
open LeanProofs.ConciseIPRA.Syn (var)
open LeanProofs.IPRA.DiophantineNumberTheory.GaussLemma (rb)

variable {k : Nat} {Γ : List (Fm PTm k)}

/-! ## Target 1: the principal character `(gaUnitB, 0)` modulo `Q` -/

/-- **Target 1**, multiplicativity of the positive part: `S(xy mod Q) = S(x) S(y) + 0 · 0` for `x, y < Q`
(`S = gaUnitB`, `Q ≥ 1`). -/
theorem gaUnit_mulP {Q : PTm k} (hQ : Γ ⊢[PRAAx] le (succ zero) Q) :
    Γ ⊢[PRAAx] Fm.all (Fm.all (lt (var 1) (Syn.shift (Syn.shift Q)) ⟶
      (lt (var 0) (Syn.shift (Syn.shift Q)) ⟶
      (inst2 gaUnitB (rem (var 1 * var 0) (Syn.shift (Syn.shift Q))) (Syn.shift (Syn.shift Q)) ≐
        inst2 gaUnitB (var 1) (Syn.shift (Syn.shift Q)) * inst2 gaUnitB (var 0) (Syn.shift (Syn.shift Q)) +
        inst2 (zero : PTm 2) (var 1) (Syn.shift (Syn.shift Q)) *
          inst2 (zero : PTm 2) (var 0) (Syn.shift (Syn.shift Q)))))) := by
  have h := prin_mulP (Γ := Γ) hQ
  first
  | exact h
  | (simpa only [inst2_prinP, inst2_prinM, inst2_gaUnitB, gev_inst2_zero] using h)
  | (simpa [inst2_prinP, inst2_prinM, inst2_gaUnitB, gev_inst2_zero] using h)

/-- **Target 1**, multiplicativity of the negative part: `0 = S(x) · 0 + 0 · S(y)` for `x, y < Q`. -/
theorem gaUnit_mulM (Q : PTm k) :
    Γ ⊢[PRAAx] Fm.all (Fm.all (lt (var 1) (Syn.shift (Syn.shift Q)) ⟶
      (lt (var 0) (Syn.shift (Syn.shift Q)) ⟶
      (inst2 (zero : PTm 2) (rem (var 1 * var 0) (Syn.shift (Syn.shift Q))) (Syn.shift (Syn.shift Q)) ≐
        inst2 gaUnitB (var 1) (Syn.shift (Syn.shift Q)) * inst2 (zero : PTm 2) (var 0) (Syn.shift (Syn.shift Q)) +
        inst2 (zero : PTm 2) (var 1) (Syn.shift (Syn.shift Q)) *
          inst2 gaUnitB (var 0) (Syn.shift (Syn.shift Q)))))) := by
  have h := prin_mulM (Γ := Γ) Q
  first
  | exact h
  | (simpa only [inst2_prinP, inst2_prinM, inst2_gaUnitB, gev_inst2_zero] using h)
  | (simpa [inst2_prinP, inst2_prinM, inst2_gaUnitB, gev_inst2_zero] using h)

/-- **Target 1**, the bound: `S(x) + 0 ≤ 1` for `x < Q`. -/
theorem gaUnit_bound (Q : PTm k) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift Q) ⟶
      le (inst2 gaUnitB (var 0) (Syn.shift Q) + inst2 (zero : PTm 2) (var 0) (Syn.shift Q)) (succ zero)) := by
  have h := prin_bound (Γ := Γ) Q
  first
  | exact h
  | (simpa only [inst2_prinP, inst2_prinM, inst2_gaUnitB, gev_inst2_zero] using h)
  | (simpa [inst2_prinP, inst2_prinM, inst2_gaUnitB, gev_inst2_zero] using h)

/-- **Target 1**, the unit, positive part: `S(1 mod Q) = 1` for `Q ≥ 1`. -/
theorem gaUnit_oneP {Q : PTm k} (hQ : Γ ⊢[PRAAx] le (succ zero) Q) :
    Γ ⊢[PRAAx] inst2 gaUnitB (rem (succ zero) Q) Q ≐ succ zero := by
  have h := prin_oneP (Γ := Γ) hQ
  first
  | exact h
  | (simpa only [inst2_prinP, inst2_gaUnitB] using h)
  | (simpa [inst2_prinP, inst2_gaUnitB] using h)

/-- **Target 1**, the unit, negative part: `0(1 mod Q) = 0`. -/
theorem gaUnit_oneM (Q : PTm k) : Γ ⊢[PRAAx] inst2 (zero : PTm 2) (rem (succ zero) Q) Q ≐ zero := by
  rw [gev_inst2_zero]
  exact .eqRefl _

/-! ## Target 2: the residual test at the twisted vector -/

/-- **Target 2**: `ga_cert_test` at the twisted vector `U^κ_N = (twTabPB rwG, twTabMB rwG)` (parameter
`twPar N Q y d`) and the principal character `(gaUnitB, 0)` modulo `Q ≥ 1` (`q = t = Q`): if `‖V‖₁ ≥ 1` and
`D · ‖c · e − U^κ_N ∗ V‖₁ + ‖V‖₁ · E ≤ D · c`, then `E ≤ D · |evP U^κ_N − evM U^κ_N|`. -/
theorem twist_cert_value (vp vm : PTm 2) (c D E : PTm k) {N Q y d v : PTm k}
    (hQ : Γ ⊢[PRAAx] le (succ zero) Q)
    (hV : Γ ⊢[PRAAx] le (succ zero) (gaNorm vp vm Q v))
    (hT : Γ ⊢[PRAAx] le
      (D * gaNorm (gaSubScPB (gaSNegB (twTabPB rwG) (twTabMB rwG) vp vm))
            (gaSubNB (gaSPosB (twTabPB rwG) (twTabMB rwG) vp vm))
          Q (pairT (pairT c Q) (gaPar Q (twPar N Q y d) v)) +
        gaNorm vp vm Q v * E)
      (D * c)) :
    Γ ⊢[PRAAx] le E (D *
      absd (evP (twTabPB rwG) (twTabMB rwG) gaUnitB (zero : PTm 2) Q (twPar N Q y d) Q)
        (evM (twTabPB rwG) (twTabMB rwG) gaUnitB (zero : PTm 2) Q (twPar N Q y d) Q)) :=
  ga_cert_test (twTabPB rwG) (twTabMB rwG) vp vm gaUnitB (zero : PTm 2) c D E (q := Q) (u := twPar N Q y d)
    (v := v) (t := Q) hQ (gaUnit_mulP hQ) (gaUnit_mulM Q) (gaUnit_bound Q) (gaUnit_oneP hQ) (gaUnit_oneM Q)
    hV hT

/-! ## Target 3: every longer truncation -/

/-- **Target 3** (`thm:cert` for the auxiliary twist `dsk:group-twist`, finite form): for an odd prime `d`,
`Q ≥ 1`, `gcd(Q, d) = 1` and the evaluator weights `w_n = rootWeight K a b n`, if the residual test passes for the
twisted vector `U^κ_N` at the principal character modulo `Q`, then for every `M ≥ N`
`E ≤ D · |evP U^κ_M − evM U^κ_M| + D · (2 (d Q) · w_{N+1})`. -/
theorem twist_certified_lower (vp vm : PTm 2) (c D E : PTm k) {N M d Q K a b v : PTm k}
    (hp : Γ ⊢[PRAAx] Primes.prime d) (hodd : Γ ⊢[PRAAx] par d ≐ one)
    (hQ : Γ ⊢[PRAAx] le (succ zero) Q) (hc : Γ ⊢[PRAAx] gcd Q d ≐ one) (hNM : Γ ⊢[PRAAx] le N M)
    (hV : Γ ⊢[PRAAx] le (succ zero) (gaNorm vp vm Q v))
    (hT : Γ ⊢[PRAAx] le
      (D * gaNorm (gaSubScPB (gaSNegB (twTabPB rwG) (twTabMB rwG) vp vm))
            (gaSubNB (gaSPosB (twTabPB rwG) (twTabMB rwG) vp vm))
          Q (pairT (pairT c Q) (gaPar Q (twPar N Q (pairT K (pairT a b)) d) v)) +
        gaNorm vp vm Q v * E)
      (D * c)) :
    Γ ⊢[PRAAx] le E
      (D * absd (evP (twTabPB rwG) (twTabMB rwG) gaUnitB (zero : PTm 2) Q (twPar M Q (pairT K (pairT a b)) d) Q)
          (evM (twTabPB rwG) (twTabMB rwG) gaUnitB (zero : PTm 2) Q (twPar M Q (pairT K (pairT a b)) d) Q) +
        D * (two * (d * Q) * rootWeight K a b (succ N))) := by
  have h4 : Γ ⊢[PRAAx] le E (D *
      absd (evP (twTabPB rwG) (twTabMB rwG) gaUnitB (zero : PTm 2) Q (twPar N Q (pairT K (pairT a b)) d) Q)
        (evM (twTabPB rwG) (twTabMB rwG) gaUnitB (zero : PTm 2) Q (twPar N Q (pairT K (pairT a b)) d) Q)) :=
    twist_cert_value vp vm c D E (N := N) (Q := Q) (y := pairT K (pairT a b)) (d := d) (v := v) hQ hV hT
  have hy : Γ ⊢[PRAAx] le
      (absd (evP (twTabPB rwG) (twTabMB rwG) gaUnitB (zero : PTm 2) Q (twPar M Q (pairT K (pairT a b)) d) Q +
          evM (twTabPB rwG) (twTabMB rwG) gaUnitB (zero : PTm 2) Q (twPar N Q (pairT K (pairT a b)) d) Q)
        (evM (twTabPB rwG) (twTabMB rwG) gaUnitB (zero : PTm 2) Q (twPar M Q (pairT K (pairT a b)) d) Q +
          evP (twTabPB rwG) (twTabMB rwG) gaUnitB (zero : PTm 2) Q (twPar N Q (pairT K (pairT a b)) d) Q))
      (two * (d * Q) * rootWeight K a b (succ N)) :=
    twist_eval_cauchy hp hodd hQ hc K a b hNM
  have h2 : Γ ⊢[PRAAx] le
      (absd (evP (twTabPB rwG) (twTabMB rwG) gaUnitB (zero : PTm 2) Q (twPar N Q (pairT K (pairT a b)) d) Q)
        (evM (twTabPB rwG) (twTabMB rwG) gaUnitB (zero : PTm 2) Q (twPar N Q (pairT K (pairT a b)) d) Q))
      (absd (evP (twTabPB rwG) (twTabMB rwG) gaUnitB (zero : PTm 2) Q (twPar M Q (pairT K (pairT a b)) d) Q)
          (evM (twTabPB rwG) (twTabMB rwG) gaUnitB (zero : PTm 2) Q (twPar M Q (pairT K (pairT a b)) d) Q) +
        two * (d * Q) * rootWeight K a b (succ N)) :=
    absd_cross_le hy
  have h3 : Γ ⊢[PRAAx] le
      (D *
        absd (evP (twTabPB rwG) (twTabMB rwG) gaUnitB (zero : PTm 2) Q (twPar N Q (pairT K (pairT a b)) d) Q)
          (evM (twTabPB rwG) (twTabMB rwG) gaUnitB (zero : PTm 2) Q (twPar N Q (pairT K (pairT a b)) d) Q))
      (D *
        (absd (evP (twTabPB rwG) (twTabMB rwG) gaUnitB (zero : PTm 2) Q (twPar M Q (pairT K (pairT a b)) d) Q)
            (evM (twTabPB rwG) (twTabMB rwG) gaUnitB (zero : PTm 2) Q (twPar M Q (pairT K (pairT a b)) d) Q) +
          two * (d * Q) * rootWeight K a b (succ N))) :=
    mul_le_mul_left D h2
  -- slacks: `(D A_N − E) + (D (A_M + B) − D A_N) = D A_M + D B − E`
  ipra_le sl h4 + sl h3

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
