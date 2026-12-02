import IPRADerivations.AnalyticNumberTheory.PowerResidueInversion
import IPRADerivations.AnalyticNumberTheory.PowerResidueForward

/-!
# The backward transfer for progression rows (`riemann_ipra_prime_criteria_2026-11-20`, `thm:powerdivisor`)

Packet: `analytic-number-theory/riemann_ipra_prime_criteria_2026-11-20`, `new-growth.tex`, proof of Theorem
`thm:powerdivisor`: "The reverse formula uses `μ(d) B_{h,q,b_d}` … In both directions the input bound applies to the
index chosen at each term because its constant precedes all residue choices."

For signed bodies `a⁺, a⁻`, `q ≥ 2`, a reduced residue `b < q` and `h ≥ 2`:

* `unit_pow`: `|u X − u Y|^K ≤ R` for an indicator `u ∈ {0, 1}` when `|X − Y|^K ≤ R` follows from `u = 1` (`K ≥ 1`);
* `rs_shift_g`, `rBg_succ`: the weighted row sums of `PowerAbstractInversion` start at `d = 1`;
* `tPr`, `tNr`, `t_sums_res`: the signed terms `μ⁺R⁺ + μ⁻R⁻` and `μ⁺R⁻ + μ⁻R⁺` with
  `R^±(d) = [gcd(d^h,q)=1] B^±_{h;q,b_{d^h}}(⌊N/d^h⌋)` (`PowerResidueInversion.Rt`);
* `backward_res_core`: `|A_{q,b}(N)|^{2r} ≤ (c+1)(8r)^{2r} N^{r+1}` from the residue-uniform row bound
  `∀b' reduced ∀M |B_{h;q,b'}(M)|^{4r} ≤ c M^{2r+1}` (`PowerResidueForward.InR` for the bodies `b_h`), by
  `PowerResidueInversion.inversion_res` and `PowerTransfer.transfer`.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.PowerResidueBackward

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.PowerAbstractInversion (rBg RSg inst2_rBg)
open LeanProofs.IPRA.AnalyticNumberTheory.PowerResidueInversion (Rt Rt_at inversion_res)
open LeanProofs.IPRA.AnalyticNumberTheory.PowerResidueForward (InR gated_power_bound gated_inR_at)
open LeanProofs.IPRA.AnalyticNumberTheory.PowerResidueRows (mask bvB Xp MB hyps_shift)
open LeanProofs.IPRA.AnalyticNumberTheory.PowerDivisorInversion (Zp wP wN)
open LeanProofs.IPRA.AnalyticNumberTheory.PowerDivisorGrowth (mqB mq_at arg_bound mobiusMix mobius_row_at
  mobius_row_sum weighted_row_shift weighted_row_succ inversion_absd mu_mix mu_sum_le)
open LeanProofs.IPRA.AnalyticNumberTheory.PowerTransfer (transfer TermBound k4 r8)
open LeanProofs.IPRA.Combinatorics.BinomialTheorem (congrPw)
open LeanProofs.IPRA.AnalyticNumberTheory.WeightedBound (absd_congr)
open LeanProofs.IPRA.AnalyticNumberTheory.Mobius (muP muN)

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- `|uX − uY|^K ≤ R` for an indicator `u`, given the bound at `u = 1` (`K ≥ 1`). -/
theorem unit_pow {u X Y K R : PTm n} (hK : Γ ⊢[PRAAx] le one K) (hu : Γ ⊢[PRAAx] (u ≐ zero) ⋎ (u ≐ one))
    (h : ((u ≐ one) :: Γ) ⊢[PRAAx] le (pw (absd X Y) K) R) :
    Γ ⊢[PRAAx] le (pw (absd (u * X) (u * Y)) K) R :=
  gated_power_bound hK hu h

/-! ## The weighted row sums from `d = 1` -/

theorem rs_shift_g (R w : PTm 2) (N h y : PTm n) :
    Γ ⊢[PRAAx] RSg R w N h y ≐ ap2 (sumF (shiftBody (rBg R w))) N (Zp N h y) :=
  weighted_row_shift R w N h y

theorem rBg_succ (R w : PTm 2) (i P : PTm n) :
    Γ ⊢[PRAAx] inst2 (shiftBody (rBg R w)) i P ≐ inst2 w (succ i) P * inst2 R (succ i) P :=
  weighted_row_succ R w i P

variable (aP aN : PTm 2)

/-- `t⁺ = μ⁺ R⁺ + μ⁻ R⁻` and `t⁻ = μ⁺ R⁻ + μ⁻ R⁺` at `d = i + 1`. -/
def tPr : PTm 2 := mobiusMix (shiftBody (Rt aP)) (shiftBody (Rt aN))
def tNr : PTm 2 := mobiusMix (shiftBody (Rt aN)) (shiftBody (Rt aP))

/-- `Σ_{i<N} t⁺ = R_{μ⁺}(a⁺) + R_{μ⁻}(a⁻)` and `Σ_{i<N} t⁻ = R_{μ⁺}(a⁻) + R_{μ⁻}(a⁺)`. -/
theorem t_sums_res (N h y : PTm n) :
    Γ ⊢[PRAAx] (ap2 (sumF (tPr aP aN)) N (Zp N h y) ≐ RSg (Rt aP) wP N h y + RSg (Rt aN) wN N h y) ⋏
      (ap2 (sumF (tNr aP aN)) N (Zp N h y) ≐ RSg (Rt aN) wP N h y + RSg (Rt aP) wN N h y) :=
  .andI (mobius_row_sum (Rt aP) (Rt aN) N h y) (mobius_row_sum (Rt aN) (Rt aP) N h y)

private theorem mixed_residue_at (i N q b h y : PTm n) :
    let D := pw (succ i) h
    let u := eqb (gcd D q) one
    let M := quo N D
    let bD := res D q b
    Γ ⊢[PRAAx] inst2 (tPr aP aN) i (Zp N h (Xp q b h y)) ≐
      muP (succ N) (succ i) * (u * MB aP M q bD h y) +
        muN (succ N) (succ i) * (u * MB aN M q bD h y) := by
  have at_row (a : PTm 2) := Rt_at (Γ := Γ) a (succ i) N q b h y
  dsimp only
  exact mobius_row_at
    (show Γ ⊢[PRAAx] inst2 (shiftBody (Rt aP)) i (Zp N h (Xp q b h y)) ≐ _ by
      rw [inst2_shiftBody]; exact at_row aP)
    (show Γ ⊢[PRAAx] inst2 (shiftBody (Rt aN)) i (Zp N h (Xp q b h y)) ≐ _ by
      rw [inst2_shiftBody]; exact at_row aN)

/-- `|A_{q,b}(N)|^{2r} ≤ (c+1)(8r)^{2r} N^{r+1}` from `∀b' reduced ∀M |B_{h;q,b'}(M)|^{4r} ≤ c M^{2r+1}`. -/
theorem backward_res_core {q b h r c : PTm n} (hq : Γ ⊢[PRAAx] le two q) (hb : Γ ⊢[PRAAx] lt b q)
    (hc : Γ ⊢[PRAAx] gcd b q ≐ one) (hh : Γ ⊢[PRAAx] le two h) (hr : Γ ⊢[PRAAx] le one r) (y : PTm n)
    (hB : Γ ⊢[PRAAx] InR (bvB aP) (bvB aN) q (pairT h y) r c) (N : PTm n) :
    Γ ⊢[PRAAx] le (pw (absd (Apre (mask aP) N (pairT (pairT q b) y)) (Apre (mask aN) N (pairT (pairT q b) y)))
      (two * r)) (succ c * pw (r8 r) (two * r) * pw N (succ r)) := by
  have hh1 : Γ ⊢[PRAAx] le one h := by ipra_le sl hh + 1
  have ht : Γ ⊢[PRAAx] TermBound (tPr aP aN) (tNr aP aN) mqB N (Zp N h (Xp q b h y)) r c := by
    refine .allI (.impI ?_)
    rw [show Syn.shift (Zp N h (Xp q b h y)) =
      Zp (Syn.shift N) (Syn.shift h) (Xp (Syn.shift q) (Syn.shift b) (Syn.shift h) (Syn.shift y)) by simp [Syn.shift]]
    let Λ : List (Fm PTm (n + 1)) := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift
    let D := pw (succ (var 0)) (Syn.shift h)
    let M := quo (Syn.shift N) D
    let bD := res D (Syn.shift q) (Syn.shift b)
    let u := eqb (gcd D (Syn.shift q)) one
    let XP := u * MB aP M (Syn.shift q) bD (Syn.shift h) (Syn.shift y)
    let XN := u * MB aN M (Syn.shift q) bD (Syn.shift h) (Syn.shift y)
    have ep := mixed_residue_at (Γ := Λ) aP aN (var 0) (Syn.shift N) (Syn.shift q) (Syn.shift b) (Syn.shift h) (Syn.shift y)
    have en := mixed_residue_at (Γ := Λ) aN aP (var 0) (Syn.shift N) (Syn.shift q) (Syn.shift b) (Syn.shift h) (Syn.shift y)
    have em := mq_at (Γ := Λ) (var 0) (Syn.shift N) (Syn.shift h) (Xp (Syn.shift q) (Syn.shift b) (Syn.shift h) (Syn.shift y))
    have mix := mu_mix (Γ := Λ) (b := XP) (c := XN) (mu_sum_le (succ (Syn.shift N)) (succ (var 0)))
    have bound := gated_inR_at (bvB aP) (bvB aN) hq hb hc hr hB D M
    dsimp only at bound
    rw [shift_pairT h y] at bound
    exact le_congr (congrPw (absd_congr ep en) (.eqRefl _)).eqSymm
      (congrMul (.eqRefl _) (congrPw em (.eqRefl _))).eqSymm (le_trans (pw_le_pw _ mix) bound.wk)
  have tr := transfer (tPr aP aN) (tNr aP aN) mqB hr (arg_bound hh N (Xp q b h y)) ht
  have ts := t_sums_res aP aN (Γ := Γ) N h (Xp q b h y)
  have e := inversion_absd ts.andE₁ ts.andE₂ (inversion_res aP hq hb hc hh1 N y) (inversion_res aN hq hb hc hh1 N y)
  exact le_congr (congrPw e (.eqRefl _)) (.eqRefl _) tr

end LeanProofs.IPRA.AnalyticNumberTheory.PowerResidueBackward
