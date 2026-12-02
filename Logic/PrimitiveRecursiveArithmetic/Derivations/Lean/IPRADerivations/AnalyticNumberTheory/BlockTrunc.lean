import IPRADerivations.AnalyticNumberTheory.BlockFloor
import IPRADerivations.AnalyticNumberTheory.PNTStageStep
import IPRADerivations.Foundations.ProductSumDomination

/-!
# Truncating the excess sum of the Chebyshev block identity (`pnt_ipra_constructive_2026-11-14`, `con:signed`)

Packet: `analytic-number-theory/pnt_ipra_constructive_2026-11-14`, `selberg.tex`, `sb:signed-integral`. In
`ChebyshevBlock.block_id` the excess `E_b(D) = Σ_{1≤n≤x} b(n)(⌊x/n⌋ ∸ D)` only has terms with `n ≤ P = ⌊x/D⌋`,
and there `⌊x/n⌋ ≥ D`, so

  `E_b(D) = Σ_{n≤P} b(n)⌊x/n⌋ − D Σ_{n≤P} b(n)`:

* `quo_le_of_gt`: `⌊x/k⌋ ≤ D` for `k ≥ ⌊x/D⌋ + 1`; `le_quo_of_le`: `D ≤ ⌊x/k⌋` for `1 ≤ k ≤ ⌊x/D⌋`;
* `e_trunc`: `E_b(D) = Σ_{n≤P} b(n)(⌊x/n⌋ ∸ D)`;
* `e_split`: `Σ_{n≤P} b(n)⌊x/n⌋ = Σ_{n≤P} b(n)(⌊x/n⌋ ∸ D) + Σ_{n≤P} D b(n)` (body `dB`);
* `d_lam`: `Σ_{n≤P} D Λ(n) = D ψ(P)`; `d_f`: `Σ_{n≤P} D F = D (F P)`.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.BlockTrunc

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.HarmonicChebyshev (wt)
open LeanProofs.IPRA.AnalyticNumberTheory.WeightedBound (sg_lam)
open LeanProofs.IPRA.AnalyticNumberTheory.ChebyshevBlock (eB gB eB_at gB_at)
open LeanProofs.IPRA.AnalyticNumberTheory.BlockFloor (lB fB lB_at fB_at)
open LeanProofs.IPRA.AnalyticNumberTheory.PNTStageStep (cancel_pos pos_of_one_le)
open LeanProofs.IPRA.AnalyticNumberTheory.MobiusSummatory (gS inst2_gS)
open LeanProofs.IPRA.AnalyticNumberTheory.SymmetryInstances (sum_sg_one)
open LeanProofs.IPRA.Probability.Independence (sum_scale)
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Signum (sg sg_zero)

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- `⌊x/k⌋ ≤ D` for `D ≥ 1` and `k ≥ ⌊x/D⌋ + 1`. -/
theorem quo_le_of_gt {x D k : PTm n} (hD : Γ ⊢[PRAAx] le one D) (hk : Γ ⊢[PRAAx] le (succ (quo x D)) k) :
    Γ ⊢[PRAAx] le (quo x k) D := by
  have hk1 := le_trans (zero_lt_succ (quo x D)) hk
  have hi := Division.lt_mul_of_quo_lt (pos_of_one_le hD) hk
  exact le_of_lt (Division.quo_lt_of_lt_mul (pos_of_one_le hk1) (lt_congr (.eqRefl _) (mul_comm _ _) hi))

/-- `D ≤ ⌊x/k⌋` for `1 ≤ k ≤ ⌊x/D⌋`. -/
theorem le_quo_of_le {x D k : PTm n} (hk1 : Γ ⊢[PRAAx] le one k) (hk : Γ ⊢[PRAAx] le k (quo x D)) :
    Γ ⊢[PRAAx] le D (quo x k) := by
  refine le_quo_of_mul_le (pos_of_one_le hk1) ?_
  refine .orE (zero_or_succ D) ?_ ?_
  · have e := natEq (Prf.hyp0 : ((D ≐ zero) :: Γ) ⊢[PRAAx] D ≐ zero)
    ipra_le 𝔞 x with 𝔞 k * e
  · have hD : ((D ≐ succ (pred D)) :: Γ) ⊢[PRAAx] D ≐ succ (pred D) := Prf.hyp0
    exact le_congr (mul_comm _ _) (.eqRefl _) (Division.mul_le_of_le_quo hD hk.wk)

/-- `E_b(D) = Σ_{n≤⌊x/D⌋} b(n)(⌊x/n⌋ ∸ D)`. -/
theorem e_trunc (b : PTm 2) {x D z : PTm n} (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] ap2 (sumF (eB b)) (succ x) (pairT x (pairT D z)) ≐
      ap2 (sumF (eB b)) (succ (quo x D)) (pairT x (pairT D z)) := by
  have hP := Order.succ_le_succ (Division.quo_le_self (x := x) (pos_of_one_le hD))
  refine sum_cut_at (eB b) hP (.allI ?_)
  simp only [shift_pairT]
  rw [show Syn.shift (succ (quo x D)) = succ (quo (Syn.shift x) (Syn.shift D)) by simp [Syn.shift]]
  have q := quo_le_of_gt (x := Syn.shift x) (Order.shift_one_le hD) (le_add_right _ (var 0))
  exact (eB_at _ _ _ _ _).eqTrans ((congrMul (.eqRefl _) q).eqTrans (mul_zero _))

/-- `[n ≥ 1] D b(n)` over `0 = n`, `1 = (x, (D, z))`. -/
abbrev dB (b : PTm 2) : PTm 2 := fstT (sndT (var 1)) * (sg (var 0) * Syn.subst ![var 0, sndT (var 1)] b)

theorem dB_at (b : PTm 2) (k X D z : PTm n) :
    Γ ⊢[PRAAx] inst2 (dB b) k (pairT X (pairT D z)) ≐ D * (sg k * inst2 b k (pairT D z)) := by
  have raw : inst2 (dB b) k (pairT X (pairT D z)) =
      fstT (sndT (pairT X (pairT D z))) * (sg k * inst2 b k (sndT (pairT X (pairT D z)))) := by
    simp only [inst2, dB, PTm.subst_mul, subst_reindex2]; simp [sg]
  rw [raw]
  exact congrMul (Prf.fstE (snd_pair _ _))
    (congrMul (.eqRefl _) (congrInst2 b (.eqRefl _) (snd_pair _ _)))

theorem split_alg {s c q d D : PTm n} (h : Γ ⊢[PRAAx] q ≐ D + d) :
    Γ ⊢[PRAAx] (s * c) * q ≐ (s * c) * d + D * (s * c) := by
  ipra_lc 𝔞 s * 𝔞 c * natEq h

theorem split_zero {s c q d D : PTm n} (h : Γ ⊢[PRAAx] s ≐ zero) :
    Γ ⊢[PRAAx] (s * c) * q ≐ (s * c) * d + D * (s * c) := by
  ipra_lc (𝔞 c * 𝔞 q - 𝔞 c * 𝔞 d - 𝔞 D * 𝔞 c) * natEq h

/-- `Σ_{n≤P} b(n)⌊x/n⌋ = Σ_{n≤P} b(n)(⌊x/n⌋ ∸ D) + Σ_{n≤P} D b(n)`, `P = ⌊x/D⌋`. -/
theorem e_split (b : PTm 2) (x D z : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF (gB b)) (succ (quo x D)) (pairT x (pairT D z)) ≐
      ap2 (sumF (eB b)) (succ (quo x D)) (pairT x (pairT D z)) + ap2 (sumF (dB b)) (succ (quo x D)) (pairT x (pairT D z)) := by
  refine sum_add2 (eB b) (dB b) (gB b) (.allI (.impI ?_))
  simp only [shift_pairT]
  refine (gB_at _ _ _ _).eqTrans (.eqSymm ((congrAdd (eB_at _ _ _ _ _) (dB_at _ _ _ _ _)).eqTrans ?_))
  refine .eqSymm (.orE (zero_or_succ (var 0)) (split_zero ((congrSg Prf.hyp0).eqTrans sg_zero)) ?_)
  have hv : (lt (var 0) (Syn.shift (succ (quo x D))) :: Γ.map Fm.shift) ⊢[PRAAx]
      le (var 0) (quo (Syn.shift x) (Syn.shift D)) := by
    have h0 : (lt (var 0) (Syn.shift (succ (quo x D))) :: Γ.map Fm.shift) ⊢[PRAAx]
        lt (var 0) (Syn.shift (succ (quo x D))) := Prf.hyp0
    have e : Syn.shift (succ (quo x D)) = succ (quo (Syn.shift x) (Syn.shift D)) := by simp [Syn.shift]
    rw [e] at h0 ⊢; exact Order.le_of_lt_succ h0
  have hk1 : ((var 0 ≐ succ (pred (var 0))) :: lt (var 0) (Syn.shift (succ (quo x D))) :: Γ.map Fm.shift) ⊢[PRAAx]
      le one (var 0) := le_congr (.eqRefl _) Prf.hyp0.eqSymm (Order.succ_le_succ (zero_le _))
  have q := le_quo_of_le hk1 hv.wk
  exact split_alg (eq_add_of_le q)

/-- `Σ_{n≤P} D Λ(n) = D ψ(P)`. -/
theorem d_lam (N x D z : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF (dB lB)) (succ N) (pairT x (pairT D z)) ≐ D * Psi wt N z := by
  refine sum_scale (dB lB) (LamB wt) (succ N) D z (pairT x (pairT D z)) (.allI (.impI ?_))
  simp only [shift_pairT]
  rw [inst2_LamB]
  exact (dB_at _ _ _ _ _).eqTrans (congrMul (.eqRefl _) ((congrMul (.eqRefl _) (lB_at _ _ _)).eqTrans (sg_lam _ _)))

/-- `Σ_{n≤P} D F = D (F P)`. -/
theorem d_f (N x D K L : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF (dB fB)) (succ N) (pairT x (pairT D (pairT K (fact L)))) ≐ D * (fact L * N) := by
  have scaled := sum_scale (Γ := Γ) (dB fB) (gS one) (succ N) (D * fact L) zero (pairT x (pairT D (pairT K (fact L))))
    (.allI (.impI (by
      simp only [shift_pairT, shift_fact', inst2_gS, Mobius.one_inst]
      rw [show Syn.shift (D * fact L) = Syn.shift D * fact (Syn.shift L) by simp [Syn.shift]]
      exact (dB_at _ _ _ _ _).eqTrans
        ((congrMul (.eqRefl _) (congrMul (.eqRefl _) (fB_at _ _ _ _))).eqTrans (by ipra_ring)))))
  exact scaled.eqTrans ((congrMul (.eqRefl _) (sum_sg_one N zero)).eqTrans (mul_assoc _ _ _))

end LeanProofs.IPRA.AnalyticNumberTheory.BlockTrunc
