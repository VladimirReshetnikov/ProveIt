import IPRADerivations.AnalyticNumberTheory.DivisorSwapP
import IPRADerivations.AnalyticNumberTheory.TauLogAbel
import IPRADerivations.AnalyticNumberTheory.ConvSummatory

/-!
# The divisor count and the Abel identity for `T(y)` (`pnt_ipra_constructive_2026-11-14`, `sb:divisor-approx`)

Packet: `analytic-number-theory/pnt_ipra_constructive_2026-11-14`, `selberg.tex`, proof of Lemma `sb:divisor-approx`:
"`D(y) = Σ_{n≤y} τ(n)`" and "for `T(y) = Σ_{n≤y} τ(n) log n`, finite partial summation gives
`T(y) = D(y) log y − ∫_1^y D(t)/t dt`". With `τ = 𝟏 * 𝟏` (`DirichletLeibniz.conv one one`), the harmonic logarithm
`u_n = F λ_K(n)` and the Abel sum `A(N) = Σ_{n<N} D(n)(x_{n+1} − x_n)` of `TauLogAbel` (`x_n = S(Kn)`):

* `tau_sum`: `Σ_{n≤N} τ(n) = D(N) = S(N, N)` (`ConvSummatory.conv_summatory` with `a = b = 𝟏`);
* `tau_succ`: `D(N + 1) = D(N) + τ(N + 1)`;
* `abel_tau`: `Σ_{n≤N} τ(n) u_n + A(N) = D(N) u_N` — the finite partial summation by telescoping the product.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.TauAbelIdentity

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Harmonic (S hB inst2_h)
open LeanProofs.IPRA.AnalyticNumberTheory.HarmonicLogSquareSum (U U_paired U_zero U_increment_mul delta_paired)
open LeanProofs.IPRA.AnalyticNumberTheory.TauLogAbel (AB As inst2_AB)
open LeanProofs.IPRA.AnalyticNumberTheory.DirichletLeibniz (cvB conv cv_at)
open LeanProofs.IPRA.AnalyticNumberTheory.ConvSummatory (bS inst2_bS RB RB_at conv_summatory)
open LeanProofs.IPRA.AnalyticNumberTheory.SumPhi (sum_ones)
open LeanProofs.IPRA.Signum (sg sg_zero sg_succ)

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## `Σ τ = D` -/

theorem bS_one : bS (one : PTm 2) = one := by simp [bS]

theorem inst2_one' (k y : PTm n) : inst2 (one : PTm 2) k y = one := by simp [inst2]

/-- `Σ_{n≤N} τ(n) = D(N) = Σ_{i<N} ⌊N/(i+1)⌋`. -/
theorem tau_sum (N y : PTm n) : Γ ⊢[PRAAx] ap2 (sumF (cvF one one)) (succ N) y ≐ S N N := by
  have first : Γ ⊢[PRAAx] inst2 (RB one one) zero (pairT N y) ≐ zero :=
    (RB_at _ _ _ _ _).eqTrans (zero_mul_l (zero_mul_l sg_zero _) _)
  have tail : Γ ⊢[PRAAx] ap2 (sumF (shiftBody (RB one one))) N (pairT N y) ≐ S N N := by
    refine sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
    rw [inst2_shiftBody, inst2_h, shift_pairT]
    refine (RB_at _ _ _ _ _).eqTrans ?_
    rw [inst2_one']
    simp only [ConvSummatory.Bs, bS_one]
    refine (congrMul ((congrMul (sg_succ _) (.eqRefl _)).eqTrans (by ipra_ring))
      (sum_ones _ _)).eqTrans (one_mul _)
  exact (conv_summatory one one N y).eqTrans
    ((sum_shift _ _ _).eqTrans ((congrAdd first tail).eqTrans (zero_add _)))

/-- `D(N + 1) = D(N) + τ(N + 1)`. -/
theorem tau_succ (N y : PTm n) : Γ ⊢[PRAAx] S (succ N) (succ N) ≐ S N N + conv one one (succ N) y := by
  have s := sum_succ' (Γ := Γ) (cvF one one) (succ N) y
  rw [inst2_cvF] at s
  ipra_lc -natEq (tau_sum (succ N) y) + natEq s + natEq (tau_sum N y)

/-! ## The Abel identity -/

/-- `τ(n) u_n` with parameter `z = (K, F)`. -/
abbrev tuB : PTm 2 := ap2 (sumF (cvB one one)) (succ (var 0)) (pairT (var 0) (var 1)) *
  monus (S (fstT (var 1) * var 0) (sndT (var 1))) (S (fstT (var 1)) (sndT (var 1)))

theorem inst2_tuB (k z : PTm n) : inst2 tuB k z =
    conv one one k z * monus (S (fstT z * k) (sndT z)) (S (fstT z) (sndT z)) := by simp [inst2]

theorem tuB_at (k K F : PTm n) :
    Γ ⊢[PRAAx] inst2 tuB k (pairT K F) ≐ conv one one k (pairT K F) * U k K F := by
  rw [inst2_tuB]
  exact congrMul (.eqRefl _) (U_paired k K F)

/-- The invariant `Σ_{n≤N} τ(n) u_n + A(N) = D(N) u_N`. -/
abbrev Ab (N K F : PTm n) : Fm PTm n :=
  ap2 (sumF tuB) (succ N) (pairT K F) + As N K F ≐ S N N * U N K F

theorem ab_zero (K F : PTm n) : Γ ⊢[PRAAx] Ab zero K F := by
  have t0 := (tuB_at (Γ := Γ) zero K F).eqTrans
    (mul_eq_zero_of_right (U_zero K F))
  ipra_lc natEq (sum_succ' (Γ := Γ) tuB zero (pairT K F)) + natEq (sum_zero (Γ := Γ) tuB (pairT K F)) + natEq t0 +
    natEq (sum_zero (Γ := Γ) TauLogAbel.AB (pairT K F)) - 𝔞 (U zero K F) * natEq (sum_zero (Γ := Γ) hB (zero : PTm n))

/-- The change in the product `D(N) u_N` is the sum of the two Abel summands. -/
private theorem divisor_log_succ (N K F : PTm n) :
    Γ ⊢[PRAAx] S (succ N) (succ N) * U (succ N) K F ≐
      S N N * U N K F + (inst2 AB N (pairT K F) + inst2 tuB (succ N) (pairT K F)) := by
  have d := natEq (tau_succ (Γ := Γ) N (pairT K F))
  have key := U_increment_mul (Γ := Γ) N K F (S N N)
    ((congrAp2 (sumF hB) Prf.hyp0 Prf.hyp0).eqTrans (sum_zero _ _))
  have increment : Γ ⊢[PRAAx] inst2 AB N (pairT K F) ≐
      S N N * monus (S (K * succ N) F) (S (K * N) F) := by
    rw [inst2_AB]
    exact congrMul (.eqRefl _) (delta_paired N K F)
  ipra_lc 𝔞 (U (succ N) K F) * d - natEq key - natEq increment - natEq (tuB_at (succ N) K F)

theorem ab_step {N K F : PTm n} (ih : Γ ⊢[PRAAx] Ab N K F) : Γ ⊢[PRAAx] Ab (succ N) K F := by
  ipra_lc natEq (sum_succ' (Γ := Γ) tuB (succ N) (pairT K F)) +
    natEq (sum_succ' (Γ := Γ) AB N (pairT K F)) + natEq ih - natEq (divisor_log_succ N K F)

private abbrev divisorLogBody : PTm 2 :=
  S (var 0) (var 0) * U (var 0) (fstT (var 1)) (sndT (var 1))

private theorem divisorLogBody_at (k K F : PTm n) :
    Γ ⊢[PRAAx] inst2 divisorLogBody k (pairT K F) ≐ S k k * U k K F := by
  rw [show inst2 divisorLogBody k (pairT K F) =
    S k k * U k (fstT (pairT K F)) (sndT (pairT K F)) by simp [divisorLogBody, inst2]]
  exact congrMul (.eqRefl _) (U_paired k K F)

/-- The finite partial summation: `Σ_{n≤N} τ(n) u_n + A(N) = D(N) u_N`. -/
theorem abel_tau (N K F : PTm n) : Γ ⊢[PRAAx] Ab N K F := by
  have step := sum_congr_bounded (Γ := Γ) (shiftBody divisorLogBody)
    (addBody divisorLogBody (addBody AB (shiftBody tuB))) (pairT K F) (pairT K F) N (.allI (.impI (by
      rw [shift_pairT, inst2_shiftBody, inst2_addBody, inst2_addBody, inst2_shiftBody]
      exact (divisorLogBody_at _ _ _).eqTrans ((divisor_log_succ _ _ _).eqTrans
        (congrAdd (divisorLogBody_at _ _ _).eqSymm (.eqRefl _))))))
  have initial := (divisorLogBody_at (Γ := Γ) zero K F).eqTrans (mul_eq_zero_of_right (U_zero K F))
  have termZero := (tuB_at (Γ := Γ) zero K F).eqTrans (mul_eq_zero_of_right (U_zero K F))
  ipra_lc natEq (sum_shift_balance (Γ := Γ) divisorLogBody N (pairT K F)) -
    natEq step - natEq (sum_add (Γ := Γ) divisorLogBody (addBody AB (shiftBody tuB)) N (pairT K F)) -
    natEq (sum_add (Γ := Γ) AB (shiftBody tuB) N (pairT K F)) +
    natEq (sum_shift (Γ := Γ) tuB N (pairT K F)) + natEq termZero - natEq initial + natEq (divisorLogBody_at N K F)

end LeanProofs.IPRA.AnalyticNumberTheory.TauAbelIdentity
