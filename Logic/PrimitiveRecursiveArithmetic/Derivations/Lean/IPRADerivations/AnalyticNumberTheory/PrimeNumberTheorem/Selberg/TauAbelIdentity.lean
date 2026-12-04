import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Convolution.DivisorSwapP
import IPRADerivations.AnalyticNumberTheory.PrimeNumberTheorem.Selberg.TauLogAbel
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Convolution.ConvSummatory
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.Elementary.HarmonicAbel

/-!
# The divisor count and the Abel identity for `T(y)` (`pnt_ipra_constructive_2026-11-14`, `sb:divisor-approx`)

Packet: `analytic-number-theory/pnt_ipra_constructive_2026-11-14`, `selberg.tex`, proof of Lemma `sb:divisor-approx`:
"`D(y) = Σ_{n≤y} τ(n)`" and "for `T(y) = Σ_{n≤y} τ(n) log n`, finite partial summation gives
`T(y) = D(y) log y − ∫_1^y D(t)/t dt`". With `τ = 𝟏 * 𝟏` (`DirichletLeibniz.conv one one`), the harmonic logarithm
`u_n = F λ_K(n)` and the Abel sum `A(N) = Σ_{n<N} D(n)(x_{n+1} − x_n)` of `TauLogAbel` (`x_n = S(Kn)`):

* `tau_sum`: `Σ_{n≤N} τ(n) = D(N) = S(N, N)` (`ConvSummatory.conv_summatory` with `a = b = 𝟏`);
* `tau_succ`: `D(N + 1) = D(N) + τ(N + 1)`;
* `abel_tau`: `Σ_{n≤N} τ(n) u_n + A(N) = D(N) u_N` — finite partial summation specialized to `τ`.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.TauAbelIdentity

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Harmonic (S hB inst2_h)
open LeanProofs.IPRA.AnalyticNumberTheory.HarmonicLogSquareSum (U U_paired)
open LeanProofs.IPRA.AnalyticNumberTheory.TauLogAbel (AB As inst2_AB)
open LeanProofs.IPRA.AnalyticNumberTheory.DirichletLeibniz (cvB conv)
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

private theorem tau_zero (K F : PTm n) : Γ ⊢[PRAAx] inst2 (cvF one one) zero (pairT K F) ≐ zero :=
  (sum_singleton _ _).eqSymm.eqTrans ((tau_sum zero _).eqTrans (sum_zero hB zero))

private theorem ab_specialize (N K F : PTm n) :
    (Γ ⊢[PRAAx] ChebyshevAbel.Ab (cvF one one) N K F) ↔ (Γ ⊢[PRAAx] Ab N K F) := by
  have hs := sum_congr_bounded (Γ := Γ) (ChebyshevAbel.adB (cvF one one)) AB
    (pairT K F) (pairT K F) N (.allI (.impI (by
      rw [shift_pairT, ChebyshevAbel.inst2_adB, inst2_AB]
      exact congrMul (tau_sum _ _) (.eqRefl _))))
  have hl := congrAdd (.eqRefl (ap2 (sumF tuB) (succ N) (pairT K F))) hs
  have hr := congrMul (tau_sum (Γ := Γ) N (pairT K F)) (.eqRefl (U N K F))
  exact ⟨fun h => hl.eqSymm.eqTrans (h.eqTrans hr), fun h => hl.eqTrans (h.eqTrans hr.eqSymm)⟩

theorem ab_zero (K F : PTm n) : Γ ⊢[PRAAx] Ab zero K F :=
  (ab_specialize zero K F).mp (ChebyshevAbel.ab_zero _ K F)

theorem ab_step {N K F : PTm n} (ih : Γ ⊢[PRAAx] Ab N K F) : Γ ⊢[PRAAx] Ab (succ N) K F :=
  (ab_specialize (succ N) K F).mp (ChebyshevAbel.ab_step _ (tau_zero K F) ((ab_specialize N K F).mpr ih))

/-- The finite partial summation: `Σ_{n≤N} τ(n) u_n + A(N) = D(N) u_N`. -/
theorem abel_tau (N K F : PTm n) : Γ ⊢[PRAAx] Ab N K F :=
  (ab_specialize N K F).mp (ChebyshevAbel.abel_gen _ N K F (tau_zero K F))

end LeanProofs.IPRA.AnalyticNumberTheory.TauAbelIdentity
