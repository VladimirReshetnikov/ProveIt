import IPRADerivations.AnalyticNumberTheory.HarmonicSums.Elementary.HarmonicLogSquareSum

/-!
# Finite partial summation against the harmonic logarithm

For `a(0) = 0`, `abel_gen` relates the sum of `a(k) u_k` and the sum of
`A(k) (x_{k+1} − x_k)` to `A(N) u_N`, where `A(k) = Σ_{j≤k} a(j)`.
This identity applies to the divisor count and to the Chebyshev function.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.ChebyshevAbel

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Harmonic (S)
open LeanProofs.IPRA.AnalyticNumberTheory.HarmonicLogSquareSum (U U_paired delta_paired U_increment_mul)

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

section Abel

variable (a : PTm 2)

/-- `a(k, z) u_k`, `z = (K, F)`. -/
def auB : PTm 2 := a * monus (S (fstT (var 1) * var 0) (sndT (var 1))) (S (fstT (var 1)) (sndT (var 1)))

/-- `A(k) (x_{k+1} − x_k)`, `A(k) = Σ_{j≤k} a(j, z)`. -/
def adB : PTm 2 := ap2 (sumF a) (succ (var 0)) (var 1) *
  monus (S (fstT (var 1) * succ (var 0)) (sndT (var 1))) (S (fstT (var 1) * var 0) (sndT (var 1)))

theorem inst2_auB (k z : PTm n) : inst2 (auB a) k z =
    inst2 a k z * monus (S (fstT z * k) (sndT z)) (S (fstT z) (sndT z)) := by
  simp [inst2, auB]

theorem inst2_adB (k z : PTm n) : inst2 (adB a) k z =
    ap2 (sumF a) (succ k) z * monus (S (fstT z * succ k) (sndT z)) (S (fstT z * k) (sndT z)) := by
  simp [inst2, adB]

theorem auB_at (k K F : PTm n) :
    Γ ⊢[PRAAx] inst2 (auB a) k (pairT K F) ≐ inst2 a k (pairT K F) * U k K F := by
  rw [inst2_auB]
  exact congrMul (.eqRefl _) (U_paired k K F)

theorem adB_at (k K F : PTm n) :
    Γ ⊢[PRAAx] inst2 (adB a) k (pairT K F) ≐
      ap2 (sumF a) (succ k) (pairT K F) * monus (S (K * succ k) F) (S (K * k) F) := by
  rw [inst2_adB]
  exact congrMul (.eqRefl _) (delta_paired k K F)

/-- `Σ_{n≤N} a(n) u_n + Σ_{n<N} A(n)(x_{n+1} − x_n) = A(N) u_N`. -/
abbrev Ab (N K F : PTm n) : Fm PTm n :=
  ap2 (sumF (auB a)) (succ N) (pairT K F) + ap2 (sumF (adB a)) N (pairT K F) ≐
    ap2 (sumF a) (succ N) (pairT K F) * U N K F

theorem U_zero (K F : PTm n) : Γ ⊢[PRAAx] U zero K F ≐ zero :=
  HarmonicLogSquareSum.U_zero K F

theorem ab_zero (K F : PTm n) : Γ ⊢[PRAAx] Ab a zero K F := by
  have z := (sum_singleton (Γ := Γ) (auB a) (pairT K F)).eqTrans
    ((auB_at a zero K F).eqTrans (mul_eq_zero_of_right (U_zero K F)))
  exact (congrAdd z (sum_zero _ _)).eqTrans
    ((zero_add zero).eqTrans (mul_eq_zero_of_right (U_zero K F)).eqSymm)

theorem ab_step {N K F : PTm n} (h0 : Γ ⊢[PRAAx] inst2 a zero (pairT K F) ≐ zero) (ih : Γ ⊢[PRAAx] Ab a N K F) :
    Γ ⊢[PRAAx] Ab a (succ N) K F := by
  have d := natEq (sum_succ' (Γ := Γ) (adB a) N (pairT K F))
  have key := U_increment_mul (Γ := Γ) N K F (ap2 (sumF a) (succ N) (pairT K F)) (by
    have hN : ((N ≐ zero) :: Γ) ⊢[PRAAx] N ≐ zero := Prf.hyp0
    exact (congrAp2 _ (congrSucc hN) (.eqRefl _)).eqTrans ((sum_singleton a _).eqTrans h0.wk))
  ipra_lc natEq (sum_succ' (Γ := Γ) (auB a) (succ N) (pairT K F)) + natEq (auB_at (Γ := Γ) a (succ N) K F) + d +
    natEq (adB_at (Γ := Γ) a N K F) + natEq ih + natEq key -
    𝔞 (U (succ N) K F) * natEq (sum_succ' (Γ := Γ) a (succ N) (pairT K F))

/-- The finite partial summation for any `a` with `a(0) = 0`. -/
theorem abel_gen (N K F : PTm n) (h0 : Γ ⊢[PRAAx] inst2 a zero (pairT K F) ≐ zero) : Γ ⊢[PRAAx] Ab a N K F := by
  let P : Fm PTm (n + 1) := Ab a (var 0) (Syn.shift K) (Syn.shift F)
  have all : Γ ⊢[PRAAx] Fm.all P := by
    refine PRA.qfInd P trivial ?_ ?_
    · simpa [P] using ab_zero a K F
    · ipra_ind_simp [P, subst_ap2, subst_pairT, subst_repl_shift]
      have h0' : Γ.map Fm.shift ⊢[PRAAx] inst2 a zero (pairT (Syn.shift K) (Syn.shift F)) ≐ zero := by
        simpa [Fm.shift, Syn.shift, subst_inst2] using h0.shift
      exact ab_step a h0'.wk Prf.hyp0
  simpa [P] using all.allE N

end Abel

end LeanProofs.IPRA.AnalyticNumberTheory.ChebyshevAbel
