import IPRADerivations.AnalyticNumberTheory.HarmonicSums.Elementary.HarmonicAbel
import IPRADerivations.AnalyticNumberTheory.PrimeNumberTheorem.Selberg.SymmetryBound

/-!
# Partial summation against the harmonic logarithm (`pnt_ipra_constructive_2026-11-14`, `sb:error-equation`)

Packet: `analytic-number-theory/pnt_ipra_constructive_2026-11-14`, `selberg.tex`, proof of Lemma `sb:error-equation`:
"Integrating the finite step function `ψ` gives `Σ_{n≤x} Λ(n) log n = ψ(x) log x − ∫_1^x ψ(t)/t dt`. The integral
is nonnegative and at most `4x` by (`sb:chebyshev-bound`)." With the harmonic logarithm `u_n = F λ_K(n)`,
`x_n = S(Kn)` and `F = L!`:

* `pw_exp_le`, `psi_k`, `lam_k`: `ψ(k) ≤ 4kF` and `Λ(k) ≤ 4xF` for `k ≤ x`, `K 2^{4x} ≤ L`;
* `dlt_k`, `i_pt`, `I_le`: `k (x_{k+1} − x_k) ≤ F`, hence the "integral" `I(N) = Σ_{k<N} ψ(k)(x_{k+1} − x_k) ≤ 4F²N`;
* `lw_u_lo`, `lw_u_hi`, `lam_bridge`: `Σ Λ L_w ≤ Σ Λ u ≤ Σ Λ L_w + 4F²` for `(x+1)⁴ ≤ K`.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.ChebyshevAbel

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Harmonic (S)
open LeanProofs.IPRA.AnalyticNumberTheory.HarmonicChebyshev (S_mono wt psi_le)
open LeanProofs.IPRA.AnalyticNumberTheory.WeightedMangoldt (Lam Lw)
open LeanProofs.IPRA.AnalyticNumberTheory.SymmetryPointwise (le_succ' quo_mul_le)
open LeanProofs.IPRA.AnalyticNumberTheory.FourthRootSum (Q4)
open LeanProofs.IPRA.AnalyticNumberTheory.ConvSummatory (bS inst2_bS Bs)
open LeanProofs.IPRA.AnalyticNumberTheory.ChebyshevBounds (two_pos')
open LeanProofs.IPRA.AnalyticNumberTheory.WeightBridge (lw_u_bounds shift_weight_bounds)
open LeanProofs.IPRA.Analysis.Products (fact)

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## `ψ(k) ≤ 4kF` and the integral -/

theorem lam0 (K F : PTm n) : Γ ⊢[PRAAx] inst2 (LamB wt) zero (pairT K F) ≐ zero := by
  rw [inst2_LamB]; exact lam_zero wt _

/-- `2^a ≤ 2^b` for `a ≤ b`. -/
theorem pw_exp_le {a b : PTm n} (h : Γ ⊢[PRAAx] le a b) : Γ ⊢[PRAAx] le (pw two a) (pw two b) :=
  pw_le_pw_exp (Common.one_le_succ one) h

private theorem shift_exp_cutoff {K x L : PTm n} (h : Γ ⊢[PRAAx] le (K * pw two (two * (two * x))) L) :
    Γ.map Fm.shift ⊢[PRAAx] le (Syn.shift K * pw two (two * (two * Syn.shift x))) (Syn.shift L) := by
  simpa [Syn.shift] using Order.shift_le h

section Cheb
variable {x K L : PTm n} (hK : Γ ⊢[PRAAx] le one K) (hP : Γ ⊢[PRAAx] le (K * pw two (two * (two * x))) L)
include hK hP

/-- `ψ(k) ≤ 4kF` for `k ≤ x`. -/
theorem psi_k {k : PTm n} (hkx : Γ ⊢[PRAAx] le k x) :
    Γ ⊢[PRAAx] le (Psi wt k (pairT K (fact L))) (two * (two * k) * fact L) :=
  psi_le hK (le_trans (le_scale K (pw_exp_le (le_scale two (le_scale two hkx)))) hP)

/-- `Λ(k) ≤ 4xF` for `k ≤ x`. -/
theorem lam_k {k : PTm n} (hkx : Γ ⊢[PRAAx] le k x) :
    Γ ⊢[PRAAx] le (Lam wt k (pairT K (fact L))) (two * (two * x) * fact L) := by
  have h := sum_term_le (Γ := Γ) (LamB wt) (x := pairT K (fact L)) (le_refl (succ k))
  rw [inst2_LamB] at h
  exact le_trans h (le_trans (psi_k hK hP hkx) (mul_le_mul_right (fact L) (le_scale two (le_scale two hkx))))

omit hP in
/-- `k (x_{k+1} − x_k) ≤ F`. -/
theorem dlt_k (k F : PTm n) : Γ ⊢[PRAAx] le (k * monus (S (K * succ k) F) (S (K * k) F)) F :=
  HarmonicLogSum.increment_upper k F (pos_of_lt_zero hK)

/-- `ψ(k)(x_{k+1} − x_k) ≤ 4F²`. -/
theorem i_pt {k : PTm n} (hkx : Γ ⊢[PRAAx] le k x) :
    Γ ⊢[PRAAx] le (inst2 (adB (LamB wt)) k (pairT K (fact L))) (two * (two * (fact L * fact L))) := by
  refine le_congr (adB_at _ _ _ _).eqSymm (.eqRefl _) ?_
  have p := mul_le_mul_right (monus (S (K * succ k) (fact L)) (S (K * k) (fact L))) (psi_k hK hP hkx)
  have q := le_scale (two * (two * fact L)) (dlt_k hK k (fact L))
  ipra_le sl p + sl q

/-- `I(N) = Σ_{k<N} ψ(k)(x_{k+1} − x_k) ≤ 4F² N` for `N ≤ x`. -/
theorem I_le {N : PTm n} (hNx : Γ ⊢[PRAAx] le N x) :
    Γ ⊢[PRAAx] le (ap2 (sumF (adB (LamB wt))) N (pairT K (fact L))) (N * (two * (two * (fact L * fact L)))) := by
  refine sum_le_const _ (.allI (.impI ?_))
  rw [shift_pairT, shift_fact', show Syn.shift (two * (two * (fact L * fact L)) : PTm n) =
    two * (two * (fact (Syn.shift L) * fact (Syn.shift L))) by simp [Syn.shift]]
  exact i_pt (Order.shift_one_le hK).wk (shift_exp_cutoff hP).wk
    (le_trans (le_of_lt Prf.hyp0) (Order.shift_le hNx).wk)

end Cheb

/-! ## `Σ Λ L_w` against `Σ Λ u` -/

/-- `Λ_w(k) L_w(k)`. -/
abbrev lwB : PTm 2 := LamB wt * Lw wt (var 0) (var 1)

theorem inst2_lwB (k y : PTm n) : inst2 lwB k y = Lam wt k y * Lw wt k y := by simp [inst2]

theorem lw0 (y : PTm n) : Γ ⊢[PRAAx] inst2 lwB zero y ≐ zero := by
  rw [inst2_lwB]; exact zero_mul_l (lam_zero wt _) _

/-- Remove the vanishing index-zero term from the sum through `x`. -/
theorem sum_drop_zero (b : PTm 2) (x z : PTm n) (hz : Γ ⊢[PRAAx] inst2 b zero z ≐ zero) :
    Γ ⊢[PRAAx] ap2 (sumF b) (succ x) z ≐ Bs b x z :=
  (bs_shift b x z).eqTrans ((congrAdd hz (.eqRefl _)).eqTrans (zero_add _))

private theorem log_sums (x K F : PTm n) :
    Γ ⊢[PRAAx] (ap2 (sumF lwB) (succ x) (pairT K F) ≐ Bs lwB x (pairT K F)) ⋏
      (ap2 (sumF (auB (LamB wt))) (succ x) (pairT K F) ≐ Bs (auB (LamB wt)) x (pairT K F)) :=
  .andI (sum_drop_zero lwB x _ (lw0 _))
    (sum_drop_zero (auB (LamB wt)) x _ ((auB_at _ zero K F).eqTrans (mul_eq_zero_of_left (lam0 K F))))

private theorem log_term_bounds {k K L : PTm n} (hK : Γ ⊢[PRAAx] le one K) (hkL : Γ ⊢[PRAAx] le (K * succ k) L) :
    Γ ⊢[PRAAx]
      le (inst2 lwB (succ k) (pairT K (fact L))) (inst2 (auB (LamB wt)) (succ k) (pairT K (fact L))) ⋏
      le (inst2 (auB (LamB wt)) (succ k) (pairT K (fact L)))
        (inst2 lwB (succ k) (pairT K (fact L)) +
          Lam wt (succ k) (pairT K (fact L)) * (succ k * quo (fact L) K)) := by
  rw [inst2_lwB]
  have e := auB_at (Γ := Γ) (LamB wt) (succ k) K (fact L)
  rw [inst2_LamB] at e
  have bounds := lw_u_bounds (Common.one_le_succ k) hK hkL
  refine .andI (le_congr (.eqRefl _) e.eqSymm (le_scale _ bounds.andE₁)) ?_
  refine le_congr e.eqSymm (.eqRefl _) ?_
  exact le_congr (.eqRefl _) (by ipra_ring) (le_scale (Lam wt (succ k) (pairT K (fact L))) bounds.andE₂)

/-- `Σ_{n≤x} Λ(n) L_w(n) ≤ Σ_{n≤x} Λ(n) u_n` for `K ≥ 1`, `Kx ≤ L`. -/
theorem lw_u_lo {x K L : PTm n} (hK : Γ ⊢[PRAAx] le one K) (hKx : Γ ⊢[PRAAx] le (K * x) L) :
    Γ ⊢[PRAAx] le (ap2 (sumF lwB) (succ x) (pairT K (fact L)))
      (ap2 (sumF (auB (LamB wt))) (succ x) (pairT K (fact L))) := by
  have e := log_sums (Γ := Γ) x K (fact L)
  refine le_congr e.andE₁.eqSymm e.andE₂.eqSymm (sum_le_params _ _ _ _ x (.allI (.impI ?_)))
  simp only [shift_pairT, shift_fact', inst2_bS]
  have bounds := shift_weight_bounds hK hKx
  exact (log_term_bounds bounds.andE₁.wk (le_trans (le_scale _ Prf.hyp0) bounds.andE₂.wk)).andE₁

/-- `Σ_{n≤x} Λ(n) u_n ≤ Σ_{n≤x} Λ(n) L_w(n) + x · 4xF · x ⌊F/K⌋`. -/
theorem lw_u_hi {x K L : PTm n} (hK : Γ ⊢[PRAAx] le one K) (hP : Γ ⊢[PRAAx] le (K * pw two (two * (two * x))) L)
    (hKx : Γ ⊢[PRAAx] le (K * x) L) :
    Γ ⊢[PRAAx] le (ap2 (sumF (auB (LamB wt))) (succ x) (pairT K (fact L)))
      (ap2 (sumF lwB) (succ x) (pairT K (fact L)) + x * (two * (two * x) * fact L * (x * quo (fact L) K))) := by
  have e := log_sums (Γ := Γ) x K (fact L)
  refine le_congr e.andE₂.eqSymm (congrAdd e.andE₁.eqSymm (.eqRefl _)) (sum_le_add_const _ _ (.allI (.impI ?_)))
  rw [shift_pairT, shift_fact', inst2_bS, inst2_bS,
    show Syn.shift (two * (two * x) * fact L * (x * quo (fact L) K)) =
      two * (two * Syn.shift x) * fact (Syn.shift L) * (Syn.shift x * quo (fact (Syn.shift L)) (Syn.shift K)) by
      simp [Syn.shift]]
  let C := lt (var 0) (Syn.shift x) :: Γ.map Fm.shift
  have hv : C ⊢[PRAAx] le (succ (var 0)) (Syn.shift x) := Prf.hyp0
  have mesh := shift_weight_bounds hK hKx
  have pt := (log_term_bounds mesh.andE₁.wk (le_trans (le_scale _ hv) mesh.andE₂.wk)).andE₂
  have err := le_mul2 (lam_k mesh.andE₁.wk (shift_exp_cutoff hP).wk hv)
    (mul_le_mul_right (quo (fact (Syn.shift L)) (Syn.shift K)) hv)
  ipra_le sl pt + sl err

/-- `x³ ≤ (x+1)⁴`. -/
theorem cube_le_Q4' (x : PTm n) : Γ ⊢[PRAAx] le (x * (x * x)) (Q4 x) := by
  have hx := le_succ_self (Γ := Γ) x
  exact le_trans (le_mul2 hx (le_mul2 hx hx)) (SymmetryPointwise.cube_le_Q4 x)

/-- Any multiplier bounded by the positive denominator preserves the quotient bound. -/
theorem scaled_quotient_le {a K F : PTm n} (hK : Γ ⊢[PRAAx] le one K) (ha : Γ ⊢[PRAAx] le a K) :
    Γ ⊢[PRAAx] le (a * quo F K) F :=
  le_trans (mul_le_mul_right _ ha) (le_congr (mul_comm _ _) (.eqRefl _) (quo_mul_le (pos_of_lt_zero hK)))

/-- `Σ Λ L_w ≤ Σ Λ u ≤ Σ Λ L_w + 4F²` for `K ≥ 1`, `(x+1)⁴ ≤ K`, `K 2^{4x} ≤ L`, `Kx ≤ L`. -/
theorem lam_bridge {x K L : PTm n} (hK : Γ ⊢[PRAAx] le one K) (hx4 : Γ ⊢[PRAAx] le (Q4 x) K)
    (hP : Γ ⊢[PRAAx] le (K * pw two (two * (two * x))) L) (hKx : Γ ⊢[PRAAx] le (K * x) L) :
    Γ ⊢[PRAAx] le (ap2 (sumF lwB) (succ x) (pairT K (fact L)))
        (ap2 (sumF (auB (LamB wt))) (succ x) (pairT K (fact L))) ⋏
      le (ap2 (sumF (auB (LamB wt))) (succ x) (pairT K (fact L)))
        (ap2 (sumF lwB) (succ x) (pairT K (fact L)) + two * (two * (fact L * fact L))) := by
  refine .andI (lw_u_lo hK hKx) ?_
  have h := lw_u_hi hK hP hKx
  have q := scaled_quotient_le (F := fact L) hK (le_trans (cube_le_Q4' x) hx4)
  ipra_le sl h + 𝔞 (two * (two * fact L)) * sl q

end LeanProofs.IPRA.AnalyticNumberTheory.ChebyshevAbel

export_ipra AnalyticNumberTheory.ChebyshevAbel (psi_k pw_exp_le)
