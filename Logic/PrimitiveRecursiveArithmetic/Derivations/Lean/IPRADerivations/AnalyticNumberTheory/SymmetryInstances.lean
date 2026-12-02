import IPRADerivations.AnalyticNumberTheory.MobiusSummatory
import IPRADerivations.AnalyticNumberTheory.TauAbelIdentity

/-!
# The three comparison inversions (`pnt_ipra_constructive_2026-11-14`, `sb:comparison-convolution`)

Packet: `analytic-number-theory/pnt_ipra_constructive_2026-11-14`, `selberg.tex`, proof of Lemma `sb:symmetry`:
"`𝒟τ = 2L * 𝟏`. With the finite parameter `c` … `μ * f = 2L − 2c𝟏 + 4c²ε`" for
`f = τ L − 2c τ + 4c²` (`sb:comparison-function`). Rather than proving linearity of the convolution, the summed
form `Σ_{d≤x} μ(d) B_f(x/d)` is assembled from three instances of the summed Möbius inversion
`MobiusSummatory.mobius_summatory` (`Σ_d μ(d) B_g(⌊x/d⌋) = Σ_{n≤x} g(n)`, `B_g(m) = Σ_{k≤m} (g * 𝟏)(k)`),
one for each of `g = L_w`, `g = 𝟏` and `g = ε`. This module evaluates the six finite sums those instances produce:

* `tau_bs`: `B_𝟏(m) = Σ_{k≤m} τ(k) = D(m)`;
* `conv_eps`, `eps_bs`: `(ε * 𝟏)(k) = 1` for `k ≥ 1`, hence `B_ε(m) = m`;
* `tw_bs`: `Σ_{k≤m} τ(k) L_w(k) = 2 B_{L_w}(m)` (`DivisorSwapP.tau_lw`, i.e. `𝒟τ = 2 L * 𝟏`);
* `sum_sg_one`: `Σ_{1≤n≤x} 𝟏(n) = x`; `sum_sg_eps`: `Σ_{1≤n≤x} ε(n) = 1` for `x ≥ 1`.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.SymmetryInstances

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Harmonic (S hB)
open LeanProofs.IPRA.AnalyticNumberTheory.Mobius (congrSg zero_mul_l congrEqb' one_inst)
open LeanProofs.IPRA.AnalyticNumberTheory.HarmonicChebyshev (wt)
open LeanProofs.IPRA.AnalyticNumberTheory.DirichletLeibniz (cvB conv cv_at DwB inst2_cvB)
open LeanProofs.IPRA.AnalyticNumberTheory.ConvSummatory (bS inst2_bS Bs)
open LeanProofs.IPRA.AnalyticNumberTheory.MobiusSummatory (gS inst2_gS)
open LeanProofs.IPRA.AnalyticNumberTheory.TauAbelIdentity (tau_sum)
open LeanProofs.IPRA.AnalyticNumberTheory.DivisorSwapP (tau_lw)
open LeanProofs.IPRA.AnalyticNumberTheory.WeightedMangoldt (Lw)
open LeanProofs.IPRA.AnalyticNumberTheory.SumPhi (sum_ones)
open LeanProofs.IPRA.Signum (sg sg_zero sg_succ)
export Euler (rem_one)

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Shifting a sum and the empty convolution -/

/-- `Σ_{k<m+1} b(k) = b(0) + Σ_{k<m} b(k + 1)`. -/
theorem bs_shift (b : PTm 2) (m y : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF b) (succ m) y ≐ inst2 b zero y + Bs b m y :=
  sum_shift b m y

/-- `(f * g)(0) = 0`. -/
theorem conv_zero (f g : PTm 2) (y : PTm n) : Γ ⊢[PRAAx] conv f g zero y ≐ zero :=
  (sum_succ' _ _ _).eqTrans ((congrAdd (sum_zero _ _) (cv_at _ _ _ _ _)).eqTrans
    ((congrAdd (.eqRefl _) (zero_mul_l (zero_mul_l sg_zero _) _)).eqTrans (add_zero _)))

theorem shift_one'' : Syn.shift (one : PTm n) = one := by simp [Syn.shift]

/-! ## `g = 𝟏`: the divisor count -/

/-- `B_𝟏(m) = Σ_{k≤m} τ(k) = D(m)`. -/
theorem tau_bs (m y : PTm n) : Γ ⊢[PRAAx] Bs (cvF one one) m y ≐ S m m := by
  have s := bs_shift (Γ := Γ) (cvF one one) m y
  rw [inst2_cvF] at s
  ipra_lc -natEq s + natEq (tau_sum m y) - natEq (conv_zero one one y)

/-! ## `g = ε` -/

/-- `ε(d) = [d = 1]`. -/
abbrev epsB : PTm 2 := eqb (var 0) one

theorem inst2_eps (k y : PTm n) : inst2 epsB k y = eqb k one := by simp [inst2]

/-- `[d ≥ 1][d ∣ x]`. -/
abbrev dvdB : PTm 2 := sg (var 0) * eqb (rem (var 1) (var 0)) zero

theorem inst2_dvdB (k x : PTm n) : inst2 dvdB k x = sg k * eqb (rem x k) zero := by simp [inst2]

theorem eps_pt (d a b : PTm n) :
    Γ ⊢[PRAAx] inst2 (cvB epsB one) d (pairT a b) ≐ inst2 (dB dvdB) d (pairT one a) := by
  rw [inst2_cvB, inst2_dB, inst2_eps, one_inst, inst2_dvdB]
  have e1 : Γ ⊢[PRAAx] eqb (fstT (pairT one a)) d ≐ eqb d one :=
    (congrEqb' (fst_pair _ _) (.eqRefl _)).eqTrans (eqb_comm' _ _)
  have e2 : Γ ⊢[PRAAx] eqb (rem (sndT (pairT one a)) d) zero ≐ eqb (rem a d) zero :=
    congrEqb' (congrAp2 remF (snd_pair _ _) (.eqRefl _)) (.eqRefl _)
  have e3 : Γ ⊢[PRAAx] eqb (rem (fstT (pairT a b)) d) zero ≐ eqb (rem a d) zero :=
    congrEqb' (congrAp2 remF (fst_pair _ _) (.eqRefl _)) (.eqRefl _)
  ipra_lc 𝔞 (sg d) * 𝔞 (eqb d one) * natEq e3 - 𝔞 (sg d) * 𝔞 (eqb d one) * natEq e2 -
    𝔞 (sg d) * 𝔞 (eqb (rem (sndT (pairT one a)) d) zero) * natEq e1

/-- The left convolution unit inserts a single equality indicator. -/
theorem cv_eps_at (F : PTm 2) (d N y : PTm n) :
    Γ ⊢[PRAAx] inst2 (cvB epsB F) d (pairT N y) ≐
      (sg d * eqb (rem N d) zero) * (eqb d one * inst2 F (quo N d) y) := by
  have h := cv_at (Γ := Γ) epsB F d N y
  rw [inst2_eps] at h
  exact h

/-- Only the term at one survives in the convolution with the left unit. -/
theorem eps_left_unit (F : PTm 2) {N : PTm n} (hN : Γ ⊢[PRAAx] le one N) (y : PTm n) :
    Γ ⊢[PRAAx] conv epsB F N y ≐ inst2 F N y := by
  have cut := MobiusBounds.sum_ext (Γ := Γ) (cvB epsB F) (B := one) (x := pairT N y)
    (fun Δ d hs hd => by
      rw [shift_pairT]
      rw [shift_one''] at hd
      exact (cv_eps_at _ _ _ _).eqTrans (mul_eq_zero_of_right (zero_mul_l (eqb_zero_of_gt hd) _)))
    (Order.succ_le_succ hN)
  have t₀ := (cv_eps_at (Γ := Γ) F zero N y).eqTrans (zero_mul_l (zero_mul_l sg_zero _) _)
  have t₁ : Γ ⊢[PRAAx] inst2 (cvB epsB F) one (pairT N y) ≐ inst2 F N y := by
    refine (cv_eps_at F one N y).eqTrans ?_
    exact (congrMul (congrMul (sg_succ _) (eqb_of_eq (rem_one N))) (congrMul (eqb_of_eq (.eqRefl one))
      (congrInst2 F (RSA.quo_one N) (.eqRefl y)))).eqTrans (by ipra_ring)
  exact cut.eqTrans ((sum_two_terms _ _).eqTrans ((congrAdd t₀ t₁).eqTrans (zero_add _)))

/-- `(ε * 𝟏)(j + 1) = 1`. -/
theorem conv_eps (j y : PTm n) : Γ ⊢[PRAAx] conv epsB one (succ j) y ≐ one :=
  (eps_left_unit one (Common.one_le_succ j) y).eqTrans (by rw [one_inst]; exact .eqRefl _)

/-- `B_ε(m) = Σ_{k≤m} (ε * 𝟏)(k) = m`. -/
theorem eps_bs (m y : PTm n) : Γ ⊢[PRAAx] Bs (cvF epsB one) m y ≐ m := by
  refine (sum_congr_bounded _ one _ y _ (.allI (.impI ?_))).eqTrans (sum_ones _ y)
  rw [inst2_bS, inst2_cvF, one_inst]
  exact conv_eps _ _

/-! ## `g = L_w`: `𝒟τ = 2 L_w * 𝟏` summed -/

/-- `τ(k + 1) L_w(k + 1)`. -/
abbrev twB : PTm 2 := conv one one (succ (var 0)) (var 1) * Lw wt (succ (var 0)) (var 1)

theorem inst2_twB (k y : PTm n) : inst2 twB k y = conv one one (succ k) y * Lw wt (succ k) y := by
  simp [inst2]

/-- `Σ_{k≤m} τ(k) L_w(k) = 2 B_{L_w}(m)`. -/
theorem tw_bs (m y : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF twB) m y ≐ two * Bs (cvF (DwB wt one) one) m y := by
  have s := sum_add2 (Γ := Γ) (bS (cvF (DwB wt one) one)) (bS (cvF (DwB wt one) one)) twB
    (K := m) (x := y) (x' := y) (z := y) (.allI (.impI (by
      rw [inst2_twB, inst2_bS, inst2_cvF]
      ipra_lc natEq (tau_lw (Γ := (lt (var 0) (Syn.shift m) :: Γ.map Fm.shift)) wt (y := Syn.shift y) (m := succ (var 0)) (Common.succ_pos _)))))
  ipra_lc natEq s

/-! ## The inverted sums for `g = 𝟏` and `g = ε` -/

/-- `Σ_{n<x+1} [n ≥ 1] = x`. -/
theorem sum_sg_one (x y : PTm n) : Γ ⊢[PRAAx] ap2 (sumF (gS one)) (succ x) y ≐ x := by
  have s := bs_shift (Γ := Γ) (gS one) x y
  rw [inst2_gS, one_inst] at s
  have t : Γ ⊢[PRAAx] Bs (gS one) x y ≐ x := by
    refine (sum_congr_bounded _ one _ y _ (.allI (.impI ?_))).eqTrans (sum_ones _ y)
    rw [inst2_bS, inst2_gS, one_inst, one_inst]
    exact (congrMul (sg_succ _) (.eqRefl _)).eqTrans (one_mul _)
  ipra_lc natEq s + natEq t + natEq (sg_zero)

/-- `[n ≥ 1]`, the delta body for `ε`. -/
abbrev sgB : PTm 2 := sg (var 0)

theorem inst2_sgB (k y : PTm n) : inst2 sgB k y = sg k := by simp [inst2]

/-- `Σ_{n<x+1} [n ≥ 1] ε(n) = 1` for `x ≥ 1`. -/
theorem sum_sg_eps {x : PTm n} (y : PTm n) (hx : Γ ⊢[PRAAx] le one x) :
    Γ ⊢[PRAAx] ap2 (sumF (gS epsB)) (succ x) y ≐ one := by
  have h1 : Γ ⊢[PRAAx] lt one (succ x) := Order.succ_le_succ hx
  have sd := sum_delta (Γ := Γ) sgB (x := y) h1
  rw [inst2_sgB] at sd
  refine (sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))).eqTrans (sd.eqTrans (sg_succ _))
  rw [inst2_gS, inst2_eps, inst2_dB, inst2_sgB, shift_pairT, shift_one'']
  ipra_lc -𝔞 (sg (var 0)) * natEq ((congrEqb' (fst_pair (Γ := (lt (var 0) (Syn.shift (succ x)) :: Γ.map Fm.shift)) one (Syn.shift y)) (.eqRefl (var 0))).eqTrans (eqb_comm' _ _))

end LeanProofs.IPRA.AnalyticNumberTheory.SymmetryInstances

export_ipra AnalyticNumberTheory.SymmetryInstances (bs_shift conv_zero epsB)
