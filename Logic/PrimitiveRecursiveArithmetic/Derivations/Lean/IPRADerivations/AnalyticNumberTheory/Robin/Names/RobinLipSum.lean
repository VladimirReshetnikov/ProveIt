import IPRADerivations.AnalyticNumberTheory.Robin.Names.RobinLipLog

/-!
# The finitary artanh addition theorem for `LogI` (`robin_ipra_research_2026-11-19`, §"Explicit interval arithmetic")

Packet: `analytic-number-theory/robin_ipra_research_2026-11-19`, `paper/report.tex`. Item (1b) of the open list: logarithm
names of *different* arguments are additive up to an explicit error. For `x = a/b ≥ 1`, `c = c₁/c₂ ≥ 1`
(`c₁ = c₂ + k`) and every precision `K`, with `lo(·, K)` the lower name of `RobinLogInterval`:

* `lo_sub_up`:  `lo(xc, K) ≤ lo(x, K) + lo(c, K) + (c − 1)/9^K`;
* `lo_sub_low`: `lo(x, K) + lo(c, K) ≤ lo(xc, K) + (c − 1)/9^K`.

There is no "true logarithm" in iPRA. The proof is a finite Riemann-sum comparison. Partition `[1, c]` by
`t_i = u_i/(N c₂)`, `u_i = N c₂ + i k` (`i ≤ N`), and compare the steps `x t_i → x t_{i+1}` and `t_i → t_{i+1}`, which
have the same ratio. The two-sided Lipschitz bounds of `RobinLipLog` give, per step, an excess of at most
`k/u_i − k/u_{i+1} + k/(u_i 9^K)`. The invariant `RF` telescopes this, and `rs_all` proves it by induction on `i`.
At `i = N` it reads `lo(xc) ≤ lo(x) + lo(c) + (c − 1)/N + (c − 1)/9^K` (`conv`, after `lo_val`: names depend only on the
rational value). The term `(c − 1)/N` is removed by one explicit choice `N = E + 1` (`lim_le`), because the order of
rationals is decidable. Every quantity is a primitive-recursive term, and no search is unbounded.

The binary-exponent carry `e(xc) ∈ {e(x) + e(c), e(x) + e(c) + 1}` is absorbed by the Lipschitz bounds, which cross at
most one binade per step.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.RobinLipSum

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.RobinGamma (Lv Pv)
open LeanProofs.IPRA.AnalyticNumberTheory.RobinLogName (Nz Dz Lz Dz_pos)
open LeanProofs.IPRA.AnalyticNumberTheory.RobinLipName (Rv)
open LeanProofs.IPRA.AnalyticNumberTheory.RobinLipLog (lo_lip_up lo_lip_low mul1)
open LeanProofs.IPRA.AnalyticNumberTheory.RobinLogInterval
  (eb eb_spec eb_eq Bt dt st c3 loN loD lo_mono loD_pos)
open LeanProofs.IPRA.AnalyticNumberTheory.PNTStageStep (pos_of_one_le)
open LeanProofs.IPRA.Combinatorics.Binomial (pos_mul)
export BlockTests (one_le_mul)

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Names depend only on the rational value -/

theorem le_of_eq' {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) : Γ ⊢[PRAAx] le a b := le_congr (.eqRefl _) h (le_refl _)

theorem lo_val {a b a' b' : PTm n} (hb : Γ ⊢[PRAAx] le one b) (hab : Γ ⊢[PRAAx] le b a)
    (hb' : Γ ⊢[PRAAx] le one b') (hab' : Γ ⊢[PRAAx] le b' a') (he : Γ ⊢[PRAAx] a * b' ≐ a' * b) (K : PTm n) :
    Γ ⊢[PRAAx] loN a b K * loD a' b' K ≐ loN a' b' K * loD a b K :=
  le_antisymm (lo_mono hb hab hb' hab' (le_of_eq' he) K) (lo_mono hb' hab' hb hab (le_of_eq' he.eqSymm) K)

/-- `lo(1, K) = 0`. -/
theorem lo_one {x : PTm n} (hx : Γ ⊢[PRAAx] le one x) (K : PTm n) : Γ ⊢[PRAAx] loN x x K ≐ zero := by
  have atZero := (congrMul (.eqRefl x) (pw_zero (Γ := Γ) two)).eqTrans (Common.mul_one_right x)
  have atOne := (congrMul (.eqRefl x) (pw_one (Γ := Γ) two)).eqTrans
    ((mul_comm x two).eqTrans ((succ_mul one x).eqTrans (congrAdd (one_mul x) (.eqRefl x))))
  have h1 := le_congr atZero.eqSymm (.eqRefl _) (le_refl x)
  have h2 : Γ ⊢[PRAAx] lt x (x * pw two (succ zero)) :=
    le_congr ((add_succ x zero).eqTrans (congrSucc (add_zero x))) atOne.eqSymm
      (add_le_add_left x hx)
  have e0 := eb_eq hx (le_refl x) h1 h2
  have hBt : Γ ⊢[PRAAx] Bt x x ≐ x :=
    (congrMul (.eqRefl x) (congrAp2 powF e0 (.eqRefl _))).eqTrans atZero
  have hdt := (congrMonus (.eqRefl x) hBt).eqTrans (monus_self x)
  have hN : Γ ⊢[PRAAx] Nz K (dt x x) (st x x) ≐ zero :=
    (congrAp2 _ (.eqRefl _) (congrPairT hdt (.eqRefl _))).eqTrans (Nz_p0 K _)
  exact (congrAdd (mul_eq_zero_of_left (mul_eq_zero_of_left e0)) (mul_eq_zero_of_left hN)).eqTrans (zero_add _)

/-- A name of value `1` has numerator `0`. -/
theorem lo_zero_at {x y : PTm n} (hy : Γ ⊢[PRAAx] le one y) (he : Γ ⊢[PRAAx] x ≐ y) (K : PTm n) :
    Γ ⊢[PRAAx] loN x y K ≐ zero := by
  have hyx := le_congr (.eqRefl _) he.eqSymm (le_refl _)
  have value := lo_val hy hyx (le_refl one) (le_refl one)
    ((Common.mul_one_right x).eqTrans (he.eqTrans (one_mul y).eqSymm)) K
  have zeroValue := value.eqTrans (mul_eq_zero_of_left (lo_one (le_refl one) K))
  exact mul_eq_cancel_at (loD_pos (le_refl one) (le_refl one) K)
    ((mul_comm _ _).eqTrans (zeroValue.eqTrans (mul_zero _).eqSymm))

/-! ## The telescoping invariant -/

abbrev uI (U k i : PTm n) : PTm n := U + i * k

/-- `X_i + Y_0 + k/u_i ≤ X_0 + Y_i + k/U + i k/(U 9^K)` with `X_i = lo(α u_i/β)`, `Y_i = lo(γ u_i/δ)`, cleared. -/
abbrev RF (i α β γ δ U k K : PTm n) : Fm PTm n :=
  le (loN (α * uI U k i) β K * loD (γ * uI U k i) δ K * loD (α * uI U k zero) β K * loD (γ * uI U k zero) δ K *
        uI U k i * U * Rv K c3 +
      loN (γ * uI U k zero) δ K * loD (α * uI U k i) β K * loD (γ * uI U k i) δ K * loD (α * uI U k zero) β K *
        uI U k i * U * Rv K c3 +
      k * loD (α * uI U k i) β K * loD (γ * uI U k i) δ K * loD (α * uI U k zero) β K * loD (γ * uI U k zero) δ K *
        U * Rv K c3)
    (loN (α * uI U k zero) β K * loD (α * uI U k i) β K * loD (γ * uI U k i) δ K * loD (γ * uI U k zero) δ K *
        uI U k i * U * Rv K c3 +
      loN (γ * uI U k i) δ K * loD (α * uI U k i) β K * loD (α * uI U k zero) β K * loD (γ * uI U k zero) δ K *
        uI U k i * U * Rv K c3 +
      k * loD (α * uI U k i) β K * loD (γ * uI U k i) δ K * loD (α * uI U k zero) β K * loD (γ * uI U k zero) δ K *
        uI U k i * Rv K c3 +
      i * k * loD (α * uI U k i) β K * loD (γ * uI U k i) δ K * loD (α * uI U k zero) β K * loD (γ * uI U k zero) δ K *
        uI U k i)

/-- The step of the invariant, as cleared-fraction algebra. -/
theorem rs_alg {Xn Xd Xn1 Xd1 Yn Yd Yn1 Yd1 Xn0 Xd0 Yn0 Yd0 U k i α β γ δ G : PTm n}
    (hM : Γ ⊢[PRAAx] Xd * Yd * (U + i * k) * α * β * (γ * γ) * (δ * δ) ≐
      succ (pred (Xd * Yd * (U + i * k) * α * β * (γ * γ) * (δ * δ))))
    (inv : Γ ⊢[PRAAx] le (Xn * Yd * Xd0 * Yd0 * (U + i * k) * U * G + Yn0 * Xd * Yd * Xd0 * (U + i * k) * U * G +
        k * Xd * Yd * Xd0 * Yd0 * U * G)
      (Xn0 * Xd * Yd * Yd0 * (U + i * k) * U * G + Yn * Xd * Xd0 * Yd0 * (U + i * k) * U * G +
        k * Xd * Yd * Xd0 * Yd0 * (U + i * k) * G + i * k * Xd * Yd * Xd0 * Yd0 * (U + i * k)))
    (tu : Γ ⊢[PRAAx] le (Xn1 * Xd * ((α * (U + i * k)) * β))
      (Xn * Xd1 * ((α * (U + i * k)) * β) + α * k * β * Xd * Xd1))
    (tl : Γ ⊢[PRAAx] le (Yn * Yd1 * ((γ * (U + succ i * k) * δ) * (γ * (U + i * k) * δ * G)) +
        γ * k * δ * Yd * Yd1 * (γ * (U + i * k) * δ * G))
      (Yn1 * Yd * ((γ * (U + succ i * k) * δ) * (γ * (U + i * k) * δ * G)) +
        γ * k * δ * Yd * Yd1 * (γ * (U + succ i * k) * δ))) :
    Γ ⊢[PRAAx] le (Xn1 * Yd1 * Xd0 * Yd0 * (U + succ i * k) * U * G + Yn0 * Xd1 * Yd1 * Xd0 * (U + succ i * k) * U * G +
        k * Xd1 * Yd1 * Xd0 * Yd0 * U * G)
      (Xn0 * Xd1 * Yd1 * Yd0 * (U + succ i * k) * U * G + Yn1 * Xd1 * Xd0 * Yd0 * (U + succ i * k) * U * G +
        k * Xd1 * Yd1 * Xd0 * Yd0 * (U + succ i * k) * G + succ i * k * Xd1 * Yd1 * Xd0 * Yd0 * (U + succ i * k)) := by
  have c : Γ ⊢[PRAAx] le (Xd * Yd * (U + i * k) * α * β * (γ * γ) * (δ * δ) *
        (Xn1 * Yd1 * Xd0 * Yd0 * (U + succ i * k) * U * G + Yn0 * Xd1 * Yd1 * Xd0 * (U + succ i * k) * U * G +
          k * Xd1 * Yd1 * Xd0 * Yd0 * U * G))
      (Xd * Yd * (U + i * k) * α * β * (γ * γ) * (δ * δ) *
        (Xn0 * Xd1 * Yd1 * Yd0 * (U + succ i * k) * U * G + Yn1 * Xd1 * Xd0 * Yd0 * (U + succ i * k) * U * G +
          k * Xd1 * Yd1 * Xd0 * Yd0 * (U + succ i * k) * G + succ i * k * Xd1 * Yd1 * Xd0 * Yd0 * (U + succ i * k))) := by
    ipra_le 𝔞 (Xd1 * Yd1 * (U + succ i * k) * α * β * (γ * γ) * (δ * δ)) * sl inv +
      𝔞 (Yd * Yd1 * Xd0 * Yd0 * (U + succ i * k) * U * G * (γ * γ) * (δ * δ)) * sl tu +
      𝔞 (Xd * Xd1 * Xd0 * Yd0 * U * α * β) * sl tl +
      𝔞 (Xd * Yd * α * β * (γ * γ) * (δ * δ) * Xd1 * Yd1 * Xd0 * Yd0 * (U + succ i * k) * k * k * i)
  exact mul_le_cancel_at hM c

theorem le_shift {a b : PTm n} (h : Γ ⊢[PRAAx] le a b) : (Γ.map Fm.shift) ⊢[PRAAx] le (Syn.shift a) (Syn.shift b) :=
  LeanProofs.IPRA.Order.shift_le h

alias le_shift_one := WeightedSplit.shiftK

theorem le_shift_mul {a b c : PTm n} (h : Γ ⊢[PRAAx] le a (b * c)) :
    (Γ.map Fm.shift) ⊢[PRAAx] le (Syn.shift a) (Syn.shift b * Syn.shift c) := by
  have b := h.shift
  simp only [Fm.shift, subst_le, PTm.subst_mul] at b
  exact b

/-- One step of the invariant from the two Lipschitz bounds. -/
theorem rs_step {i α β γ δ U k K : PTm n} (hα : Γ ⊢[PRAAx] le one α) (hγ : Γ ⊢[PRAAx] le one γ)
    (hβ : Γ ⊢[PRAAx] le one β) (hαβ : Γ ⊢[PRAAx] le β (α * U)) (hδ : Γ ⊢[PRAAx] le one δ)
    (hγδ : Γ ⊢[PRAAx] le δ (γ * U)) (hU : Γ ⊢[PRAAx] le one U) (hk : Γ ⊢[PRAAx] le k U)
    (ih : Γ ⊢[PRAAx] RF i α β γ δ U k K) : Γ ⊢[PRAAx] RF (succ i) α β γ δ U k K := by
  have meshLower (j : PTm n) : Γ ⊢[PRAAx] le U (uI U k j) := le_add_right _ _
  have atMesh {a b : PTm n} (h : Γ ⊢[PRAAx] le b (a * U)) (j : PTm n) :
      Γ ⊢[PRAAx] le b (a * uI U k j) :=
    le_trans h (mul_le_mul_left a (meshLower j))
  have advance : Γ ⊢[PRAAx] uI U k (succ i) ≐ uI U k i + k :=
    (congrAdd (.eqRefl _) (succ_mul _ _)).eqTrans (add_assoc _ _ _).eqSymm
  have step (a b : PTm n) :
      (Γ ⊢[PRAAx] a * uI U k (succ i) * b ≐ a * uI U k i * b + a * k * b) ∧
      (Γ ⊢[PRAAx] le (a * uI U k (succ i) * b) (two * (a * uI U k i * b))) := by
    have split := (congrMul ((congrMul (.eqRefl a) advance).eqTrans (mul_add _ _ _)) (.eqRefl b)).eqTrans
      (add_mul _ _ _)
    have small := mul_le_mul_right b (mul_le_mul_left a (le_trans hk (meshLower i)))
    have twice := (succ_mul (Γ := Γ) one (a * uI U k i * b)).eqTrans (congrAdd (one_mul _) (.eqRefl _))
    exact ⟨split, le_congr split.eqSymm twice.eqSymm (add_le_add_left _ small)⟩
  have hβu := atMesh hαβ i
  have hδu := atMesh hγδ i
  obtain ⟨hDX, h2X⟩ := step α β
  obtain ⟨hDY, h2Y⟩ := step γ δ
  have tu := lo_lip_up hβ hβu hβ (atMesh hαβ (succ i)) hDX h2X K
  have tl := lo_lip_low hδ hδu hδ (atMesh hγδ (succ i)) hDY h2Y K
  have product := pos_mul (loD_pos hβ hβu K) (loD_pos hδ hδu K)
  have other := pos_mul (pos_of_one_le hγ) (pos_of_one_le hγ)
  have denominator := pos_mul (pos_of_one_le hδ) (pos_of_one_le hδ)
  have hp := pos_of_one_le (le_trans hU (meshLower i))
  have scale := pos_mul (pos_mul (pos_mul product hp) (pos_of_one_le hα)) (pos_of_one_le hβ)
  exact rs_alg (pos_mul (pos_mul scale other) denominator) ih tu tl

theorem rs_zero (α β γ δ U k K : PTm n) : Γ ⊢[PRAAx] RF zero α β γ δ U k K := by
  ipra_le 0

/-- The invariant holds for every `i`. -/
theorem rs_all {α β γ δ U k K : PTm n} (hα : Γ ⊢[PRAAx] le one α) (hγ : Γ ⊢[PRAAx] le one γ)
    (hβ : Γ ⊢[PRAAx] le one β) (hαβ : Γ ⊢[PRAAx] le β (α * U)) (hδ : Γ ⊢[PRAAx] le one δ)
    (hγδ : Γ ⊢[PRAAx] le δ (γ * U)) (hU : Γ ⊢[PRAAx] le one U) (hk : Γ ⊢[PRAAx] le k U) (N : PTm n) :
    Γ ⊢[PRAAx] RF N α β γ δ U k K := by
  have hall : Γ ⊢[PRAAx] Fm.all (RF (var 0) (Syn.shift α) (Syn.shift β) (Syn.shift γ) (Syn.shift δ) (Syn.shift U)
      (Syn.shift k) (Syn.shift K)) := by
    ipra_qfind (le_QF _ _) [subst_le, subst_ap2, subst_pairT]
    · exact rs_zero α β γ δ U k K
    · exact rs_step (le_shift_one hα).wk (le_shift_one hγ).wk (le_shift_one hβ).wk (le_shift_mul hαβ).wk
        (le_shift_one hδ).wk (le_shift_mul hγδ).wk (le_shift_one hU).wk (le_shift hk).wk Prf.hyp0
  have r := Prf.allE N hall
  simp only [subst_le, subst_ap2, subst_pairT, PTm.subst_add, PTm.subst_mul, LeanProofs.IPRA.PTm.subst_monus,
    ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] at r
  exact r

/-! ## From the invariant at `i = N` to the four values, and `N → ∞` -/

theorem conv {Xn Xd Yn Yd Xn0 Xd0 Yn0 Yd0 u U G k N Pn Pd Qn Qd Rn Rd Sn Sd : PTm n}
    (hM : Γ ⊢[PRAAx] Xd * Yd * Xd0 * Yd0 * u ≐ succ (pred (Xd * Yd * Xd0 * Yd0 * u)))
    (inv : Γ ⊢[PRAAx] le (Xn * Yd * Xd0 * Yd0 * u * U * G + Yn0 * Xd * Yd * Xd0 * u * U * G + k * Xd * Yd * Xd0 * Yd0 * U * G)
      (Xn0 * Xd * Yd * Yd0 * u * U * G + Yn * Xd * Xd0 * Yd0 * u * U * G + k * Xd * Yd * Xd0 * Yd0 * u * G +
        N * k * Xd * Yd * Xd0 * Yd0 * u))
    (eX : Γ ⊢[PRAAx] Xn * Pd ≐ Pn * Xd) (eX0 : Γ ⊢[PRAAx] Xn0 * Qd ≐ Qn * Xd0) (eY : Γ ⊢[PRAAx] Yn * Rd ≐ Rn * Yd)
    (eY0 : Γ ⊢[PRAAx] Yn0 * Sd ≐ Sn * Yd0) :
    Γ ⊢[PRAAx] le (Pn * Sd * Qd * Rd * (U * G) + Sn * Pd * Qd * Rd * (U * G))
      (Qn * Pd * Sd * Rd * (U * G) + Rn * Pd * Sd * Qd * (U * G) + (k * G + N * k) * (Pd * Sd * Qd * Rd)) := by
  have eX := natEq eX
  have eX0 := natEq eX0
  have eY := natEq eY
  have eY0 := natEq eY0
  have c : Γ ⊢[PRAAx] le (Xd * Yd * Xd0 * Yd0 * u * (Pn * Sd * Qd * Rd * (U * G) + Sn * Pd * Qd * Rd * (U * G)))
      (Xd * Yd * Xd0 * Yd0 * u * (Qn * Pd * Sd * Rd * (U * G) + Rn * Pd * Sd * Qd * (U * G) +
        (k * G + N * k) * (Pd * Sd * Qd * Rd))) := by
    ipra_le 𝔞 (Pd * Sd * Qd * Rd) * sl inv + 𝔞 (Pd * Sd * Qd * Rd * Xd * Yd * Xd0 * Yd0 * U * G * k) with ((𝔞 G * 𝔞 Qd * 𝔞 Rd * 𝔞 Sd * 𝔞 U * 𝔞 Xd0 * 𝔞 Yd * 𝔞 Yd0 * 𝔞 u)) * eX + ((-𝔞 G * 𝔞 Pd * 𝔞 Rd * 𝔞 Sd * 𝔞 U * 𝔞 Xd * 𝔞 Yd * 𝔞 Yd0 * 𝔞 u)) * eX0 + ((-𝔞 G * 𝔞 Pd * 𝔞 Qd * 𝔞 Sd * 𝔞 U * 𝔞 Xd * 𝔞 Xd0 * 𝔞 Yd0 * 𝔞 u)) * eY + ((𝔞 G * 𝔞 Pd * 𝔞 Qd * 𝔞 Rd * 𝔞 U * 𝔞 Xd * 𝔞 Xd0 * 𝔞 Yd * 𝔞 u)) * eY0
  exact mul_le_cancel_at hM c

/-- Decidability of the order removes a vanishing error: `(E + 1) L ≤ (E + 1) R + E` gives `L ≤ R`. -/
theorem lim_le {L R E : PTm n} (h : Γ ⊢[PRAAx] le (succ E * L) (succ E * R + E)) : Γ ⊢[PRAAx] le L R := by
  refine .orE (lt_or_le R L) ?_ Prf.hyp0
  have expanded := (mul_succ (Γ := (lt R L) :: Γ) (succ E) R).eqTrans (add_succ _ _)
  exact le_lt_absurd _ h.wk
    (le_congr expanded (.eqRefl _) (mul_le_mul_left (succ E) Prf.hyp0))

/-! ## The addition theorem -/

alias one_le_of_pos' := Common.one_le_of_pos

theorem G_pos (K : PTm n) : Γ ⊢[PRAAx] le one (Rv K c3) :=
  one_le_of_pos' (pw_pos' (pos_of_one_le (by ipra_le 2 : Γ ⊢[PRAAx] le one (c3 : PTm n))) (two * K))

theorem le_bc {a b c1 c2 : PTm n} (hab : Γ ⊢[PRAAx] le b a) (hc12 : Γ ⊢[PRAAx] le c2 c1) :
    Γ ⊢[PRAAx] le (b * c2) (a * c1) :=
  le_mul_mono hab hc12

private abbrev productNumerator (a b c1 c2 K : PTm n) : PTm n :=
  loN (a * c1) (b * c2) K * loD a b K * loD c1 c2 K

private abbrev sumNumerator (a b c1 c2 K : PTm n) : PTm n :=
  loN a b K * loD (a * c1) (b * c2) K * loD c1 c2 K +
    loN c1 c2 K * loD (a * c1) (b * c2) K * loD a b K

private abbrev commonDenominator (a b c1 c2 K : PTm n) : PTm n :=
  loD (a * c1) (b * c2) K * loD a b K * loD c1 c2 K

private abbrev additionBounds (a b c1 c2 K scale error : PTm n) : Fm PTm n :=
  le (productNumerator a b c1 c2 K * scale)
    (sumNumerator a b c1 c2 K * scale + error * commonDenominator a b c1 c2 K) ⋏
  le (sumNumerator a b c1 c2 K * scale)
    (productNumerator a b c1 c2 K * scale + error * commonDenominator a b c1 c2 K)

/-- Both orders of the telescoping invariant use the same endpoint fractions. -/
private theorem addition_bounds_at {a b c1 c2 k N : PTm n}
    (hb : Γ ⊢[PRAAx] le one b) (hab : Γ ⊢[PRAAx] le b a)
    (hc2 : Γ ⊢[PRAAx] le one c2) (hc : Γ ⊢[PRAAx] c1 ≐ c2 + k)
    (hN : Γ ⊢[PRAAx] le one N) (hkN : Γ ⊢[PRAAx] le k (N * c2)) (K : PTm n) :
    Γ ⊢[PRAAx] additionBounds a b c1 c2 K ((N * c2) * Rv K c3) (k * Rv K c3 + N * k) := by
  have ec := natEq hc
  have ha1 := le_trans hb hab
  have hc12 := le_of_eq_add hc
  have hU := one_le_mul hN hc2
  have hbU := one_le_mul hb hU
  have hx := le_mul_mono hab (le_refl (N * c2))
  have hy : Γ ⊢[PRAAx] le (N * c2) (one * (N * c2)) := by ipra_le 0
  have hxN : Γ ⊢[PRAAx] le (b * (N * c2)) (a * (N * c2 + N * k)) := by ipra_le sl hx + 𝔞 (a * N * k)
  have hx0 : Γ ⊢[PRAAx] le (b * (N * c2)) (a * (N * c2 + zero * k)) := by ipra_le sl hx
  have hyN : Γ ⊢[PRAAx] le (N * c2) (one * (N * c2 + N * k)) := by ipra_le 𝔞 (N * k)
  have hy0 : Γ ⊢[PRAAx] le (N * c2) (one * (N * c2 + zero * k)) := by ipra_le 0
  have prodEndpoint := lo_val hbU hxN (one_le_mul hb hc2) (le_bc hab hc12)
    (by ipra_lc -(𝔞 a * 𝔞 b * 𝔞 N * 𝔞 c2) * ec) K
  have baseEndpoint := lo_val hbU hx0 hb hab (by ipra_ring) K
  have factorEndpoint := lo_val hU hyN hc2 hc12 (by ipra_lc -(𝔞 N * 𝔞 c2) * ec) K
  have zeroNumerator := lo_zero_at hU (by ipra_ring : Γ ⊢[PRAAx] one * (N * c2 + zero * k) ≐ N * c2) K
  have zeroEndpoint : Γ ⊢[PRAAx] loN (one * (N * c2 + zero * k)) (N * c2) K * one ≐
      zero * loD (one * (N * c2 + zero * k)) (N * c2) K :=
    (mul1 _).eqTrans (zeroNumerator.eqTrans (zero_mul _).eqSymm)
  have px := loD_pos hbU hxN K
  have py := loD_pos hU hyN K
  have px0 := loD_pos hbU hx0 K
  have py0 := loD_pos hU hy0 K
  have pu : Γ ⊢[PRAAx] N * c2 + N * k ≐ succ (pred (N * c2 + N * k)) :=
    pos_of_one_le (by ipra_le sl hU + 𝔞 (N * k))
  have upper := conv (pos_mul (pos_mul (pos_mul (pos_mul px py) px0) py0) pu)
    (rs_all (K := K) ha1 (le_refl one) hbU hx hU hy hU hkN N)
    prodEndpoint baseEndpoint factorEndpoint zeroEndpoint
  have lower := conv (pos_mul (pos_mul (pos_mul (pos_mul py px) py0) px0) pu)
    (rs_all (K := K) (le_refl one) ha1 hU hy hbU hx hU hkN N)
    factorEndpoint zeroEndpoint prodEndpoint baseEndpoint
  exact .andI (by ipra_le sl upper) (by ipra_le sl lower)

/-- The upper half at an arbitrary number `N ≥ k/c₂` of steps: `lo(xc) ≤ lo(x) + lo(c) + (c − 1)/N + (c − 1)/9^K`. -/
theorem sub_up_N {a b c1 c2 k N : PTm n} (hb : Γ ⊢[PRAAx] le one b) (hab : Γ ⊢[PRAAx] le b a)
    (hc2 : Γ ⊢[PRAAx] le one c2) (hc : Γ ⊢[PRAAx] c1 ≐ c2 + k) (hN : Γ ⊢[PRAAx] le one N)
    (hkN : Γ ⊢[PRAAx] le k (N * c2)) (K : PTm n) :
    Γ ⊢[PRAAx] le (loN (a * c1) (b * c2) K * one * loD a b K * loD c1 c2 K * ((N * c2) * Rv K c3) +
        zero * loD (a * c1) (b * c2) K * loD a b K * loD c1 c2 K * ((N * c2) * Rv K c3))
      (loN a b K * loD (a * c1) (b * c2) K * one * loD c1 c2 K * ((N * c2) * Rv K c3) +
        loN c1 c2 K * loD (a * c1) (b * c2) K * one * loD a b K * ((N * c2) * Rv K c3) +
        (k * Rv K c3 + N * k) * (loD (a * c1) (b * c2) K * one * loD a b K * loD c1 c2 K)) := by
  have h := Prf.andE₁ (addition_bounds_at hb hab hc2 hc hN hkN K)
  ipra_le sl h

/-- The lower half at an arbitrary number of steps. -/
theorem sub_low_N {a b c1 c2 k N : PTm n} (hb : Γ ⊢[PRAAx] le one b) (hab : Γ ⊢[PRAAx] le b a)
    (hc2 : Γ ⊢[PRAAx] le one c2) (hc : Γ ⊢[PRAAx] c1 ≐ c2 + k) (hN : Γ ⊢[PRAAx] le one N)
    (hkN : Γ ⊢[PRAAx] le k (N * c2)) (K : PTm n) :
    Γ ⊢[PRAAx] le (loN c1 c2 K * loD a b K * one * loD (a * c1) (b * c2) K * ((N * c2) * Rv K c3) +
        loN a b K * loD c1 c2 K * one * loD (a * c1) (b * c2) K * ((N * c2) * Rv K c3))
      (zero * loD c1 c2 K * loD a b K * loD (a * c1) (b * c2) K * ((N * c2) * Rv K c3) +
        loN (a * c1) (b * c2) K * loD c1 c2 K * loD a b K * one * ((N * c2) * Rv K c3) +
        (k * Rv K c3 + N * k) * (loD c1 c2 K * loD a b K * one * loD (a * c1) (b * c2) K)) := by
  have h := Prf.andE₂ (addition_bounds_at hb hab hc2 hc hN hkN K)
  ipra_le sl h

/-- A single mesh cutoff makes the extra error smaller than one after clearing denominators. -/
private theorem addition_bounds {a b c1 c2 k : PTm n}
    (hb : Γ ⊢[PRAAx] le one b) (hab : Γ ⊢[PRAAx] le b a)
    (hc2 : Γ ⊢[PRAAx] le one c2) (hc : Γ ⊢[PRAAx] c1 ≐ c2 + k) (K : PTm n) :
    Γ ⊢[PRAAx] additionBounds a b c1 c2 K (c2 * Rv K c3) k := by
  have hc12 := le_of_eq_add hc
  have hD : Γ ⊢[PRAAx] le one (Rv K c3 * commonDenominator a b c1 c2 K) :=
    one_le_mul (G_pos K) (one_le_mul (one_le_mul
      (one_le_of_pos' (loD_pos (one_le_mul hb hc2) (le_bc hab hc12) K))
      (one_le_of_pos' (loD_pos hb hab K))) (one_le_of_pos' (loD_pos hc2 hc12 K)))
  let E := k * Rv K c3 * commonDenominator a b c1 c2 K
  have hkE : Γ ⊢[PRAAx] le k E :=
    le_congr (Common.mul_one_right k) (mul_assoc _ _ _).eqSymm (mul_le_mul_left k hD)
  have hkN := le_trans (le_trans hkE (le_succ_self E))
    (le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left (succ E) hc2))
  have bounded := addition_bounds_at hb hab hc2 hc (Common.one_le_succ E) hkN K
  have scale (x : PTm n) : Γ ⊢[PRAAx] x * (succ E * c2 * Rv K c3) ≐
      succ E * (x * (c2 * Rv K c3)) :=
    (congrMul (.eqRefl _) (mul_assoc _ _ _)).eqTrans
      (((mul_assoc _ _ _).eqSymm.eqTrans (congrMul (mul_comm _ _) (.eqRefl _))).eqTrans (mul_assoc _ _ _))
  have error : Γ ⊢[PRAAx] (k * Rv K c3 + succ E * k) * commonDenominator a b c1 c2 K ≐
      succ E * (k * commonDenominator a b c1 c2 K) + E :=
    ((add_mul _ _ _).eqTrans (congrAdd (.eqRefl _) (mul_assoc _ _ _))).eqTrans (add_comm _ _)
  have finish {x y : PTm n} (h : Γ ⊢[PRAAx] le (x * (succ E * c2 * Rv K c3))
      (y * (succ E * c2 * Rv K c3) + (k * Rv K c3 + succ E * k) * commonDenominator a b c1 c2 K)) :
      Γ ⊢[PRAAx] le (x * (c2 * Rv K c3)) (y * (c2 * Rv K c3) + k * commonDenominator a b c1 c2 K) :=
    lim_le (E := E) (le_congr (scale x) ((congrAdd (scale y) error).eqTrans
      ((add_assoc _ _ _).eqSymm.eqTrans (congrAdd (mul_add _ _ _).eqSymm (.eqRefl _)))) h)
  exact .andI (finish bounded.andE₁) (finish bounded.andE₂)

/-- Item (1b), upper half: `lo(xc, K) ≤ lo(x, K) + lo(c, K) + (c − 1)/9^K` for `x = a/b ≥ 1`, `c = c₁/c₂ ≥ 1`,
`c₁ = c₂ + k`, cleared. -/
theorem lo_sub_up {a b c1 c2 k : PTm n} (hb : Γ ⊢[PRAAx] le one b) (hab : Γ ⊢[PRAAx] le b a)
    (hc2 : Γ ⊢[PRAAx] le one c2) (hc : Γ ⊢[PRAAx] c1 ≐ c2 + k) (K : PTm n) :
    Γ ⊢[PRAAx] le (loN (a * c1) (b * c2) K * loD a b K * loD c1 c2 K * (c2 * Rv K c3))
      (loN a b K * loD (a * c1) (b * c2) K * loD c1 c2 K * (c2 * Rv K c3) +
        loN c1 c2 K * loD (a * c1) (b * c2) K * loD a b K * (c2 * Rv K c3) +
        k * (loD (a * c1) (b * c2) K * loD a b K * loD c1 c2 K)) := by
  exact le_congr (.eqRefl _) (congrAdd (add_mul _ _ _) (.eqRefl _))
    (addition_bounds hb hab hc2 hc K).andE₁

private theorem swap_last_factors (x y z : PTm n) :
    Γ ⊢[PRAAx] x * y * z ≐ x * z * y :=
  (mul_assoc x y z).eqTrans ((congrMul (.eqRefl x) (mul_comm y z)).eqTrans (mul_assoc x z y).eqSymm)

/-- Item (1b), lower half: `lo(x, K) + lo(c, K) ≤ lo(xc, K) + (c − 1)/9^K`, cleared. -/
theorem lo_sub_low {a b c1 c2 k : PTm n} (hb : Γ ⊢[PRAAx] le one b) (hab : Γ ⊢[PRAAx] le b a)
    (hc2 : Γ ⊢[PRAAx] le one c2) (hc : Γ ⊢[PRAAx] c1 ≐ c2 + k) (K : PTm n) :
    Γ ⊢[PRAAx] le (loN a b K * loD c1 c2 K * loD (a * c1) (b * c2) K * (c2 * Rv K c3) +
        loN c1 c2 K * loD a b K * loD (a * c1) (b * c2) K * (c2 * Rv K c3))
      (loN (a * c1) (b * c2) K * loD a b K * loD c1 c2 K * (c2 * Rv K c3) +
        k * (loD a b K * loD c1 c2 K * loD (a * c1) (b * c2) K)) := by
  exact le_congr ((add_mul _ _ _).eqTrans
    (congrAdd (congrMul (swap_last_factors _ _ _) (.eqRefl _)) (congrMul (swap_last_factors _ _ _) (.eqRefl _))))
    (congrAdd (.eqRefl _)
      (congrMul (.eqRefl _) ((mul_assoc _ _ _).eqTrans (mul_comm _ _))))
    (addition_bounds hb hab hc2 hc K).andE₂

end LeanProofs.IPRA.AnalyticNumberTheory.RobinLipSum

export_ipra AnalyticNumberTheory.RobinLipSum (one_le_of_pos')
