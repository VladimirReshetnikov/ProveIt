import IPRADerivations.AnalyticNumberTheory.Robin.Names.RobinLogName

/-!
# The lower Euler-constant name (`robin_ipra_research_2026-11-19`, `lem:gamma`)

Packet: `analytic-number-theory/robin_ipra_research_2026-11-19`, `paper/report.tex`, Lemma `lem:gamma`: with
`a_m = H_m − log m − 1/(2m)`, `a_m ≤ γ ≤ a_m + 1/(12m²)`, by the finite telescoping
`a_{m+1} − a_m = 2z/(1 − z²) − 2 artanh z`, `z = 1/(2m+1)`; "Each displayed infinite sum can be replaced by a finite sum and
its explicit geometric tail."

The lower name telescopes from `a_1 = 1/2` with the *upper* logarithm names `U_K(z) = Un/Ud` of `RobinLogName`
(so it stays below the external `a_m`):

  `γ_lo(t, K) = 1/2 + Σ_{i<t} δU_K(1 + i)`,  `δU_K(m) = 2s/W − U_K(1/s) = nU/dU`,  `s = 2m + 1`, `W = 4m(m + 1)`.

* `un_le`: `U_K(1/s) ≤ 2s/W` (from `RobinGamma.q_inv`), so the numerators `nU = 2s(2K+1)D_K − Un_K` are exact (`nU_eq`);
* `term_lower`: for `K ≥ 2`, `δU_K(m) ≥ u/D` whenever `u/D ≤ 2s/W − U_2(1/s)` (a closed check), since `U_K ≤ U_2`
  (`RobinLogName.log_name`);
* the accumulators `An t K / Ad t K = Σ_{i<t} δU_K(1 + i)` (primitive recursions `accF`, `prodF`), nondecreasing in `t`
  (`acc_mono`);
* `gamma_lower`: for `t ≥ 3`, `K ≥ 2`, `Ad ≤ 14 An`, i.e. `γ_lo(t, K) ≥ 1/2 + 1/14 = 4/7`, from the three closed
  increments `δU_2(1) ≥ 0.056790`, `δU_2(2) ≥ 0.011200`, `δU_2(3) ≥ 0.003984`.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.RobinGammaInterval

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.RobinGamma (Lf Lv L_zero L_succ Pv P_succ P_zero sv Wv)
open LeanProofs.IPRA.AnalyticNumberTheory.RobinLogName
  (Nz Nz_zero Nz_succ Dz Un Ud Lz log_name L_eq N_bridge Un_congr Ud_congr Ud_pos)
open LeanProofs.IPRA.AnalyticNumberTheory.PNTStageStep (pos_of_one_le)

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## The names at `K = 2` -/

abbrev k2 : PTm n := succ (succ zero)

theorem L_one (x : PTm n) : Γ ⊢[PRAAx] Lv (succ zero) x ≐ one :=
  (L_succ zero x).eqTrans ((congrMul (.eqRefl _) (L_zero x)).eqTrans (by ipra_ring))

theorem L_two (x : PTm n) : Γ ⊢[PRAAx] Lv k2 x ≐ succ two :=
  (L_succ (succ zero) x).eqTrans ((congrMul (.eqRefl _) (L_one x)).eqTrans (by ipra_ring))

theorem Nz_one (s : PTm n) : Γ ⊢[PRAAx] Nz (succ zero) one s ≐ two * (s * s) := by
  refine (Nz_succ zero one s).eqTrans ?_
  refine withEq (Nz_zero (Γ := Γ) one s) fun e0 => withEq (L_zero (Γ := Γ) (zero : PTm n)) fun e1 =>
    withEq (AnalyticNumberTheory.Order.pw_one_base (Γ := Γ) (succ (two * zero))) fun e2 => ?_
  apply deriveNat; ipra_simps; rw [e0, e1, e2]; ring

theorem Nz_two (s : PTm n) :
    Γ ⊢[PRAAx] Nz k2 one s ≐ two * succ two * (s * s * (s * s)) + two * (s * s) := by
  refine (Nz_succ (succ zero) one s).eqTrans ?_
  refine withEq (Nz_one (Γ := Γ) s) fun e0 => withEq (L_one (Γ := Γ) (zero : PTm n)) fun e1 =>
    withEq (AnalyticNumberTheory.Order.pw_one_base (Γ := Γ) (succ (two * succ zero))) fun e2 => ?_
  apply deriveNat; ipra_simps; rw [e0, e1, e2]; ring

theorem Pv_two (s : PTm n) : Γ ⊢[PRAAx] Pv k2 s ≐ s * s * s * s * s :=
  (P_succ (succ zero) s).eqTrans (congrMul (congrMul ((P_succ zero s).eqTrans
    (congrMul (congrMul (P_zero s) (.eqRefl _)) (.eqRefl _))) (.eqRefl _)) (.eqRefl _))

theorem Un_two (s W : PTm n) :
    Γ ⊢[PRAAx] Un k2 one s W ≐ num 30 * (s * s * (s * s)) * W + num 10 * (s * s) * W + num 6 * (s * s) := by
  refine withEq (Nz_two (Γ := Γ) s) fun e0 => withEq (L_two (Γ := Γ) (zero : PTm n)) fun e1 =>
    withEq (AnalyticNumberTheory.Order.pw_one_base (Γ := Γ) (succ (two * k2))) fun e2 => ?_
  apply deriveNat; ipra_simps; rw [e0, e1, e2]; ring

theorem Ud_two (s W : PTm n) : Γ ⊢[PRAAx] Ud k2 one s W ≐ num 15 * W * (s * s * s * s * s) := by
  refine withEq (Pv_two (Γ := Γ) s) fun e0 => withEq (L_two (Γ := Γ) (zero : PTm n)) fun e1 => ?_
  apply deriveNat; ipra_simps; rw [e0, e1]; ring

/-! ## The increments `δU_K(m) = nU/dU` -/

abbrev Xm (m K : PTm n) : PTm n := two * sv m * succ (two * K) * Dz K one (sv m)
abbrev nU (m K : PTm n) : PTm n := monus (Xm m K) (Un K one (sv m) (Wv m))
abbrev dU (m K : PTm n) : PTm n := Ud K one (sv m) (Wv m)

theorem s_sq (m : PTm n) : Γ ⊢[PRAAx] sv m * sv m ≐ Wv m + one * one := by ipra_ring

theorem sv_pos (m : PTm n) : Γ ⊢[PRAAx] sv m ≐ succ (pred (sv m)) := pos_of_one_le (by ipra_le 𝔞 (two * m))

theorem Wv_pos {m : PTm n} (hm : Γ ⊢[PRAAx] le one m) : Γ ⊢[PRAAx] Wv m ≐ succ (pred (Wv m)) := by
  have q := le_mul_mono hm hm
  exact pos_of_one_le (by ipra_le sl q + 3 * 𝔞 (m * m) + 4 * 𝔞 m)

theorem dU_pos {m : PTm n} (hm : Γ ⊢[PRAAx] le one m) (K : PTm n) : Γ ⊢[PRAAx] dU m K ≐ succ (pred (dU m K)) :=
  Ud_pos (sv_pos m) (Wv_pos hm) K one

/-- `U_K(1/s) ≤ 2s/W`: the increments of the lower name are exact. -/
theorem un_le (m K : PTm n) : Γ ⊢[PRAAx] le (Un K one (sv m) (Wv m)) (Xm m K) := by
  have q := RobinGamma.q_inv (Γ := Γ) m K
  have eN := natEq (N_bridge (Γ := Γ) K (sv m))
  have eL := natEq (L_eq (Γ := Γ) K (sv m) zero)
  have e1 := natEq (AnalyticNumberTheory.Order.pw_one_base (Γ := Γ) (succ (two * K)))
  ipra_le 𝔞 (succ (two * K)) * sl q + 𝔞 (two * two * K * Lv K (sv m) * (sv m * sv m)) with
    (2 * 𝔞 K + 1) * (4 * 𝔞 m * (𝔞 m + 1)) * eN -
      (2 * (2 * 𝔞 m + 1) * (2 * 𝔞 K + 1) * 𝔞 (Pv K (sv m)) - 2 * (2 * 𝔞 m + 1) ^ 2) * eL -
      2 * (2 * 𝔞 m + 1) ^ 2 * 𝔞 (Lv K zero) * e1

theorem nU_eq (m K : PTm n) : Γ ⊢[PRAAx] Xm m K ≐ Un K one (sv m) (Wv m) + nU m K := eq_add_of_le (un_le m K)

/-- For `K ≥ 2`: `δU_K(m) ≥ u/D` from the closed check `u/D ≤ 2s/W − U_2(1/s)`. -/
theorem term_lower {m j u D : PTm n} (hm : Γ ⊢[PRAAx] le one m)
    (hc : Γ ⊢[PRAAx] le (u * Wv m * Ud k2 one (sv m) (Wv m) + D * Wv m * Un k2 one (sv m) (Wv m))
      (D * (two * sv m) * Ud k2 one (sv m) (Wv m))) :
    Γ ⊢[PRAAx] le (u * dU m (succ (succ j))) (D * nU m (succ (succ j))) := by
  have nest := Prf.andE₂ (Prf.andE₁ (log_name (Γ := Γ) (p := one) (sv_pos m) (Wv_pos hm) (s_sq m) k2 j))
  have eK : Γ ⊢[PRAAx] k2 + j ≐ succ (succ j) := by ipra_ring
  have nest' := le_congr (congrMul (Un_congr _ _ _ eK) (.eqRefl _)) (congrMul (.eqRefl _) (Ud_congr _ _ _ eK)) nest
  let K := succ (succ j)
  let W := Wv m
  let s := sv m
  let R := succ (two * K) * Dz K one s
  let Q := dU m k2
  let U := Un K one s W
  let V := Un k2 one s W
  have denom : Γ ⊢[PRAAx] dU m K ≐ W * R :=
    (congrMul (mul_comm _ _) (.eqRefl _)).eqTrans (mul_assoc _ _ _)
  have nested : Γ ⊢[PRAAx] le (U * Q) (V * (W * R)) :=
    le_congr (.eqRefl _) (congrMul (.eqRefl _) denom) nest'
  change Γ ⊢[PRAAx] le (u * W * Q + D * W * V) (D * (two * s) * Q) at hc
  have scaled : Γ ⊢[PRAAx] le (u * (W * R) + D * U) (D * ((two * s) * R)) := by
    refine mul_le_cancel_at (dU_pos hm k2) ?_
    change Γ ⊢[PRAAx] le (Q * (u * (W * R) + D * U)) (Q * (D * ((two * s) * R)))
    ipra_le 𝔞 R * sl hc + 𝔞 D * sl nested
  have sumBound : Γ ⊢[PRAAx] le (u * dU m K + D * U) (D * Xm m K) :=
    le_congr (congrAdd (congrMul (.eqRefl _) denom.eqSymm) (.eqRefl _))
      (congrMul (.eqRefl _) (mul_assoc _ _ _).eqSymm) scaled
  have numerator : Γ ⊢[PRAAx] D * Xm m K ≐ D * nU m K + D * U :=
    (congrMul (.eqRefl _) (nU_eq m K)).eqTrans
      ((mul_add _ _ _).eqTrans (add_comm _ _))
  exact le_of_add_le_add_right (le_congr (.eqRefl _) numerator sumBound)

/-! ## The accumulated sums -/

/-- `nU` and `dU` at `m = i + 1`, over `0 = i`, `1 = K`. -/
def nUB : PTm 2 := nU (succ (var 0)) (var 1)
def dUB : PTm 2 := dU (succ (var 0)) (var 1)

theorem inst2_nUB (i K : PTm n) : inst2 nUB i K = nU (succ i) K := by simp [inst2, nUB]
theorem inst2_dUB (i K : PTm n) : inst2 dUB i K = dU (succ i) K := by simp [inst2, dUB]

/-- `A_{t+1} = A_t d_t + n_t D_t`, `D_t = Π_{i<t} d_i`: `A_t/D_t = Σ_{i<t} n_i/d_i`. -/
def accF : PR 2 := RobinGamma.fractionNumerator nUB dUB
abbrev An (t K : PTm n) : PTm n := ap2 accF t K
abbrev Ad (t K : PTm n) : PTm n := ap2 (prodF dUB) t K

theorem An_zero (K : PTm n) : Γ ⊢[PRAAx] An zero K ≐ zero :=
  RobinGamma.fraction_zero nUB dUB K

theorem An_succ (t K : PTm n) : Γ ⊢[PRAAx] An (succ t) K ≐ An t K * dU (succ t) K + nU (succ t) K * Ad t K := by
  have h := RobinGamma.fraction_succ (Γ := Γ) nUB dUB t K
  rw [inst2_nUB, inst2_dUB] at h
  exact h

theorem Ad_zero (K : PTm n) : Γ ⊢[PRAAx] Ad zero K ≐ one := prod_zero _ _

theorem Ad_succ (t K : PTm n) : Γ ⊢[PRAAx] Ad (succ t) K ≐ Ad t K * dU (succ t) K := by
  have h := prod_succ (Γ := Γ) dUB t K
  have e : Syn.subst ![t, K] dUB = dU (succ t) K := inst2_dUB t K
  rw [e] at h
  exact h

theorem Ad_pos (t K : PTm n) : Γ ⊢[PRAAx] Ad t K ≐ succ (pred (Ad t K)) := by
  refine prod_pos_bounded dUB K t (.allI (.impI ?_))
  rw [inst2_dUB]
  exact dU_pos (Common.one_le_succ _) _

/-! ## The lower bound -/

abbrev t3 : PTm n := succ (succ (succ zero))

/-- The three closed increments: `Ad_3 ≤ 14 An_3` for `K ≥ 2`. -/
theorem three_terms (j : PTm n) : Γ ⊢[PRAAx] le (Ad t3 (succ (succ j))) (num 14 * An t3 (succ (succ j))) := by
  have h1 : Γ ⊢[PRAAx] le one (succ zero : PTm n) := le_refl _
  have h2 : Γ ⊢[PRAAx] le one (succ (succ zero) : PTm n) := by ipra_le 1
  have h3 : Γ ⊢[PRAAx] le one (succ (succ (succ zero)) : PTm n) := by ipra_le 2
  -- the closed checks
  have c1 : Γ ⊢[PRAAx] le (num 56790 * Wv (succ zero) * Ud k2 one (sv (succ zero)) (Wv (succ zero)) +
      num 1000000 * Wv (succ zero) * Un k2 one (sv (succ zero)) (Wv (succ zero)))
      (num 1000000 * (two * sv (succ zero)) * Ud k2 one (sv (succ zero)) (Wv (succ zero))) := by
    have u := natEq (Un_two (Γ := Γ) (sv (succ zero)) (Wv (succ zero)))
    have d := natEq (Ud_two (Γ := Γ) (sv (succ zero)) (Wv (succ zero)))
    ipra_le 28800 with (6000000 - 56790 * 8) * d - 8000000 * u
  have c2 : Γ ⊢[PRAAx] le (num 11200 * Wv (succ (succ zero)) * Ud k2 one (sv (succ (succ zero))) (Wv (succ (succ zero))) +
      num 1000000 * Wv (succ (succ zero)) * Un k2 one (sv (succ (succ zero))) (Wv (succ (succ zero))))
      (num 1000000 * (two * sv (succ (succ zero))) * Ud k2 one (sv (succ (succ zero))) (Wv (succ (succ zero)))) := by
    have u := natEq (Un_two (Γ := Γ) (sv (succ (succ zero))) (Wv (succ (succ zero))))
    have d := natEq (Ud_two (Γ := Γ) (sv (succ (succ zero))) (Wv (succ (succ zero))))
    ipra_le 0 with (10000000 - 11200 * 24) * d - 24000000 * u
  have c3 : Γ ⊢[PRAAx] le (num 3984 * Wv t3 * Ud k2 one (sv t3) (Wv t3) +
      num 1000000 * Wv t3 * Un k2 one (sv t3) (Wv t3))
      (num 1000000 * (two * sv t3) * Ud k2 one (sv t3) (Wv t3)) := by
    have u := natEq (Un_two (Γ := Γ) (sv t3) (Wv t3))
    have d := natEq (Ud_two (Γ := Γ) (sv t3) (Wv t3))
    ipra_le 261918720 with (14000000 - 3984 * 48) * d - 48000000 * u
  let K := succ (succ j)
  let scale : PTm n := num 1000000
  have extend {t a b : PTm n}
      (ha : Γ ⊢[PRAAx] le (a * Ad t K) (scale * An t K))
      (hb : Γ ⊢[PRAAx] le (b * dU (succ t) K) (scale * nU (succ t) K)) :
      Γ ⊢[PRAAx] le ((a + b) * Ad (succ t) K) (scale * An (succ t) K) := by
    refine le_congr (congrMul (.eqRefl _) (Ad_succ t K)).eqSymm
      (congrMul (.eqRefl _) (An_succ t K)).eqSymm ?_
    ipra_le 𝔞 (dU (succ t) K) * sl ha + 𝔞 (Ad t K) * sl hb
  have initial : Γ ⊢[PRAAx] le (zero * Ad zero K) (scale * An zero K) :=
    le_congr (zero_mul _).eqSymm (.eqRefl _) (zero_le _)
  have first := extend initial (term_lower (j := j) h1 c1)
  have second := extend first (term_lower (j := j) h2 c2)
  have third := extend second (term_lower (j := j) h3 c3)
  refine mul_le_cancel (d' := num 999999) ?_
  have scaled := mul_le_mul_left (num 14) third
  exact le_trans (by ipra_le 7636 * 𝔞 (Ad t3 K))
    (le_congr (Prf.eqRefl _) (by dsimp only [scale]; ipra_ring) scaled)

/-- The lower name is nondecreasing in `t`: `A_3/D_3 ≤ A_{3+i}/D_{3+i}`. -/
abbrev MF (i K : PTm n) : Fm PTm n := le (An t3 K * Ad (t3 + i) K) (An (t3 + i) K * Ad t3 K)

/-- Adding the next nonnegative fraction preserves the lower bound from any starting index. -/
theorem accumulation_step {t i K : PTm n}
    (ih : Γ ⊢[PRAAx] le (An t K * Ad (t + i) K) (An (t + i) K * Ad t K)) :
    Γ ⊢[PRAAx] le (An t K * Ad (t + succ i) K) (An (t + succ i) K * Ad t K) := by
  have e := add_succ (Γ := Γ) t i
  have numerator := (congrAp2 accF e (.eqRefl K)).eqTrans (An_succ (t + i) K)
  have denominator := (congrAp2 (prodF dUB) e (.eqRefl K)).eqTrans (Ad_succ (t + i) K)
  refine le_congr (congrMul (.eqRefl _) denominator).eqSymm (congrMul numerator (.eqRefl _)).eqSymm ?_
  let d := dU (succ (t + i)) K
  let a := An (t + i) K
  let p := Ad t K
  have reorder : Γ ⊢[PRAAx] (a * p) * d ≐ (a * d) * p :=
    (mul_assoc a p d).eqTrans ((congrMul (.eqRefl a) (mul_comm p d)).eqTrans (mul_assoc a d p).eqSymm)
  have extend := le_trans (mul_le_mul_right d ih)
    (le_add_right ((a * p) * d) (nU (succ (t + i)) K * Ad (t + i) K * p))
  exact le_congr (mul_assoc _ _ _)
    ((congrAdd reorder (.eqRefl _)).eqTrans (add_mul _ _ _).eqSymm) extend

/-- The accumulated lower bound increases with the number of nonnegative increments. -/
theorem accumulation_mono (t i K : PTm n) :
    Γ ⊢[PRAAx] le (An t K * Ad (t + i) K) (An (t + i) K * Ad t K) := by
  have hall : Γ ⊢[PRAAx] Fm.all
      (le (An (Syn.shift t) (Syn.shift K) * Ad (Syn.shift t + var 0) (Syn.shift K))
        (An (Syn.shift t + var 0) (Syn.shift K) * Ad (Syn.shift t) (Syn.shift K))) := by
    ipra_qfind (le_QF _ _) [subst_le, subst_ap2]
    · have e := add_zero (Γ := Γ) t
      exact le_congr (congrMul (.eqRefl _) (congrAp2 (prodF dUB) e (.eqRefl K)).eqSymm)
        (congrMul (congrAp2 accF e (.eqRefl K)).eqSymm (.eqRefl _)) (le_refl _)
    · exact accumulation_step Prf.hyp0
  simpa [Syn.subst_inst_shift] using Prf.allE i hall

theorem acc_step (i K : PTm n) (ih : Γ ⊢[PRAAx] MF i K) : Γ ⊢[PRAAx] MF (succ i) K := by
  exact accumulation_step ih

theorem acc_mono (i K : PTm n) : Γ ⊢[PRAAx] MF i K := by
  exact accumulation_mono t3 i K

/-- `γ_lo(t, K) ≥ 4/7` for `t ≥ 3`, `K ≥ 2`: `Ad_t ≤ 14 An_t`. -/
theorem gamma_lower (i j : PTm n) :
    Γ ⊢[PRAAx] le (Ad (t3 + i) (succ (succ j))) (num 14 * An (t3 + i) (succ (succ j))) := by
  have b := three_terms (Γ := Γ) j
  have m := acc_mono (Γ := Γ) i (succ (succ j))
  refine mul_le_cancel_at (Ad_pos t3 (succ (succ j))) ?_
  exact le_trans (mul_le_mul_right _ b)
    (le_congr (mul_assoc _ _ _).eqSymm ((mul_assoc _ _ _).eqSymm.eqTrans (mul_comm _ _))
      (mul_le_mul_left (num 14) m))

end LeanProofs.IPRA.AnalyticNumberTheory.RobinGammaInterval
