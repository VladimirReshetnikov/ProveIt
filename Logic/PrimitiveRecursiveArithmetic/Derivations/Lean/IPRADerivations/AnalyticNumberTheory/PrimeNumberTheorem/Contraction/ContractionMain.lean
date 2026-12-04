import IPRADerivations.AnalyticNumberTheory.HarmonicSums.Elementary.HarmonicHalfSquare

/-!
# The main term of the discrete contraction (`pnt_ipra_constructive_2026-11-14`, `con:one-step`)

Packet: `analytic-number-theory/pnt_ipra_constructive_2026-11-14`, `contraction.tex`, proof of `con:one-step`:
"`∫_0^t (t − u)|r(u)| du ≤ a t²/2 + …`". In the discrete weighted inequality the bound `|R(y)| ≤ a F y` at
`y = ⌊x/n⌋` produces the main term `Σ_{n≤x} u_n F⌊x/n⌋`; here it is compared with `x u_x²/2`:

* `dl_ge`: `⌊F/m⌋ ≤ Δ_m` exactly, `F = L!`, `Km ≤ L` (`HarmonicLogSum.inc_lower`);
* `fq_le`: `F ⌊x/m⌋ ≤ x ⌊F/m⌋` exactly, since `m ∣ L!` for `m ≤ L`;
* `main_term`: `2 Σ_{2≤m≤M+1} u_m F⌊x/m⌋ ≤ x (u_{M+1}² + 2F²)` (`HarmonicHalfSquare.half_square`, `dd_le`).
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.ContractionMain

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.HarmonicLogSquareSum (U)
open LeanProofs.IPRA.AnalyticNumberTheory.HarmonicHalfSquare (dlB u2B udB ddB Dl dl_at u2_at ud_at half_square dd_le)
open LeanProofs.IPRA.Probability.Lotus (cmB)
open LeanProofs.IPRA.Probability.Independence (cm_pt)
open LeanProofs.IPRA.Analysis.Products (fact)

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- `⌊F/(j+2)⌋ ≤ Δ_{j+2}`. -/
theorem dl_ge {j K L : PTm n} (hK : Γ ⊢[PRAAx] le one K) (hL : Γ ⊢[PRAAx] le (K * succ (succ j)) L) :
    Γ ⊢[PRAAx] le (quo (fact L) (succ (succ j))) (Dl j K (fact L)) :=
  HarmonicLogSum.increment_lower (pos_of_lt_zero hK) hL

/-- `F ⌊x/m⌋ ≤ x ⌊F/m⌋` for `1 ≤ m ≤ L`. -/
theorem fq_le {m x L : PTm n} (hm : Γ ⊢[PRAAx] m ≐ succ (pred m)) (hmL : Γ ⊢[PRAAx] le m L) :
    Γ ⊢[PRAAx] le (fact L * quo x m) (x * quo (fact L) m) := by
  have ef := natEq ((fact_quo (le_congr hm (.eqRefl _) hmL)).eqTrans
    (congrMul hm.eqSymm (congrAp2 quoF (.eqRefl _) hm.eqSymm)))
  have hdm := Division.mul_quo_le (x := x) hm
  have q := le_scale (quo (fact L) m) hdm
  ipra_le sl q with 𝔞 (quo x m) * ef

/-- `u_{j+2} · F⌊x/(j+2)⌋` over `0 = j`, `1 = (x, (K, F))`. -/
def mtB : PTm 2 := Syn.subst ![var 0, sndT (var 1)] u2B * (sndT (sndT (var 1)) * quo (fstT (var 1)) (succ (succ (var 0))))

theorem inst2_mtB (j z : PTm n) :
    inst2 mtB j z = inst2 u2B j (sndT z) * (sndT (sndT z) * quo (fstT z) (succ (succ j))) := by
  simp only [inst2, mtB, PTm.subst_mul, subst_reindex2]; simp

theorem mt_at (j x K L : PTm n) :
    Γ ⊢[PRAAx] inst2 mtB j (pairT x (pairT K (fact L))) ≐
      U (succ (succ j)) K (fact L) * (fact L * quo x (succ (succ j))) := by
  rw [inst2_mtB]
  exact congrMul ((congrInst2 u2B (.eqRefl _) (snd_pair _ _)).eqTrans (u2_at _ _ _))
    (congrMul (Prf.sndE (snd_pair _ _)) (congrAp2 quoF (fst_pair _ _) (.eqRefl _)))

/-- The factorial-scaled quotient is bounded by the harmonic increment times the dividend. -/
theorem floor_le_increment {j x K L : PTm n}
    (hK : Γ ⊢[PRAAx] le one K) (hL : Γ ⊢[PRAAx] le (K * succ (succ j)) L) :
    Γ ⊢[PRAAx] le (fact L * quo x (succ (succ j))) (x * Dl j K (fact L)) := by
  have hcut := HarmonicLogSum.index_le_of_scaled_le hK hL
  exact le_trans (fq_le (Common.succ_pos _) hcut) (le_scale x (dl_ge hK hL))

private theorem mt_scaled_pt {j x K L : PTm n} (hK : Γ ⊢[PRAAx] le one K)
    (hL : Γ ⊢[PRAAx] le (K * succ (succ j)) L) :
    Γ ⊢[PRAAx] le (inst2 mtB j (pairT x (pairT K (fact L)))) (x * inst2 udB j (pairT K (fact L))) := by
  refine le_congr (mt_at _ _ _ _).eqSymm (congrMul (.eqRefl _) (ud_at _ _ _)).eqSymm ?_
  ipra_le sl (le_scale (U (succ (succ j)) K (fact L)) (floor_le_increment (x := x) hK hL))

theorem mt_pt {j x K L : PTm n} (hK : Γ ⊢[PRAAx] le one K) (hL : Γ ⊢[PRAAx] le (K * succ (succ j)) L) :
    Γ ⊢[PRAAx] le (inst2 mtB j (pairT x (pairT K (fact L)))) (inst2 (cmB udB) j (pairT x (pairT K (fact L)))) :=
  le_congr (.eqRefl _) (cm_pt _ _ _ _).eqSymm (mt_scaled_pt hK hL)

/-- `2 Σ_{2≤m≤M+1} u_m F⌊x/m⌋ ≤ x (u_{M+1}² + 2F²)` for `K ≥ 1`, `K(M+1) ≤ L`. -/
theorem main_term {M x K L : PTm n} (hK : Γ ⊢[PRAAx] le one K) (hL : Γ ⊢[PRAAx] le (K * succ M) L) :
    Γ ⊢[PRAAx] le (two * ap2 (sumF mtB) M (pairT x (pairT K (fact L))))
      (x * (U (succ M) K (fact L) * U (succ M) K (fact L) + two * (fact L * fact L))) := by
  have hK' := Order.shift_one_le hK
  have hL' : (Γ.map Fm.shift) ⊢[PRAAx] le (Syn.shift K * succ (Syn.shift M)) (Syn.shift L) := by
    simpa [Syn.shift] using Order.shift_le hL
  have p := sum_le_lin1 (Γ := Γ) mtB udB one x (pairT x (pairT K (fact L))) (pairT K (fact L)) M
    (.allI (.impI (by
      simp only [shift_pairT, shift_fact', show Syn.shift (one : PTm n) = one by simp [Syn.shift]]
      have hv : (lt (var 0) (Syn.shift M) :: Γ.map Fm.shift) ⊢[PRAAx] le (succ (succ (var 0))) (succ (Syn.shift M)) :=
        Order.succ_le_succ Prf.hyp0
      exact le_congr (one_mul _).eqSymm (.eqRefl _) (mt_scaled_pt hK'.wk (le_trans (le_scale _ hv) hL'.wk)))))
  have h := natEq (half_square (Γ := Γ) M K (fact L))
  have d := dd_le (Γ := Γ) M (fact L) hK
  ipra_le 2 * sl p + 𝔞 x * sl d with 𝔞 x * h

end LeanProofs.IPRA.AnalyticNumberTheory.ContractionMain
