import IPRADerivations.AnalyticNumberTheory.PrimeNumberTheorem.Contraction.BlockDispatch

/-!
# The finite block deficit (`pnt_ipra_constructive_2026-11-14`, Lemma `con:deficit`)

Packet: `analytic-number-theory/pnt_ipra_constructive_2026-11-14`, `contraction.tex`, Lemma `con:deficit` (Finite
block deficit): "Suppose `ε ≤ a ≤ 4` and `|r(t)| ≤ a` throughout a block `[s, s + H]` … Then
`∫_s^{s+H} (a − |r(t)|) dt ≥ 1/(64q²)`. The proof needs only finitely many comparisons of rational numbers."

The block is `D₁ < d ≤ D₂` with midpoint `D_h`; both halves have harmonic length `≥ F H₀`; the stage bound
`D|ψ(m) − Fm| ≤ AFm` holds on the block; `1 ≤ A ≤ 4D` and `16 D A H₀ ≥ 3A² + 384D²`. Then (`block_deficit`)

  `3 A² F x ≤ 48 D Σ_{D₁<d≤D₂} g + 100 A D F (D₂ + ⌊x/D₁⌋)`,  `g = AQ ∸ D|P − Q|`,

by three cases read from bounded searches: no high sample on the upper half (`case_A`), no low sample on the lower
half (`case_B`), or both, when `CrossingSearch.crossing` gives the crossing pair (`case_C_core`, with the interior
hypothesis `interior`).
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.BlockDeficitMain

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Harmonic (S)
open LeanProofs.IPRA.AnalyticNumberTheory.BlockTests (four hiB loB)
open LeanProofs.IPRA.AnalyticNumberTheory.BlockDeficit (gzB OnBlock stg Pm Qm Bs')
open LeanProofs.IPRA.AnalyticNumberTheory.BlockCases (case_A case_B block_mono)
open LeanProofs.IPRA.AnalyticNumberTheory.BlockCross (case_C_core)
open LeanProofs.IPRA.AnalyticNumberTheory.BlockDispatch (off_at mid_fail hi_pass lo_pass onblock_A onblock_B Pl Psh)
open LeanProofs.IPRA.Foundations.BoundedReflection (exB wit ex_cases ex_elim)
open LeanProofs.IPRA.Foundations.CrossingSearch (uT vT crossing between_not_high between_not_low u_ge ne_transport)
open LeanProofs.IPRA.Analysis.Products (fact)

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The crossing searches run from the base `D₁ + 1`. -/
abbrev PP (x D₁ D₂ A Ds K L : PTm n) : PTm n := pairT (succ D₁) (Pl x D₁ D₂ A Ds K L)

section Interior

variable {x D₁ D₂ A Ds K L i0 j0 : PTm n}

theorem shift_du : Syn.shift (succ D₁ + uT (offB loB) (offB hiB) i0 j0 (PP x D₁ D₂ A Ds K L)) =
    succ (Syn.shift D₁) + uT (offB loB) (offB hiB) (Syn.shift i0) (Syn.shift j0) (Syn.shift (PP x D₁ D₂ A Ds K L)) := by
  simp [Syn.shift]

theorem shift_dv : Syn.shift (pred (succ D₁ + vT (offB hiB) i0 j0 (PP x D₁ D₂ A Ds K L))) =
    pred (succ (Syn.shift D₁) + vT (offB hiB) (Syn.shift i0) (Syn.shift j0) (Syn.shift (PP x D₁ D₂ A Ds K L))) := by
  simp [Syn.shift]

theorem shift_pp : Syn.shift (PP x D₁ D₂ A Ds K L) = pairT (succ (Syn.shift D₁)) (Psh x D₁ D₂ A Ds K L) := by
  simp [Syn.shift, PP, Pl, Psh, BlockSums.Y]

/-- The binder context of the interior block. -/
abbrev ICtx (x D₁ D₂ A Ds K L i0 j0 : PTm n) (Γ : List (Fm PTm n)) : List (Fm PTm (n + 1)) :=
  le (var 0) (Syn.shift (pred (succ D₁ + vT (offB hiB) i0 j0 (PP x D₁ D₂ A Ds K L)))) ::
    lt (Syn.shift (succ D₁ + uT (offB loB) (offB hiB) i0 j0 (PP x D₁ D₂ A Ds K L))) (var 0) ::
    lt (var 0) (Syn.shift (succ x)) :: Γ.map Fm.shift

/-- Between the crossing samples neither test passes: `2D|P − Q| ≤ AQ` on the interior block. -/
theorem interior (hi0 : Γ ⊢[PRAAx] neg (inst2 (offB loB) i0 (PP x D₁ D₂ A Ds K L) ≐ zero)) :
    Γ ⊢[PRAAx] OnBlock x (succ D₁ + uT (offB loB) (offB hiB) i0 j0 (PP x D₁ D₂ A Ds K L))
      (pred (succ D₁ + vT (offB hiB) i0 j0 (PP x D₁ D₂ A Ds K L)))
      (le (two * (Syn.shift Ds * absd (Pm x K L) (Qm x L))) (Syn.shift A * Qm x L)) := by
  have hi0' : (Γ.map Fm.shift) ⊢[PRAAx]
      neg (inst2 (offB loB) (Syn.shift i0) (Syn.shift (PP x D₁ D₂ A Ds K L)) ≐ zero) := by
    simpa [Fm.shift, Syn.shift, subst_inst2] using hi0.shift
  refine .allI (.impI (.impI (.impI ?_)))
  let Δ := ICtx x D₁ D₂ A Ds K L i0 j0 Γ
  let d : PTm (n + 1) := var 0
  let base := succ (Syn.shift D₁)
  let layout := Syn.shift (PP x D₁ D₂ A Ds K L)
  let u := uT (offB loB) (offB hiB) (Syn.shift i0) (Syn.shift j0) layout
  let v := vT (offB hiB) (Syn.shift i0) (Syn.shift j0) layout
  let offset := monus d base
  let start := succ D₁ + uT (offB loB) (offB hiB) i0 j0 (PP x D₁ D₂ A Ds K L)
  let stop := pred (succ D₁ + vT (offB hiB) i0 j0 (PP x D₁ D₂ A Ds K L))
  have readLower : Syn.shift start = base + u := shift_du
  have readUpper : Syn.shift stop = pred (base + v) := shift_dv
  have lower : Δ ⊢[PRAAx] lt (base + u) d := by
    rw [← readLower]
    exact Prf.hyp1
  have upper : Δ ⊢[PRAAx] le d (pred (base + v)) := by
    rw [← readUpper]
    exact Prf.hyp0
  have idx : Δ ⊢[PRAAx] d ≐ base + offset :=
    eq_add_of_le (le_trans (le_add_right base u) (le_of_lt lower))
  have predUpper := (congrPred (succ_add (Γ := Δ) (Syn.shift D₁) v)).eqTrans (pred_succ _)
  have upper' : Δ ⊢[PRAAx] lt d (base + v) :=
    lt_congr (.eqRefl _) (succ_add _ _).eqSymm (Order.lt_succ_of_le (le_congr (.eqRefl _) predUpper upper))
  have cancelBase {a b : PTm (n + 1)} (h : Δ ⊢[PRAAx] lt (base + a) (base + b)) :
      Δ ⊢[PRAAx] lt a b :=
    le_of_add_le_add_right (le_congr
      ((congrSucc (add_comm base a)).eqTrans (succ_add a base).eqSymm) (add_comm base b) h)
  have hu := cancelBase (lt_congr (.eqRefl _) idx lower)
  have hv := cancelBase (lt_congr idx (.eqRefl _) upper')
  have ug : Δ ⊢[PRAAx] le (Syn.shift i0) u :=
    (u_ge (offB loB) (offB hiB) (j0 := Syn.shift j0) hi0').wk.wk.wk
  have noHigh := between_not_high (offB loB) (offB hiB) hi0'.wk.wk.wk hu hv
  have noLow := between_not_low (offB hiB) (lt_of_le_of_lt ug hu) hv
  have readLayout : layout = pairT base (Psh x D₁ D₂ A Ds K L) := shift_pp
  have readTest (g : PTm 2) (h : Δ ⊢[PRAAx] inst2 (offB g) offset layout ≐ zero) :
      Δ ⊢[PRAAx] inst2 g d (Psh x D₁ D₂ A Ds K L) ≐ zero := by
    rw [readLayout] at h
    exact ((congrInst2 g idx (.eqRefl _)).eqTrans (off_at g _ _ _).eqSymm).eqTrans h
  exact mid_fail (readTest hiB noLow) (readTest loB noHigh)

end Interior

section Main

variable {x D₁ Dh D₂ A Ds K L H0 : PTm n}

/-- The common conclusion. -/
abbrev Concl (x D₁ D₂ A Ds K L : PTm n) : Fm PTm n :=
  le (num 3 * (A * (A * (fact L * x))))
    (num 48 * (Ds * Bs' gzB x D₁ D₂ A Ds K L) + num 100 * (A * (Ds * (fact L * (D₂ + quo x D₁)))))

private theorem widen_half_bound {E₁ E₂ : PTm n}
    (left : Γ ⊢[PRAAx] le D₁ E₁) (right : Γ ⊢[PRAAx] le E₂ D₂) (span : Γ ⊢[PRAAx] le E₁ E₂)
    (bound : Γ ⊢[PRAAx] le (num 3 * (A * (A * (fact L * x))))
      (num 48 * (Ds * Bs' gzB x E₁ E₂ A Ds K L) + num 16 * (A * (Ds * (fact L * E₂))))) :
    Γ ⊢[PRAAx] Concl x D₁ D₂ A Ds K L := by
  have mass := block_mono (A := A) (Ds := Ds) (K := K) (L := L) (x := x) left right span
  ipra_le sl bound + 48 * 𝔞 Ds * sl mass + 16 * 𝔞 A * 𝔞 Ds * 𝔞 (fact L) * sl right +
    84 * 𝔞 A * 𝔞 Ds * 𝔞 (fact L) * 𝔞 D₂ + 100 * 𝔞 A * 𝔞 Ds * 𝔞 (fact L) * 𝔞 (quo x D₁)

theorem blk_A (h1 : Γ ⊢[PRAAx] le one D₁) (h1h : Γ ⊢[PRAAx] le D₁ Dh) (hh2 : Γ ⊢[PRAAx] le Dh D₂)
    (h2x : Γ ⊢[PRAAx] le D₂ x) (h2L : Γ ⊢[PRAAx] le D₂ L) (hK1 : Γ ⊢[PRAAx] le one K)
    (hPKh : Γ ⊢[PRAAx] le (quo x Dh) K) (hPK2 : Γ ⊢[PRAAx] le (quo x D₂) K)
    (hNNh : Γ ⊢[PRAAx] le (K * pw (quo x Dh) (quo x Dh)) L) (hNN2 : Γ ⊢[PRAAx] le (K * pw (quo x D₂) (quo x D₂)) L)
    (hKx : Γ ⊢[PRAAx] le (K * x) L) (hP : Γ ⊢[PRAAx] le (K * pw two (two * (two * x))) L)
    (hSa : Γ ⊢[PRAAx] le (S Dh (fact L) + fact L * H0) (S D₂ (fact L)))
    (hH0 : Γ ⊢[PRAAx] le (num 3 * (A * A) + num 384 * (Ds * Ds)) (num 16 * (Ds * (A * H0))))
    (hst : Γ ⊢[PRAAx] OnBlock x D₁ D₂ (stg x A Ds K L))
    (hz : Γ ⊢[PRAAx] exB (offB hiB) (monus D₂ Dh) (pairT (succ Dh) (Pl x D₁ D₂ A Ds K L)) ≐ zero) :
    Γ ⊢[PRAAx] Concl x D₁ D₂ A Ds K L :=
  widen_half_bound h1h (le_refl _) hh2
    (case_A (le_trans h1 h1h) hh2 h2x h2L hK1 hPKh hPK2 hNNh hNN2 hKx hP hSa hH0 (onblock_A h1h hst hz))

theorem blk_B (h1 : Γ ⊢[PRAAx] le one D₁) (h1h : Γ ⊢[PRAAx] le D₁ Dh) (hh2 : Γ ⊢[PRAAx] le Dh D₂)
    (h2x : Γ ⊢[PRAAx] le D₂ x) (h2L : Γ ⊢[PRAAx] le D₂ L) (hK1 : Γ ⊢[PRAAx] le one K)
    (hPK1 : Γ ⊢[PRAAx] le (quo x D₁) K) (hPKh : Γ ⊢[PRAAx] le (quo x Dh) K)
    (hNN1 : Γ ⊢[PRAAx] le (K * pw (quo x D₁) (quo x D₁)) L) (hNNh : Γ ⊢[PRAAx] le (K * pw (quo x Dh) (quo x Dh)) L)
    (hKx : Γ ⊢[PRAAx] le (K * x) L) (hP : Γ ⊢[PRAAx] le (K * pw two (two * (two * x))) L)
    (hSb : Γ ⊢[PRAAx] le (S D₁ (fact L) + fact L * H0) (S Dh (fact L)))
    (hH0 : Γ ⊢[PRAAx] le (num 3 * (A * A) + num 384 * (Ds * Ds)) (num 16 * (Ds * (A * H0))))
    (hst : Γ ⊢[PRAAx] OnBlock x D₁ D₂ (stg x A Ds K L))
    (hz : Γ ⊢[PRAAx] exB (offB loB) (monus Dh D₁) (pairT (succ D₁) (Pl x D₁ D₂ A Ds K L)) ≐ zero) :
    Γ ⊢[PRAAx] Concl x D₁ D₂ A Ds K L :=
  widen_half_bound (le_refl _) hh2 h1h
    (case_B h1 h1h (le_trans hh2 h2x) (le_trans hh2 h2L) hK1 hPK1 hPKh hNN1 hNNh hKx hP hSb hH0
      (onblock_B hh2 hst hz))

theorem blk_C (h1 : Γ ⊢[PRAAx] le one D₁) (h1h : Γ ⊢[PRAAx] le D₁ Dh) (hh2 : Γ ⊢[PRAAx] le Dh D₂)
    (h2x : Γ ⊢[PRAAx] le D₂ x) (h2L : Γ ⊢[PRAAx] le D₂ L) (hK1 : Γ ⊢[PRAAx] le one K)
    (hP : Γ ⊢[PRAAx] le (K * pw two (two * (two * x))) L)
    (hA1 : Γ ⊢[PRAAx] le one A) (hA4 : Γ ⊢[PRAAx] le A (two * (two * Ds)))
    (hzh : Γ ⊢[PRAAx] exB (offB hiB) (monus D₂ Dh) (pairT (succ Dh) (Pl x D₁ D₂ A Ds K L)) ≐ one)
    (hzl : Γ ⊢[PRAAx] exB (offB loB) (monus Dh D₁) (PP x D₁ D₂ A Ds K L) ≐ one) :
    Γ ⊢[PRAAx] Concl x D₁ D₂ A Ds K L := by
  let layout := Pl x D₁ D₂ A Ds K L
  let search := PP x D₁ D₂ A Ds K L
  let i := wit (offB loB) (monus Dh D₁) search
  let w := wit (offB hiB) (monus D₂ Dh) (pairT (succ Dh) layout)
  let j := monus Dh D₁ + w
  let u := uT (offB loB) (offB hiB) i j search
  let v := vT (offB hiB) i j search
  have high := ex_elim (offB hiB) hzh
  have low := ex_elim (offB loB) hzl
  have sameDivisor : Γ ⊢[PRAAx] succ Dh + w ≐ succ D₁ + j := by
    dsimp only [j]
    ipra_lc natEq (eq_add_of_le h1h)
  have atHigh : Γ ⊢[PRAAx] neg (inst2 (offB hiB) j search ≐ zero) :=
    ne_transport ((off_at _ _ _ _).eqTrans ((congrInst2 hiB sameDivisor (.eqRefl _)).eqTrans (off_at _ _ _ _).eqSymm))
      high.andE₂
  have ordered : Γ ⊢[PRAAx] lt i j := lt_of_lt_of_le low.andE₁ (le_add_right _ _)
  have cr := crossing (offB loB) (offB hiB) low.andE₂ atHigh ordered
  have lo := lo_pass (ne_transport (off_at _ _ _ _) cr.andE₁.andE₁)
  have hi := hi_pass (ne_transport (off_at _ _ _ _) cr.andE₁.andE₂)
  have first : Γ ⊢[PRAAx] le D₁ (succ D₁ + u) := le_trans (le_succ_self D₁) (le_add_right (succ D₁) u)
  have between : Γ ⊢[PRAAx] lt (succ D₁ + u) (succ D₁ + v) :=
    le_congr (add_succ (succ D₁) u) (.eqRefl _)
      (add_le_add_left (succ D₁) cr.andE₂.andE₂.andE₁)
  have vLe : Γ ⊢[PRAAx] le v j := cr.andE₂.andE₂.andE₂
  have wLt : Γ ⊢[PRAAx] lt w (monus D₂ Dh) := high.andE₁
  have last : Γ ⊢[PRAAx] le (succ D₁ + v) D₂ := by
    dsimp only [j] at vLe
    ipra_le sl vLe + sl wLt with natEq (eq_add_of_le hh2) + natEq (eq_add_of_le h1h)
  exact case_C_core h1 first between last h2x h2L hK1 hP hA1 hA4 lo hi (interior (j0 := j) low.andE₂)

/-- Lemma `con:deficit`, finitely: `3 A² F x ≤ 48 D Σ_{D₁<d≤D₂} g + 100 A D F (D₂ + ⌊x/D₁⌋)`. -/
theorem block_deficit (h1 : Γ ⊢[PRAAx] le one D₁) (h1h : Γ ⊢[PRAAx] le D₁ Dh) (hh2 : Γ ⊢[PRAAx] le Dh D₂)
    (h2x : Γ ⊢[PRAAx] le D₂ x) (h2L : Γ ⊢[PRAAx] le D₂ L) (hK1 : Γ ⊢[PRAAx] le one K)
    (hPK1 : Γ ⊢[PRAAx] le (quo x D₁) K) (hPKh : Γ ⊢[PRAAx] le (quo x Dh) K) (hPK2 : Γ ⊢[PRAAx] le (quo x D₂) K)
    (hNN1 : Γ ⊢[PRAAx] le (K * pw (quo x D₁) (quo x D₁)) L) (hNNh : Γ ⊢[PRAAx] le (K * pw (quo x Dh) (quo x Dh)) L)
    (hNN2 : Γ ⊢[PRAAx] le (K * pw (quo x D₂) (quo x D₂)) L)
    (hKx : Γ ⊢[PRAAx] le (K * x) L) (hP : Γ ⊢[PRAAx] le (K * pw two (two * (two * x))) L)
    (hA1 : Γ ⊢[PRAAx] le one A) (hA4 : Γ ⊢[PRAAx] le A (two * (two * Ds)))
    (hSa : Γ ⊢[PRAAx] le (S Dh (fact L) + fact L * H0) (S D₂ (fact L)))
    (hSb : Γ ⊢[PRAAx] le (S D₁ (fact L) + fact L * H0) (S Dh (fact L)))
    (hH0 : Γ ⊢[PRAAx] le (num 3 * (A * A) + num 384 * (Ds * Ds)) (num 16 * (Ds * (A * H0))))
    (hst : Γ ⊢[PRAAx] OnBlock x D₁ D₂ (stg x A Ds K L)) :
    Γ ⊢[PRAAx] Concl x D₁ D₂ A Ds K L := by
  refine .orE (ex_cases (offB hiB) (monus D₂ Dh) (pairT (succ Dh) (Pl x D₁ D₂ A Ds K L))) ?_ ?_
  · exact blk_A h1.wk h1h.wk hh2.wk h2x.wk h2L.wk hK1.wk hPKh.wk hPK2.wk hNNh.wk hNN2.wk hKx.wk hP.wk hSa.wk hH0.wk
      hst.wk Prf.hyp0
  · refine .orE (ex_cases (offB loB) (monus Dh D₁) (PP x D₁ D₂ A Ds K L)) ?_ ?_
    · exact blk_B h1.wk.wk h1h.wk.wk hh2.wk.wk h2x.wk.wk h2L.wk.wk hK1.wk.wk hPK1.wk.wk hPKh.wk.wk hNN1.wk.wk
        hNNh.wk.wk hKx.wk.wk hP.wk.wk hSb.wk.wk hH0.wk.wk hst.wk.wk Prf.hyp0
    · exact blk_C h1.wk.wk h1h.wk.wk hh2.wk.wk h2x.wk.wk h2L.wk.wk hK1.wk.wk hP.wk.wk hA1.wk.wk hA4.wk.wk
        Prf.hyp1 Prf.hyp0

end Main

end LeanProofs.IPRA.AnalyticNumberTheory.BlockDeficitMain
