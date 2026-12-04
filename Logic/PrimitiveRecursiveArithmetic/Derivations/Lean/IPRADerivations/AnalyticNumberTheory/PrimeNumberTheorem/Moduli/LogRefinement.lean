import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SumReindex
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.Elementary.HarmonicUpper
import IPRADerivations.Foundations.AuxiliaryEnvelope
import IPRADerivations.Core.BlockSum
import IPRADerivations.Core.OrderCertificates

/-!
# Refinement of the rational logarithm intervals (`pnt_ipra_constructive_2026-11-14`)

Packet: `analytic-number-theory/pnt_ipra_constructive_2026-11-14`, `pnt_ipra.tex`, §"Rational
logarithm intervals": "For positive integers `a ≥ b` and `M ≥ 1`, define `λ_M(a/b) = H_{Ma} − H_{Mb}`.
… `λ_M(a/b)` is the right rectangle sum for `1/t` on `[b, a]` with mesh `1/M`; its upper rectangle sum
is `λ_M(a/b) + 1/(Mb) − 1/(Ma)`. Refinement nests these intervals. … Thus their consistency and width
are bounded rational inequalities, proved without presupposing a real logarithm."

This module derives the nesting under refinement of the mesh `1/M` to `1/(MK)`:

  `λ_M(a/b) ≤ λ_{MK}(a/b) ≤ λ_M(a/b) + 1/(Mb) − 1/(Ma)`.

With `c₀ = Mb = c₁ + 1`, `T = Ma − Mb` and the common denominator `F = L!` for `L ≥ MKa`, every harmonic
number `H_m` with `m ≤ L` is `S(m, F)/F` exactly (`S(m, F) = Σ_{i<m} ⌊F/(i+1)⌋`, `Harmonic.S`), and the
two inequalities are (`log_refine`, `refine_closed`)

  `S(c₀ + T) + S(Kc₀) ≤ S(K(c₀ + T)) + S(c₀)`        (`λ_M ≤ λ_{MK}`),
  `S(K(c₀ + T)) + S(c₁) ≤ S(Kc₀) + S(c₁ + T)`        (`λ_{MK} ≤ H_{Ma−1} − H_{Mb−1}`).

The proof splits the fine sum into the blocks `Σ_{i<K} 1/(Kc + i + 1)` (`blk`) and bounds each block by
its endpoint values, `1/(c+1) ≤ blk ≤ 1/c` (`block_lower`, `block_upper`), then compares the
finite sums of fine and coarse terms. The lower block
bound uses that `K(c+1)` divides `F` (`Primes.dvd_fact`); the upper one holds for every `F`.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.LogRefinement

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Harmonic (S hB inst2_h quo_anti)
open LeanProofs.IPRA.AnalyticNumberTheory.HarmonicUpper (tail_at tail_term_upper tail_sum_upper)
open LeanProofs.IPRA.Analysis.Products (fact)

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Small tools -/

theorem pos_of_eq {t e : PTm n} (h : Γ ⊢[PRAAx] t ≐ succ e) : Γ ⊢[PRAAx] t ≐ succ (pred t) :=
  h.eqTrans (congrSucc ((pred_succ e).eqSymm.eqTrans (congrPred h.eqSymm)))

/-- `⌊x / B⌋ = u` when `x = B u`, `B ≥ 1`. -/
theorem quo_mul {x B u : PTm n} (hB : Γ ⊢[PRAAx] B ≐ succ (pred B)) (h : Γ ⊢[PRAAx] x ≐ B * u) :
    Γ ⊢[PRAAx] quo x B ≐ u :=
  Division.quo_eq_mul hB h

/-- The constant body `fst y` in `(i, y)`. -/
abbrev cstB : PTm 2 := fstT (var 1)

/-- `N L ≤ Σ_{i<N} f(i, x)` when every term is at least `L`. -/
alias const_le_sum := LeanProofs.IPRA.uniform_bound_le_sum

theorem shift_eq {a b N : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) :
    (lt (var 0) (Syn.shift N) :: Γ.map Fm.shift) ⊢[PRAAx] Syn.shift a ≐ Syn.shift b :=
  (LeanProofs.IPRA.Order.shift_eq h).wk

/-! ## Blocks -/

/-- The block `Σ_{i<K} ⌊F/(Kc + i + 1)⌋`, i.e. `F Σ_{i<K} 1/(Kc + i + 1)`. -/
abbrev blk (K c F : PTm n) : PTm n := ap2 (sumF (offB hB)) K (pairT (K * c) F)

theorem inst2_blk (i K c F : PTm n) :
    Γ ⊢[PRAAx] inst2 (offB hB) i (pairT (K * c) F) ≐ quo F (succ (K * c + i)) :=
  tail_at i (K * c) F

/-- `S(K(c + 1)) = S(Kc) + blk(c)`. -/
theorem S_block (K c F : PTm n) : Γ ⊢[PRAAx] S (K * succ c) F ≐ S (K * c) F + blk K c F := by
  have eK : Γ ⊢[PRAAx] K * succ c ≐ K * c + K := by ipra_ring
  exact (congrAp2 (sumF hB) eK (.eqRefl _)).eqTrans (sum_split hB (K * c) K F)

/-- A term of the block is at most `⌊F/(Kc + 1)⌋`. -/
theorem blk_point_upper (i K c F : PTm n) :
    Γ ⊢[PRAAx] le (inst2 (offB hB) i (pairT (K * c) F)) (quo F (succ (K * c))) :=
  le_congr (inst2_blk i K c F).eqSymm (.eqRefl _)
    (tail_term_upper (K * c) i F)

/-- `blk(c) ≤ ⌊F/c⌋` for `c ≥ 1`. -/
theorem block_upper {K c F : PTm n} (hc : Γ ⊢[PRAAx] c ≐ succ (pred c)) :
    Γ ⊢[PRAAx] le (blk K c F) (quo F c) := by
  refine le_trans (tail_sum_upper (K * c) K F) (le_quo_of_mul_le hc ?_)
  have mq := Division.mul_quo_le (Γ := Γ) (x := F) (.eqRefl (succ (K * c)))
  ipra_le sl mq + 𝔞 (quo F (succ (K * c)))

/-- A term of the block is at least `⌊F/(K(c + 1))⌋`. -/
theorem blk_point_lower {i K c F u : PTm n} (hi : Γ ⊢[PRAAx] lt i K) (hu : Γ ⊢[PRAAx] quo F (K * succ c) ≐ u) :
    Γ ⊢[PRAAx] le u (inst2 (offB hB) i (pairT (K * c) F)) := by
  refine le_congr hu (inst2_blk i K c F).eqSymm (quo_anti (Common.succ_pos _) ?_)
  ipra_le sl hi

/-- `⌊F/(c + 1)⌋ ≤ blk(c)` when `F = K(c + 1) u`, `K ≥ 1`. -/
theorem block_lower {K c F u : PTm n} (hK : Γ ⊢[PRAAx] K ≐ succ (pred K)) (hF : Γ ⊢[PRAAx] F ≐ K * succ c * u) :
    Γ ⊢[PRAAx] le (quo F (succ c)) (blk K c F) := by
  have hd : Γ ⊢[PRAAx] K * succ c ≐ succ (pred (K * succ c)) := by
    refine pos_of_eq (e := pred K * succ c + c) ((congrMul hK (.eqRefl _)).eqTrans ?_)
    ipra_ring
  have hu : Γ ⊢[PRAAx] quo F (K * succ c) ≐ u := quo_mul hd hF
  have hq : Γ ⊢[PRAAx] quo F (succ c) ≐ K * u := by
    refine quo_mul (Common.succ_pos _) (hF.eqTrans ?_)
    ipra_ring
  refine le_congr hq.eqSymm (.eqRefl _) (const_le_sum (offB hB) (.allI (.impI ?_)))
  rw [show Syn.shift (pairT (K * c) F) = pairT (Syn.shift K * Syn.shift c) (Syn.shift F) by simp [Syn.shift]]
  refine blk_point_lower Prf.hyp0 ?_
  have s := shift_eq (N := K) hu
  rw [show Syn.shift (quo F (K * succ c)) = quo (Syn.shift F) (Syn.shift K * succ (Syn.shift c)) by
    simp [Syn.shift]] at s
  exact s

/-- The lower block estimate with the common factorial denominator. -/
theorem block_lower_fact {K c L : PTm n} (hK : Γ ⊢[PRAAx] K ≐ succ (pred K))
    (hL : Γ ⊢[PRAAx] le (K * succ c) L) : Γ ⊢[PRAAx] le (quo (fact L) (succ c)) (blk K c (fact L)) := by
  have hd := pos_mul' hK (Common.succ_pos c)
  exact block_lower hK (eq_of_dvd' hd (dvd_congr_left hd.eqSymm (dvd_fact (le_congr hd (.eqRefl _) hL))))

private theorem mesh_sum (c t K F : PTm n) : Γ ⊢[PRAAx]
    S (K * (c + t)) F ≐ S (K * c) F +
      ap2 (sumF (offB (BlockSum.blkB hB))) t (pairT c (pairT K F)) := by
  have regroup (i : PTm n) := (congrAp2 (Γ := Γ) (sumF hB) (mul_comm K i) (.eqRefl F)).eqTrans
    (BlockSum.block_sum hB i K F)
  exact (regroup (c + t)).eqTrans ((sum_split _ c t _).eqTrans (congrAdd (regroup c).eqSymm (.eqRefl _)))

private theorem mesh_at (i c K F : PTm n) : Γ ⊢[PRAAx]
    inst2 (offB (BlockSum.blkB hB)) i (pairT c (pairT K F)) ≐ blk K (c + i) F :=
  (inst2_offB_pair _ i c _).eqTrans ((BlockSum.blk_at hB (c + i) K F).eqTrans
    (congrAp2 _ (.eqRefl _) (congrPairT (mul_comm _ _) (.eqRefl _))))

/-! ## The upper inequality -/

/-- `S(K(c₁ + 1 + t)) + S(c₁) ≤ S(K(c₁ + 1)) + S(c₁ + t)`. -/
def upInv (t c₁ K F : PTm n) : Fm PTm n :=
  le (S (K * (succ c₁ + t)) F + S c₁ F) (S (K * succ c₁) F + S (c₁ + t) F)

ipra_subst upInv [subst_ap2]

theorem up_base (c₁ K F : PTm n) : Γ ⊢[PRAAx] upInv zero c₁ K F :=
  le_congr (congrAdd (congrAp2 (sumF hB) (congrMul (.eqRefl _) (add_zero _)).eqSymm (.eqRefl _)) (.eqRefl _))
    (congrAdd (.eqRefl _) (congrAp2 (sumF hB) (add_zero _).eqSymm (.eqRefl _))) (le_refl _)

theorem up_all (t c₁ K F : PTm n) : Γ ⊢[PRAAx] upInv t c₁ K F := by
  have pointwise := sum_le_params (Γ := Γ) (offB (BlockSum.blkB hB)) (offB hB)
    (pairT (succ c₁) (pairT K F)) (pairT c₁ F) t (.allI (.impI (by
      simp only [shift_pairT, show Syn.shift (succ c₁) = succ (Syn.shift c₁) by simp [Syn.shift]]
      refine le_congr (mesh_at _ _ _ _).eqSymm (tail_at _ _ _).eqSymm ?_
      exact le_congr (.eqRefl _) (congrAp2 quoF (.eqRefl _) (succ_add _ _))
        (block_upper (pos_of_eq (succ_add _ _))))))
  unfold upInv
  ipra_le sl pointwise with natEq (sum_split hB c₁ t F) - natEq (mesh_sum (succ c₁) t K F)

set_option linter.unusedVariables false in
theorem up_step {t c₁ K F : PTm n} (ih : Γ ⊢[PRAAx] upInv t c₁ K F) : Γ ⊢[PRAAx] upInv (succ t) c₁ K F :=
  up_all (succ t) c₁ K F

/-! ## The lower inequality -/

/-- `t ≤ T → S(c₀ + t) + S(Kc₀) ≤ S(K(c₀ + t)) + S(c₀)`, with `F = L!`. -/
def loInv (t T c₀ K L : PTm n) : Fm PTm n :=
  le t T ⟶ le (S (c₀ + t) (fact L) + S (K * c₀) (fact L)) (S (K * (c₀ + t)) (fact L) + S c₀ (fact L))

ipra_subst loInv [subst_ap2]

theorem loInv_QF (t T c₀ K L : PTm n) : (loInv t T c₀ K L).QF := by
  unfold loInv; exact ⟨le_QF _ _, le_QF _ _⟩

theorem lo_base (T c₀ K L : PTm n) : Γ ⊢[PRAAx] loInv zero T c₀ K L :=
  .impI (le_congr (congrAdd (congrAp2 (sumF hB) (add_zero _).eqSymm (.eqRefl _)) (.eqRefl _))
    ((add_comm _ _).eqTrans
      (congrAdd (congrAp2 (sumF hB) (congrMul (.eqRefl _) (add_zero _)).eqSymm (.eqRefl _)) (.eqRefl _))) (le_refl _))

theorem lo_all {T c₀ K L : PTm n} (hK : Γ ⊢[PRAAx] K ≐ succ (pred K)) (hL : Γ ⊢[PRAAx] le (K * (c₀ + T)) L)
    (t : PTm n) : Γ ⊢[PRAAx] loInv t T c₀ K L := by
  refine .impI ?_
  let Δ := le t T :: Γ
  have hT := LeanProofs.IPRA.Order.shift_le (Prf.hyp0 : Δ ⊢[PRAAx] le t T)
  have hKs := Common.pos_shift (hK.wk : Δ ⊢[PRAAx] _)
  have limit : Δ.map Fm.shift ⊢[PRAAx] le (Syn.shift K * (Syn.shift c₀ + Syn.shift T)) (Syn.shift L) := by
    simpa [Δ, Syn.shift] using LeanProofs.IPRA.Order.shift_le (hL.wk : Δ ⊢[PRAAx] _)
  have pointwise := sum_le_params (Γ := Δ) (offB hB) (offB (BlockSum.blkB hB))
    (pairT c₀ (fact L)) (pairT c₀ (pairT K (fact L))) t (.allI (.impI (by
      simp only [shift_pairT, show Syn.shift (fact L) = fact (Syn.shift L) by simp [Syn.shift]]
      refine le_congr (tail_at _ _ _).eqSymm (mesh_at _ _ _ _).eqSymm ?_
      let E := lt (var 0) (Syn.shift t) :: Δ.map Fm.shift
      have ahead : E ⊢[PRAAx] le (Syn.shift c₀ + succ (var 0)) (Syn.shift c₀ + Syn.shift T) :=
        LeanProofs.IPRA.add_le_add_left _ (le_trans Prf.hyp0 hT.wk)
      exact block_lower_fact hKs.wk
        (le_trans (mul_le_mul_left _ (le_congr (add_succ _ _) (.eqRefl _) ahead)) limit.wk))))
  ipra_le sl pointwise with natEq (mesh_sum c₀ t K (fact L)) - natEq (sum_split hB c₀ t (fact L))

set_option linter.unusedVariables false in
theorem lo_step {t T c₀ K L : PTm n} (hK : Γ ⊢[PRAAx] K ≐ succ (pred K)) (hL : Γ ⊢[PRAAx] le (K * (c₀ + T)) L)
    (ih : Γ ⊢[PRAAx] loInv t T c₀ K L) : Γ ⊢[PRAAx] loInv (succ t) T c₀ K L :=
  lo_all hK hL (succ t)

/-! ## The nesting -/

/-- `λ_M(a/b) ≤ λ_{MK}(a/b) ≤ λ_M(a/b) + 1/(Mb) − 1/(Ma)` with `Mb = c₁ + 1`, `Ma = c₁ + 1 + T`,
`K ≥ 1`, cleared by the common denominator `L!`, `L ≥ MKa`. -/
theorem log_refine {c₁ T K L : PTm n} (hK : Γ ⊢[PRAAx] K ≐ succ (pred K))
    (hL : Γ ⊢[PRAAx] le (K * (succ c₁ + T)) L) :
    Γ ⊢[PRAAx] le (S (succ c₁ + T) (fact L) + S (K * succ c₁) (fact L))
        (S (K * (succ c₁ + T)) (fact L) + S (succ c₁) (fact L)) ⋏
      le (S (K * (succ c₁ + T)) (fact L) + S c₁ (fact L)) (S (K * succ c₁) (fact L) + S (c₁ + T) (fact L)) :=
  .andI (Prf.impE (lo_all hK hL T) (le_refl T)) (up_all T c₁ K (fact L))

/-- Variables `0 = c₁`, `1 = T`, `2 = K − 1`, `3 = L`. -/
def refineFormula : Fm PTm 4 :=
  le (succ (var 2) * (succ (var 0) + var 1)) (var 3) ⟶
    (le (S (succ (var 0) + var 1) (fact (var 3)) + S (succ (var 2) * succ (var 0)) (fact (var 3)))
        (S (succ (var 2) * (succ (var 0) + var 1)) (fact (var 3)) + S (succ (var 0)) (fact (var 3))) ⋏
      le (S (succ (var 2) * (succ (var 0) + var 1)) (fact (var 3)) + S (var 0) (fact (var 3)))
        (S (succ (var 2) * succ (var 0)) (fact (var 3)) + S (var 0 + var 1) (fact (var 3))))

/-- The nesting of the rational logarithm intervals, as a closed sentence of iPRA. -/
theorem refine_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 4 refineFormula :=
  closeUniv 4 (.impI (log_refine (Common.succ_pos _) Prf.hyp0))

/-- Refinement increases the harmonic log difference by at most one term at the lower endpoint. -/
theorem log_difference_bounds {m X K L : PTm n} (hm : Γ ⊢[PRAAx] m ≐ succ (pred m))
    (hmX : Γ ⊢[PRAAx] le m X) (hK : Γ ⊢[PRAAx] K ≐ succ (pred K))
    (hL : Γ ⊢[PRAAx] le (K * X) L) :
    Γ ⊢[PRAAx] le (S X (fact L) + S (K * m) (fact L)) (S (K * X) (fact L) + S m (fact L)) ⋏
      le (S (K * X) (fact L) + S m (fact L)) (S (K * m) (fact L) + S X (fact L) + quo (fact L) m) := by
  have endpoint := (congrAdd hm.eqSymm (.eqRefl (monus X m))).eqTrans (eq_add_of_le hmX).eqSymm
  have scale := congrMul (.eqRefl K) endpoint
  have start := congrMul (.eqRefl K) hm.eqSymm
  have bounds := log_refine (c₁ := pred m) (T := monus X m) hK (le_congr scale.eqSymm (.eqRefl _) hL)
  have read {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) : Γ ⊢[PRAAx] S a (fact L) ≐ S b (fact L) :=
    congrAp2 (sumF hB) h (.eqRefl _)
  have lowerEndpoint := (read hm).eqTrans (Harmonic.S_at_succ _ _)
  have upperEndpoint := (read (endpoint.eqSymm.eqTrans (succ_add _ _))).eqTrans (Harmonic.S_at_succ _ _)
  have last := congrAp2 (Γ := Γ) quoF (.eqRefl (fact L)) hm
  refine .andI ?_ ?_
  · ipra_le sl bounds.andE₁ with natEq (read scale) + natEq (read hm.eqSymm) -
      natEq (read endpoint) - natEq (read start)
  · ipra_le sl bounds.andE₂ + 𝔞 (quo (fact L) (succ (pred m + monus X m))) with
      natEq (read start) - natEq (read scale) + natEq lowerEndpoint - natEq upperEndpoint - natEq last

/-- The quotient by one is the dividend. -/
theorem quo_one (F : PTm n) : Γ ⊢[PRAAx] quo F (succ zero) ≐ F :=
  quo_eq (Common.succ_pos _) (q := F) (r := zero)
    (((congrAdd (one_mul _) (.eqRefl _)).eqTrans (add_zero _)).eqSymm) (le_refl _)

/-- At the unit endpoint, the harmonic product lies between the sum and the sum minus one. -/
theorem harmonic_product_bounds {K X L : PTm n} (hK : Γ ⊢[PRAAx] le one K)
    (hX : Γ ⊢[PRAAx] le one X) (hL : Γ ⊢[PRAAx] le (K * X) L) :
    Γ ⊢[PRAAx] le (S (K * X) (fact L)) (S K (fact L) + S X (fact L)) ⋏
      le (S X (fact L) + S K (fact L)) (S (K * X) (fact L) + fact L) := by
  let F := fact L
  have bounds := log_difference_bounds (m := one) (Common.succ_pos _) hX (Common.pos_of_one_le hK) hL
  have start := congrAp2 (Γ := Γ) (sumF hB) (Common.mul_one_right K) (.eqRefl F)
  have unit := Harmonic.S_at_one (Γ := Γ) F
  refine .andI (le_of_add_le_add_right (c := F) ?_) ?_
  · exact le_congr (congrAdd (.eqRefl _) unit)
      (congrAdd (congrAdd start (.eqRefl _)) (quo_one F)) bounds.andE₂
  · exact le_congr (congrAdd (.eqRefl _) start) (congrAdd (.eqRefl _) unit) bounds.andE₁

end LeanProofs.IPRA.AnalyticNumberTheory.LogRefinement

export_ipra AnalyticNumberTheory.LogRefinement (log_refine quo_mul)
