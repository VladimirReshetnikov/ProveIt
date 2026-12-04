import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Source.HeckeColengthAverageOrbitMinorSearch

/-! Scan the available orbit minor sizes from largest to smallest,
using the literal fixed-size determinant search at each step. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthAverageOrbitRankSearch

open_ipra exports
open LeanProofs.IPRA.Foundations.BooleanizationCorollaries (first first_found inst2_nf nf)
open HeckeColengthAverageOrbitMinorSearch (orbitMinorSearch subst_orbitMinorSearch orbitMinorSearchBound
  subst_orbitMinorSearchBound orbitMinorCandidateDet subst_orbitMinorCandidateDet orbit_minor_search_of_nonzero orbit_minor_search_nonzero)

set_option autoImplicit false
set_option maxHeartbeats 520000

variable {k : ℕ} {Γ : List (Fm PTm k)}

private def dimensionBit (R T K d a r t n : PTm k) : PTm k :=
  eqb (monus (succ (orbitMinorSearch R T K d a r t n)) (orbitMinorSearchBound K d n)) zero
ipra_subst dimensionBit [PTm.subst_monus, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero,
  subst_orbitMinorSearch, subst_orbitMinorSearchBound]

private def rankData (R T K d a r t B : PTm k) : PTm k := pairVector 7 ![R,T,K,d,a,r,t,B]
ipra_subst rankData [pairVector, subst_pairT]

private def rankBody : PTm 2 :=
  let x := var 1
  let n := monus (pairVectorField 7 x 7) (var 0)
  dimensionBit (pairVectorField 7 x 0) (pairVectorField 7 x 1) (pairVectorField 7 x 2)
    (pairVectorField 7 x 3) (pairVectorField 7 x 4) (pairVectorField 7 x 5) (pairVectorField 7 x 6) n

private theorem rank_body_at (R T K d a r t B j : PTm k) :
    Γ ⊢[PRAAx] inst2 rankBody j (rankData R T K d a r t B) ≐ dimensionBit R T K d a r t (monus B j) := by
  simp only [rankBody, inst2, subst_dimensionBit, subst_pairVectorField, PTm.subst_monus, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have read (i : Fin 8) : Γ ⊢[PRAAx] pairVectorField 7 (rankData R T K d a r t B) i ≐ ![R,T,K,d,a,r,t,B] i :=
    pairVectorField_eq 7 ![R,T,K,d,a,r,t,B] (.eqRefl _) i
  ipra_congr (dimensionBit (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6)
    (monus (var 7) (var 8)) : PTm 9)
    with [read 0, read 1, read 2, read 3, read 4, read 5, read 6, read 7, .eqRefl j]

/-- The first successful offset from the largest tested dimension. -/
def orbitRankOffset (R T K d a r t B : PTm k) : PTm k :=
  first rankBody (succ B) (rankData R T K d a r t B)
ipra_subst orbitRankOffset [first, Search.mu, subst_ap2, subst_rankData, ConciseIPRA.PTm.subst_succ]

/-- The largest successful dimension in the actual bounded search. A
caller checks `orbitRankOffset < succ B` before using its selected minor. -/
def orbitRank (R T K d a r t B : PTm k) : PTm k := monus B (orbitRankOffset R T K d a r t B)
ipra_subst orbitRank [PTm.subst_monus, subst_orbitRankOffset]

/-- A live rank result gives a nonzero selected minor at that dimension. -/
theorem orbit_rank_selected_nonzero (R T K d a r t B : PTm k)
    (live : Γ ⊢[PRAAx] lt (orbitRankOffset R T K d a r t B) (succ B)) :
    let n := orbitRank R T K d a r t B
    let s := orbitMinorSearch R T K d a r t n
    Γ ⊢[PRAAx] (lt s (orbitMinorSearchBound K d n)) ⋏ (neg (orbitMinorCandidateDet R T K d a r t n s ≐ zero)) := by
  intro n s
  let j := orbitRankOffset R T K d a r t B
  have read := rank_body_at (Γ := Γ) R T K d a r t B j
  have cases := Common.eqb_zero_or_one (Γ := Γ) (monus (succ s) (orbitMinorSearchBound K d n)) zero
  have test : Γ ⊢[PRAAx] (inst2 rankBody j (rankData R T K d a r t B) ≐ zero) ⋎
      (inst2 rankBody j (rankData R T K d a r t B) ≐ one) :=
    .orE cases (.orI₁ (read.wk.eqTrans Prf.hyp0)) (.orI₂ (read.wk.eqTrans Prf.hyp0))
  have code := first_found rankBody test live
  have found : Γ ⊢[PRAAx] lt s (orbitMinorSearchBound K d n) := eq_of_eqb (read.eqSymm.eqTrans code)
  exact .andI found (orbit_minor_search_nonzero R T K d a r t n found)

/-- Any bounded nonzero candidate certifies success and is no larger
than the actual selected dimension. -/
theorem orbit_rank_of_nonzero_candidate (R T K d a r t B n w : PTm k)
    (hn : Γ ⊢[PRAAx] le n B)
    (hw : Γ ⊢[PRAAx] lt w (orbitMinorSearchBound K d n))
    (nonzero : Γ ⊢[PRAAx] neg (orbitMinorCandidateDet R T K d a r t n w ≐ zero)) :
    Γ ⊢[PRAAx] (lt (orbitRankOffset R T K d a r t B) (succ B)) ⋏ (le n (orbitRank R T K d a r t B)) := by
  let j := monus B n
  let chosen := orbitRankOffset R T K d a r t B
  have hJ : Γ ⊢[PRAAx] lt j (succ B) := Order.lt_succ_of_le (Common.monus_le_self B n)
  have hN : Γ ⊢[PRAAx] monus B j ≐ n := Common.monus_monus_of_le hn
  have inside := orbit_minor_search_of_nonzero R T K d a r t n w hw nonzero
  have hit : Γ ⊢[PRAAx] dimensionBit R T K d a r t n ≐ one := eqb_of_eq inside
  have changeN : Γ ⊢[PRAAx] dimensionBit R T K d a r t (monus B j) ≐ dimensionBit R T K d a r t n := by
    ipra_congr (dimensionBit (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) : PTm 8)
      with [.eqRefl R, .eqRefl T, .eqRefl K, .eqRefl d, .eqRefl a, .eqRefl r, .eqRefl t, hN]
  have dim := (rank_body_at R T K d a r t B j).eqTrans (changeN.eqTrans hit)
  have tag : Γ ⊢[PRAAx] inst2 (nf rankBody) j (rankData R T K d a r t B) ≐ zero := by
    rw [inst2_nf]
    exact (congrMonus (.eqRefl one) dim).eqTrans (monus_self one)
  have best := Search.search_found tag hJ
  have earliest : Γ ⊢[PRAAx] le chosen j := best.andE₂.andE₂
  have hAB := le_trans earliest (Common.monus_le_self B n)
  have pay : Γ ⊢[PRAAx] le B (j+monus B chosen) :=
    le_congr (eq_add_of_le hAB).eqSymm (.eqRefl _) (add_le_add_right (monus B chosen) earliest)
  have bestBound := Order.monus_le_of_le_add pay
  exact .andI best.andE₁ (le_congr hN (.eqRefl _) bestBound)

/-- Every live minor strictly above the actual computed rank vanishes at
its working modulus. This follows from the search itself. -/
theorem orbit_minor_zero_above_computed_rank (R T K d a r t B m w : PTm k)
    (above : Γ ⊢[PRAAx] lt (orbitRank R T K d a r t B) m)
    (within : Γ ⊢[PRAAx] le m B)
    (live : Γ ⊢[PRAAx] lt w (orbitMinorSearchBound K d m)) :
    Γ ⊢[PRAAx] orbitMinorCandidateDet R T K d a r t m w ≐ zero := by
  let D := orbitMinorCandidateDet R T K d a r t m w
  let n := orbitRank R T K d a r t B
  refine .orE (zero_or_succ D) Prf.hyp0 ?_
  let Δ := (D ≐ succ (pred D)) :: Γ
  have nonzero : Δ ⊢[PRAAx] neg (D ≐ zero) :=
    .impI (succ_ne_zero' _ (Prf.hyp1.eqSymm.eqTrans Prf.hyp0))
  have lower := (orbit_rank_of_nonzero_candidate R T K d a r t B m w within.wk live.wk nonzero).andE₂
  exact .botE _ (not_succ_le_self n _ (le_trans above.wk lower))

private def allMinorsZeroAt (R T K d a r t n : PTm k) : Fm PTm k :=
  .all (lt (var 0) (Syn.shift (orbitMinorSearchBound K d n)) ⟶
    orbitMinorCandidateDet (Syn.shift R) (Syn.shift T) (Syn.shift K) (Syn.shift d) (Syn.shift a)
      (Syn.shift r) (Syn.shift t) (Syn.shift n) (var 0) ≐ zero)
ipra_subst allMinorsZeroAt [Fm.subst_imp, Fm.subst_eq, subst_lt, subst_orbitMinorSearchBound,
  subst_orbitMinorCandidateDet, Syn.subst_shift, Syn.shift_subst, Syn.shift, Syn.subst_subst,
  ConciseIPRA.PTm.subst_zero]

/-- A source dimension cap means all larger live literal minors vanish
at the same working modulus used by the rank search. -/
def orbitMinorSizeCeiling (R T K d a r t B n : PTm k) : Fm PTm k :=
  .all (lt (Syn.shift n) (var 0) ⟶ le (var 0) (Syn.shift B) ⟶
    allMinorsZeroAt (Syn.shift R) (Syn.shift T) (Syn.shift K) (Syn.shift d) (Syn.shift a)
      (Syn.shift r) (Syn.shift t) (var 0))

/-- The computed rank supplies the whole uniform larger-size ceiling
used by the bordered determinant identity. -/
theorem orbit_rank_computed_size_ceiling (R T K d a r t B : PTm k) :
    Γ ⊢[PRAAx] orbitMinorSizeCeiling R T K d a r t B (orbitRank R T K d a r t B) := by
  unfold orbitMinorSizeCeiling
  refine .allI (.impI (.impI ?_))
  unfold allMinorsZeroAt
  refine .allI (.impI ?_)
  let m : PTm (k+2) := Syn.shift (var 0 : PTm (k+1))
  let w : PTm (k+2) := var 0
  let R' := Syn.shift (Syn.shift R)
  let T' := Syn.shift (Syn.shift T)
  let K' := Syn.shift (Syn.shift K)
  let d' := Syn.shift (Syn.shift d)
  let a' := Syn.shift (Syn.shift a)
  let r' := Syn.shift (Syn.shift r)
  let t' := Syn.shift (Syn.shift t)
  let B' := Syn.shift (Syn.shift B)
  let n := orbitRank R T K d a r t B
  have ht : Syn.shift (Syn.shift n) = orbitRank R' T' K' d' a' r' t' B' := by
    simp only [n, Syn.shift, subst_orbitRank, R', T', K', d', a', r', t', B']
  have hs : Syn.shift (orbitMinorSearchBound (Syn.shift K) (Syn.shift d) (var 0)) =
      orbitMinorSearchBound K' d' m := by
    simp only [Syn.shift, subst_orbitMinorSearchBound, Syn.subst_var, K', d', m]
  let Δ := lt w (Syn.shift (orbitMinorSearchBound (Syn.shift K) (Syn.shift d) (var 0))) ::
    (le (var 0) (Syn.shift B) :: lt (Syn.shift n) (var 0) :: Γ.map Fm.shift).map Fm.shift
  have atM : Δ ⊢[PRAAx] lt (orbitRank R' T' K' d' a' r' t' B') m := by
    have h : Δ ⊢[PRAAx] Fm.shift (lt (Syn.shift n) (var 0)) := Prf.hyp1.wk
    have h' : Δ ⊢[PRAAx] lt (Syn.shift (Syn.shift n)) m := by
      simpa only [Fm.shift, subst_lt, m, Syn.shift] using h
    rwa [ht] at h'
  have within : Δ ⊢[PRAAx] le m B' := by
    have h : Δ ⊢[PRAAx] Fm.shift (le (var 0) (Syn.shift B)) := Prf.hyp1
    simpa only [Fm.shift, subst_le, m, B', Syn.shift] using h
  have live : Δ ⊢[PRAAx] lt w (orbitMinorSearchBound K' d' m) := by rw [← hs]; exact Prf.hyp0
  exact orbit_minor_zero_above_computed_rank R' T' K' d' a' r' t' B' m w atM within live

private theorem minor_zero_above_size_ceiling (R T K d a r t B n m w : PTm k)
    (limit : Γ ⊢[PRAAx] orbitMinorSizeCeiling R T K d a r t B n)
    (above : Γ ⊢[PRAAx] lt n m) (within : Γ ⊢[PRAAx] le m B)
    (live : Γ ⊢[PRAAx] lt w (orbitMinorSearchBound K d m)) :
    Γ ⊢[PRAAx] orbitMinorCandidateDet R T K d a r t m w ≐ zero := by
  have atSize : Γ ⊢[PRAAx] lt n m ⟶ le m B ⟶ allMinorsZeroAt R T K d a r t m := by
    ipra_simpa_inst [orbitMinorSizeCeiling, Fm.subst_imp, subst_lt, subst_le, subst_allMinorsZeroAt] using Prf.allE m limit
  have rule : Γ ⊢[PRAAx] lt w (orbitMinorSearchBound K d m) ⟶ orbitMinorCandidateDet R T K d a r t m w ≐ zero := by
    ipra_simpa_inst [allMinorsZeroAt, Fm.subst_imp, Fm.subst_eq, subst_lt, subst_orbitMinorSearchBound,
      subst_orbitMinorCandidateDet, ConciseIPRA.PTm.subst_zero] using Prf.allE w ((atSize.impE above).impE within)
  exact rule.impE live

/-- The computed rank equals the original dimension when a candidate
survives at that size and all larger original candidates are zero. -/
theorem orbit_rank_eq_of_size_ceiling (R T K d a r t B n w : PTm k)
    (hn : Γ ⊢[PRAAx] le n B) (hw : Γ ⊢[PRAAx] lt w (orbitMinorSearchBound K d n))
    (nonzero : Γ ⊢[PRAAx] neg (orbitMinorCandidateDet R T K d a r t n w ≐ zero))
    (limit : Γ ⊢[PRAAx] orbitMinorSizeCeiling R T K d a r t B n) :
    Γ ⊢[PRAAx] orbitRank R T K d a r t B ≐ n := by
  let m := orbitRank R T K d a r t B
  let s := orbitMinorSearch R T K d a r t m
  have success := orbit_rank_of_nonzero_candidate R T K d a r t B n w hn hw nonzero
  have chosen := orbit_rank_selected_nonzero R T K d a r t B success.andE₁
  have within : Γ ⊢[PRAAx] le m B := Common.monus_le_self _ _
  refine le_antisymm (.orE (lt_or_le n m) ?_ Prf.hyp0) success.andE₂
  let Δ := lt n m :: Γ
  have wrong : Δ ⊢[PRAAx] orbitMinorCandidateDet R T K d a r t m s ≐ zero :=
    minor_zero_above_size_ceiling R T K d a r t B n m s limit.wk Prf.hyp0 within.wk chosen.andE₁.wk
  exact .botE _ (chosen.andE₂.wk.impE wrong)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthAverageOrbitRankSearch
