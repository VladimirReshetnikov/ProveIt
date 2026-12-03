import IPRADerivations.Analysis.Polynomials.CompanionMatrices.GaussianMonicCyclicBasis
import IPRADerivations.Analysis.RationalArithmetic.Spans.RankAndAnnihilators.GaussianRationalRightMapComposition

/-!
# Weighted combinations of the literal monic companion orbit

The shifted columns are taken from the existing polynomial stage program.
Their finite weighted combination evolves by the same companion matrix,
even if the weight list and the companion dimension differ.
-/

namespace LeanProofs.IPRA.Analysis.GaussianMonicShiftedOrbit

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianRationalHorner (qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalFiberVandermonde
  (fields productData field_at subst_fields subst_productData table table_lookup subst_table)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalMatrixFiniteSums (scalarDot subst_scalarData scalar_body_at)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open GaussianRationalRightMapComposition (right_map_assoc_at)
open GaussianPolynomialMonicCompanion (rowShape monicValues subst_monicValues)
open GaussianMonicCyclicBasis (orbit subst_orbit unitRows unit_shape)
open GaussianMonicCompanionAction (scalarCompanion column column_lookup multiplication_stage_succ
  subst_scalarCompanion)
open GaussianPolynomialMultiplicationMatrix (slot subst_slot)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

variable {n : ℕ} {Γ : List (Fm PTm n)}

ipra_subst column [GaussianMonicCompanionAction.column,subst_table]

private def powerEntry (F m c x N j r k : PTm n) : PTm n :=
  entry (orbit F m c x (j+slot N k)) r

ipra_subst powerEntry [subst_entry,subst_orbit,PTm.subst_add,subst_slot]

private def powerBody : PTm 3 :=
  powerEntry (fields (sndT (var 2)) 0) (fields (sndT (var 2)) 1)
    (fields (sndT (var 2)) 2) (fields (sndT (var 2)) 3) (fstT (var 2))
    (fields (sndT (var 2)) 4) (var 0) (var 1)

/-- Column `k` is the literal stage `j+slot N k` of the cyclic orbit. -/
def orbitTable (F m c x N j : PTm n) : PTm n :=
  table powerBody m N (pairT N (productData F m c x j))

ipra_subst orbitTable [subst_table,subst_pairT,subst_productData]

theorem orbit_table_cell (F m c x N j r k : PTm n)
    (hr : Γ ⊢[PRAAx] lt r m) (hk : Γ ⊢[PRAAx] lt k N) : Γ ⊢[PRAAx]
    cell (orbitTable F m c x N j) r k ≐ entry (orbit F m c x (j+slot N k)) r := by
  refine (table_lookup powerBody m N _ r k hr hk).eqTrans ?_
  simp only [powerBody,subst_powerEntry,subst_fields,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  let Q := productData F m c x j
  have hs := snd_pair (Γ := Γ) N Q
  have hf (i : Fin 5) :
      Γ ⊢[PRAAx] fields (sndT (pairT N Q)) i ≐ (![F,m,c,x,j] : Fin 5 → PTm n) i := by
    have he : Γ ⊢[PRAAx] fields (sndT (pairT N Q)) i ≐ fields Q i := by
      simpa only [subst_fields,Syn.subst_var,Syn.inst_zero] using
        Prf.eqCongr1 (fields (var 0 : PTm (n + 1)) i) hs
    exact he.eqTrans (field_at F m c x j i)
  change Γ ⊢[PRAAx] powerEntry _ _ _ _ _ _ r k ≐ powerEntry F m c x N j r k
  ipra_congr (powerEntry (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) : PTm 8)
    with [hf 0,hf 1,hf 2,hf 3,fst_pair N Q,hf 4,.eqRefl r,.eqRefl k]

/-- The actual finite scalar dot with the original supplied weight entries. -/
def weighted (F m c x N j W : PTm n) : PTm n :=
  rightMap (orbitTable F m c x N j) (column W N) m N one

ipra_subst weighted [subst_rightMap,subst_orbitTable,subst_column]

theorem weighted_cell (F m c x N j W r : PTm n) (hr : Γ ⊢[PRAAx] lt r m) : Γ ⊢[PRAAx]
    cell (weighted F m c x N j W) r zero ≐ scalarDot (orbitTable F m c x N j) (column W N) N r zero :=
  right_map_cell _ _ _ _ _ _ _ hr (le_refl one)

theorem weighted_term_at (F m c x N j W r k : PTm n)
    (hr : Γ ⊢[PRAAx] lt r m) (hk : Γ ⊢[PRAAx] lt k N) : Γ ⊢[PRAAx]
    inst2 GaussianRationalMatrixFiniteSums.scalarBody k
        (GaussianRationalMatrixFiniteSums.scalarData (orbitTable F m c x N j) (column W N) r zero) ≐
      qmul (entry (orbit F m c x (j+slot N k)) r) (entry W k) :=
  (scalar_body_at _ _ _ _ _).eqTrans
    (qmul_congr (orbit_table_cell F m c x N j r k hr hk) (column_lookup W N k hk))

private theorem orbital_dot (F m c x N j r k : PTm n)
    (hk : Γ ⊢[PRAAx] lt k N) : Γ ⊢[PRAAx]
    scalarDot (scalarCompanion (monicValues F m x) m) (orbitTable F m c x N j) m r k ≐
      scalarDot (scalarCompanion (monicValues F m x) m)
        (column (orbit F m c x (j+slot N k)) m) m r zero := by
  unfold scalarDot
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
  let F' := Syn.shift F
  let m' := Syn.shift m
  let c' := Syn.shift c
  let x' := Syn.shift x
  let N' := Syn.shift N
  let j' := Syn.shift j
  let r' := Syn.shift r
  let k' := Syn.shift k
  let Δ := lt (var 0) m' :: Γ.map Fm.shift
  let T := scalarCompanion (monicValues F' m' x') m'
  let A := orbitTable F' m' c' x' N' j'
  let U := orbit F' m' c' x' (j'+slot N' k')
  have pull := (orbit_table_cell (Γ := Δ) F' m' c' x' N' j' (var 0) k' Prf.hyp0
    (Order.shift_lt hk).wk).eqTrans (column_lookup U m' (var 0) Prf.hyp0).eqSymm
  have e := (scalar_body_at (Γ := Δ) T A r' k' (var 0)).eqTrans
      ((qmul_congr (.eqRefl _) pull).eqTrans (scalar_body_at T (column U m') r' zero (var 0)).eqSymm)
  simpa only [Δ,T,A,U,F',m',c',x',N',j',r',k',Syn.shift,subst_scalarData,
    subst_scalarCompanion,subst_monicValues,subst_orbitTable,subst_orbit,subst_column,subst_slot,
    PTm.subst_add,ConciseIPRA.PTm.subst_zero] using e

private theorem orbit_next_cell (F m c x N j r k : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hF : Γ ⊢[PRAAx] rowShape F m c)
    (hr : Γ ⊢[PRAAx] lt r m) (hk : Γ ⊢[PRAAx] lt k N) : Γ ⊢[PRAAx]
    cell (orbitTable F m c x N (succ j)) r k ≐
      cell (rightMap (scalarCompanion (monicValues F m x) m)
        (orbitTable F m c x N j) m m N) r k := by
  have index : Γ ⊢[PRAAx] succ j+slot N k ≐ succ (j+slot N k) := by ipra_ring
  have stageEq : Γ ⊢[PRAAx] orbit F m c x (succ j+slot N k) ≐ orbit F m c x (succ (j+slot N k)) := by
    ipra_congr (orbit (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
      with [.eqRefl F,.eqRefl m,.eqRefl c,.eqRefl x,index]
  exact (orbit_table_cell F m c x N (succ j) r k hr hk).eqTrans
    ((entry_congr stageEq (.eqRefl _)).eqTrans
      ((multiplication_stage_succ F (unitRows m) m zero c (j+slot N k) x r hm hF
        (unit_shape m) hr).eqTrans
        ((orbital_dot F m c x N j r k hk).eqSymm.eqTrans
          (right_map_cell _ _ _ _ _ _ _ hr hk).eqSymm)))

/-- One companion step commutes with a finite linear combination of its
literal orbit columns. The proof associates the actual finite dots. -/
theorem weighted_succ (F m c x N j W r : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hF : Γ ⊢[PRAAx] rowShape F m c)
    (hr : Γ ⊢[PRAAx] lt r m) : Γ ⊢[PRAAx]
    cell (weighted F m c x N (succ j) W) r zero ≐
      scalarDot (scalarCompanion (monicValues F m x) m) (weighted F m c x N j W) m r zero := by
  let T := scalarCompanion (monicValues F m x) m
  let A := orbitTable F m c x N j
  let B := orbitTable F m c x N (succ j)
  let C := column W N
  have h0 : Γ ⊢[PRAAx] lt zero one := le_refl one
  have dot : Γ ⊢[PRAAx] scalarDot B C N r zero ≐ scalarDot (rightMap T A m m N) C N r zero := by
    unfold scalarDot
    refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
    let Δ := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift
    have mm : Δ ⊢[PRAAx] le one (Syn.shift m) := by simpa [Δ,Fm.shift,Syn.shift] using hm.shift.wk
    have ff : Δ ⊢[PRAAx] rowShape (Syn.shift F) (Syn.shift m) (Syn.shift c) := by
      simpa only [Δ,Fm.shift,Syn.shift,GaussianPolynomialMonicCompanion.subst_rowShape] using hF.shift.wk
    have e := orbit_next_cell (Γ := Δ) (Syn.shift F) (Syn.shift m) (Syn.shift c) (Syn.shift x)
      (Syn.shift N) (Syn.shift j) (Syn.shift r) (var 0) mm ff (Order.shift_lt hr).wk Prf.hyp0
    let m' := Syn.shift m
    let C' := column (Syn.shift W) (Syn.shift N)
    let T' := scalarCompanion (monicValues (Syn.shift F) m' (Syn.shift x)) m'
    let A' := orbitTable (Syn.shift F) m' (Syn.shift c) (Syn.shift x) (Syn.shift N) (Syn.shift j)
    let B' := orbitTable (Syn.shift F) m' (Syn.shift c) (Syn.shift x) (Syn.shift N) (succ (Syn.shift j))
    have low := scalar_body_at (Γ := Δ) B' C' (Syn.shift r) zero (var 0)
    have high := scalar_body_at (Γ := Δ) (rightMap T' A' m' m' (Syn.shift N)) C' (Syn.shift r) zero (var 0)
    simpa only [Δ,T,A,B,C,T',A',B',C',m',Syn.shift,subst_scalarData,subst_scalarCompanion,subst_monicValues,
      subst_orbitTable,subst_rightMap,subst_column,ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero] using
      low.eqTrans ((qmul_congr e (.eqRefl _)).eqTrans high.eqSymm)
  exact (weighted_cell F m c x N (succ j) W r hr).eqTrans
    (dot.eqTrans ((right_map_cell (rightMap T A m m N) C m N one r zero hr h0).eqSymm.eqTrans
      ((right_map_assoc_at T A C m m N one r zero hr h0).eqTrans
        (right_map_cell T (rightMap A C m N one) m m one r zero hr h0))))

end LeanProofs.IPRA.Analysis.GaussianMonicShiftedOrbit
