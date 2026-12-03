import IPRADerivations.Analysis.Polynomials.CompanionMatrices.GaussianMonicOrbitCoordinates

/-!
# The monic relation on the original arbitrary coefficient stages

The finite array of shifted orbit entries can first be combined against
the monic coefficients, which yields zero, or first against the input
coefficients, which reads the literal multiplication stages.
-/

namespace LeanProofs.IPRA.Analysis.GaussianMonicLiteralAnnihilation

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianRationalHorner (qzero qmul subst_qzero)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_left)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalFiberVandermonde
  (fields productData field_at subst_fields subst_productData table table_lookup subst_table)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalMatrixFiniteSums
  (scalarDot scalarBody scalarData subst_scalarData scalar_body_at sum_zero_of_terms)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open GaussianRationalRightMapComposition (right_map_assoc_at)
open GaussianPolynomialMonicCompanion (rowShape subst_rowShape values subst_values monicValues subst_monicValues)
open GaussianPolynomialMultiplicationMatrix (slot subst_slot stage subst_stage)
open GaussianMonicCyclicBasis (orbit subst_orbit)
open GaussianMonicCompanionAction (column column_lookup)
open GaussianMonicShiftedOrbit (weighted weighted_cell weighted_term_at subst_column)
open GaussianMonicAnnihilatingMatrix (monicOrbit monic_annihilates_shift)
open GaussianMonicOrbitCoordinates (literal_stage_coordinates)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def gridEntry (F m c x r i k : PTm n) : PTm n :=
  entry (orbit F m c x (slot (succ m) i+slot m k)) r

ipra_subst gridEntry [subst_entry,subst_orbit,subst_slot,PTm.subst_add,ConciseIPRA.PTm.subst_succ]

private def gridBody : PTm 3 :=
  gridEntry (fields (var 2) 0) (fields (var 2) 1) (fields (var 2) 2) (fields (var 2) 3)
    (fields (var 2) 4) (var 0) (var 1)

/-- The two indices run over the monic coefficients and arbitrary input
coefficients, both in descending order. -/
def orbitGrid (F m c x r : PTm n) : PTm n := table gridBody (succ m) m (productData F m c x r)

ipra_subst orbitGrid [subst_table,subst_productData,ConciseIPRA.PTm.subst_succ]

theorem grid_cell (F m c x r i k : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (succ m)) (hk : Γ ⊢[PRAAx] lt k m) : Γ ⊢[PRAAx]
    cell (orbitGrid F m c x r) i k ≐ entry (orbit F m c x (slot (succ m) i+slot m k)) r := by
  refine (table_lookup gridBody (succ m) m _ i k hi hk).eqTrans ?_
  simp only [gridBody,subst_gridEntry,subst_fields,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  change Γ ⊢[PRAAx] gridEntry _ _ _ _ _ i k ≐ gridEntry F m c x r i k
  ipra_congr (gridEntry (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) : PTm 7)
    with [field_at F m c x r 0,field_at F m c x r 1,field_at F m c x r 2,
      field_at F m c x r 3,field_at F m c x r 4,.eqRefl i,.eqRefl k]

private def rowBody : PTm 3 := entry (var 2) (var 1)
private def coefficientRow (W m : PTm n) : PTm n := table rowBody one m W

ipra_subst coefficientRow [subst_table]

private theorem coefficient_row_at (W m k : PTm n) (hk : Γ ⊢[PRAAx] lt k m) : Γ ⊢[PRAAx]
    cell (coefficientRow W m) zero k ≐ entry W k := by
  simpa only [coefficientRow,rowBody,subst_entry,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons] using table_lookup rowBody one m W zero k (le_refl one) hk

private def stageEntry (F G m a c x r i : PTm n) : PTm n :=
  entry (values (stage F G m a c (slot (succ m) i)) m x) r

ipra_subst stageEntry [subst_entry,subst_values,subst_stage,subst_slot,ConciseIPRA.PTm.subst_succ]

private def stageBody : PTm 3 :=
  stageEntry (fields (fstT (var 2)) 0) (fields (fstT (var 2)) 1) (fields (fstT (var 2)) 2)
    (fields (fstT (var 2)) 3) (fields (fstT (var 2)) 4) (fstT (sndT (var 2))) (sndT (sndT (var 2))) (var 0)

private def stageColumn (F G m a c x r : PTm n) : PTm n :=
  table stageBody (succ m) one (pairT (productData F G m a c) (pairT x r))

ipra_subst stageColumn [subst_table,subst_pairT,subst_productData,ConciseIPRA.PTm.subst_succ]

private theorem stage_column_at (F G m a c x r i : PTm n) (hi : Γ ⊢[PRAAx] lt i (succ m)) : Γ ⊢[PRAAx]
    cell (stageColumn F G m a c x r) i zero ≐ stageEntry F G m a c x r i := by
  let P := productData F G m a c
  refine (table_lookup stageBody (succ m) one (pairT P (pairT x r)) i zero hi (le_refl one)).eqTrans ?_
  simp only [stageBody,subst_stageEntry,subst_fields,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_two]
  have hs := fst_pair (Γ := Γ) P (pairT x r)
  have ht := snd_pair (Γ := Γ) P (pairT x r)
  have hf (j : Fin 5) :
      Γ ⊢[PRAAx] fields (fstT (pairT P (pairT x r))) j ≐ (![F,G,m,a,c] : Fin 5 → PTm n) j := by
    have move : Γ ⊢[PRAAx] fields (fstT (pairT P (pairT x r))) j ≐ fields P j := by
      simpa only [subst_fields,Syn.subst_var,Syn.inst_zero] using
        Prf.eqCongr1 (fields (var 0 : PTm (n + 1)) j) hs
    exact move.eqTrans (field_at F G m a c j)
  change Γ ⊢[PRAAx] stageEntry _ _ _ _ _ _ _ i ≐ stageEntry F G m a c x r i
  ipra_congr (stageEntry (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) : PTm 8)
    with [hf 0,hf 1,hf 2,hf 3,hf 4,ht.fstE,ht.sndE,.eqRefl i]

private theorem exchange_orbit_indices (F m c x r i k : PTm n) : Γ ⊢[PRAAx]
    entry (orbit F m c x (slot (succ m) i+slot m k)) r ≐
      entry (orbit F m c x (slot m k+slot (succ m) i)) r := by
  ipra_congr (entry (orbit (var 0) (var 1) (var 2) (var 3) (var 4)) (var 5) : PTm 6)
    with [.eqRefl F,.eqRefl m,.eqRefl c,.eqRefl x,add_comm _ _,.eqRefl r]

private theorem monic_times_grid_zero (F m c x r k : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hF : Γ ⊢[PRAAx] rowShape F m c)
    (hr : Γ ⊢[PRAAx] lt r m) (hk : Γ ⊢[PRAAx] lt k m) : Γ ⊢[PRAAx]
    cell (rightMap (coefficientRow (monicValues F m x) (succ m)) (orbitGrid F m c x r)
        one (succ m) m) zero k ≐ qzero := by
  let W := monicValues F m x
  let A := coefficientRow W (succ m)
  let B := orbitGrid F m c x r
  let C := GaussianMonicShiftedOrbit.orbitTable F m c x (succ m) (slot m k)
  refine (right_map_cell A B one (succ m) m zero k (le_refl one) hk).eqTrans ?_
  have dot : Γ ⊢[PRAAx] scalarDot A B (succ m) zero k ≐ scalarDot C (column W (succ m)) (succ m) r zero := by
    unfold scalarDot
    refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
    let Δ := lt (var 0) (succ (Syn.shift m)) :: Γ.map Fm.shift
    let F' := Syn.shift F
    let m' := Syn.shift m
    let c' := Syn.shift c
    let x' := Syn.shift x
    let W' := monicValues F' m' x'
    let r' := Syn.shift r
    let k' := Syn.shift k
    let A' := coefficientRow W' (succ m')
    let B' := orbitGrid F' m' c' x' r'
    let i : PTm (n+1) := var 0
    have hi : Δ ⊢[PRAAx] lt i (succ m') := Prf.hyp0
    have hh := (grid_cell (Γ := Δ) F' m' c' x' r' i k' hi (Order.shift_lt hk).wk).eqTrans
      (exchange_orbit_indices F' m' c' x' r' i k')
    have low := (scalar_body_at (Γ := Δ) A' B' zero k' i).eqTrans
      ((qmul_congr (coefficient_row_at W' (succ m') i hi) hh).eqTrans (qmul_commutative _ _))
    have high := weighted_term_at (Γ := Δ) F' m' c' x' (succ m') (slot m' k') W' r' i (Order.shift_lt hr).wk hi
    simpa only [Δ,W,A,B,C,F',m',c',x',W',r',k',A',B',i,Syn.shift,subst_scalarData,subst_column,
      subst_orbitGrid,subst_coefficientRow,subst_monicValues,GaussianMonicShiftedOrbit.subst_orbitTable,subst_slot,
      ConciseIPRA.PTm.subst_zero,ConciseIPRA.PTm.subst_succ] using low.eqTrans high.eqSymm
  exact dot.eqTrans ((weighted_cell F m c x (succ m) (slot m k) W r hr).eqSymm.eqTrans
    (monic_annihilates_shift F m c x (slot m k) r hm hF hr))

private theorem grid_times_vector (F G m a c x r i : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hF : Γ ⊢[PRAAx] rowShape F m c) (hG : Γ ⊢[PRAAx] rowShape G m a)
    (hr : Γ ⊢[PRAAx] lt r m) (hi : Γ ⊢[PRAAx] lt i (succ m)) : Γ ⊢[PRAAx]
    cell (rightMap (orbitGrid F m c x r) (column (values G m x) m) (succ m) m one) i zero ≐
      cell (stageColumn F G m a c x r) i zero := by
  let B := orbitGrid F m c x r
  let W := values G m x
  let C := column W m
  have dot : Γ ⊢[PRAAx] scalarDot B C m i zero ≐
      scalarDot (GaussianMonicShiftedOrbit.orbitTable F m c x m (slot (succ m) i)) C m r zero := by
    unfold scalarDot
    refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
    let Δ := lt (var 0) (Syn.shift m) :: Γ.map Fm.shift
    let F' := Syn.shift F
    let m' := Syn.shift m
    let c' := Syn.shift c
    let x' := Syn.shift x
    let r' := Syn.shift r
    let i' := Syn.shift i
    let W' := values (Syn.shift G) m' x'
    let B' := orbitGrid F' m' c' x' r'
    let C' := column W' m'
    let k : PTm (n+1) := var 0
    have ii : Δ ⊢[PRAAx] lt i' (succ m') := by
      simpa only [Δ,i',m',Fm.shift,Syn.shift,subst_lt,ConciseIPRA.PTm.subst_succ] using hi.shift.wk
    have low := (scalar_body_at (Γ := Δ) B' C' i' zero k).eqTrans
      (qmul_congr (grid_cell F' m' c' x' r' i' k ii Prf.hyp0) (column_lookup W' m' k Prf.hyp0))
    have high := weighted_term_at (Γ := Δ) F' m' c' x' m' (slot (succ m') i') W' r' k
      (Order.shift_lt hr).wk Prf.hyp0
    simpa only [Δ,B,W,C,F',m',c',x',r',i',W',B',C',k,Syn.shift,subst_scalarData,subst_column,
      subst_orbitGrid,subst_values,GaussianMonicShiftedOrbit.subst_orbitTable,subst_slot,
      ConciseIPRA.PTm.subst_zero,ConciseIPRA.PTm.subst_succ] using low.eqTrans high.eqSymm
  exact (right_map_cell B C (succ m) m one i zero hi (le_refl one)).eqTrans
    (dot.eqTrans ((weighted_cell F m c x m (slot (succ m) i) W r hr).eqSymm.eqTrans
      ((literal_stage_coordinates F G m a c x (slot (succ m) i) r hm hF hG hr).eqSymm.eqTrans
        (stage_column_at F G m a c x r i hi).eqSymm)))

/-- The original monic coefficients applied to the corresponding literal
multiplication stages of an arbitrary input polynomial. -/
def literalAction (F G m a c x r : PTm n) : PTm n :=
  scalarDot (coefficientRow (monicValues F m x) (succ m)) (stageColumn F G m a c x r) (succ m) zero zero

theorem actual_monic_stage_annihilation (F G m a c x r : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hF : Γ ⊢[PRAAx] rowShape F m c) (hG : Γ ⊢[PRAAx] rowShape G m a)
    (hr : Γ ⊢[PRAAx] lt r m) : Γ ⊢[PRAAx] literalAction F G m a c x r ≐ qzero := by
  let A := coefficientRow (monicValues F m x) (succ m)
  let B := orbitGrid F m c x r
  let C := column (values G m x) m
  let P := rightMap A B one (succ m) m
  let Q := rightMap B C (succ m) m one
  let V := stageColumn F G m a c x r
  have z : Γ ⊢[PRAAx] lt zero one := le_refl one
  have right : Γ ⊢[PRAAx] scalarDot A V (succ m) zero zero ≐ scalarDot A Q (succ m) zero zero := by
    unfold scalarDot
    refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
    let Δ := lt (var 0) (succ (Syn.shift m)) :: Γ.map Fm.shift
    let F' := Syn.shift F
    let G' := Syn.shift G
    let m' := Syn.shift m
    let a' := Syn.shift a
    let c' := Syn.shift c
    let x' := Syn.shift x
    let r' := Syn.shift r
    let A' := coefficientRow (monicValues F' m' x') (succ m')
    let V' := stageColumn F' G' m' a' c' x' r'
    let Q' := rightMap (orbitGrid F' m' c' x' r') (column (values G' m' x') m') (succ m') m' one
    have mm : Δ ⊢[PRAAx] le one m' := by simpa [Δ,m',Fm.shift,Syn.shift] using hm.shift.wk
    have ff : Δ ⊢[PRAAx] rowShape F' m' c' := by
      simpa only [Δ,F',m',c',Fm.shift,Syn.shift,subst_rowShape] using hF.shift.wk
    have gg : Δ ⊢[PRAAx] rowShape G' m' a' := by
      simpa only [Δ,G',m',a',Fm.shift,Syn.shift,subst_rowShape] using hG.shift.wk
    have e := grid_times_vector (Γ := Δ) F' G' m' a' c' x' r' (var 0) mm ff gg (Order.shift_lt hr).wk Prf.hyp0
    simpa only [Δ,A,B,C,Q,V,F',G',m',a',c',x',r',A',V',Q',Syn.shift,subst_scalarData,subst_coefficientRow,
      subst_monicValues,subst_stageColumn,subst_rightMap,subst_orbitGrid,subst_column,subst_values,
      ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero] using
      (scalar_body_at (Γ := Δ) A' V' zero zero (var 0)).eqTrans
        ((qmul_congr (.eqRefl _) e.eqSymm).eqTrans (scalar_body_at A' Q' zero zero (var 0)).eqSymm)
  have left : Γ ⊢[PRAAx] scalarDot P C m zero zero ≐ qzero := by
    apply sum_zero_of_terms
    refine .allI (.impI ?_)
    let Δ := lt (var 0) (Syn.shift m) :: Γ.map Fm.shift
    let F' := Syn.shift F
    let G' := Syn.shift G
    let m' := Syn.shift m
    let c' := Syn.shift c
    let x' := Syn.shift x
    let r' := Syn.shift r
    let P' := rightMap (coefficientRow (monicValues F' m' x') (succ m')) (orbitGrid F' m' c' x' r') one (succ m') m'
    let C' := column (values G' m' x') m'
    have mm : Δ ⊢[PRAAx] le one m' := by simpa [Δ,m',Fm.shift,Syn.shift] using hm.shift.wk
    have ff : Δ ⊢[PRAAx] rowShape F' m' c' := by
      simpa only [Δ,F',m',c',Fm.shift,Syn.shift,subst_rowShape] using hF.shift.wk
    have e := monic_times_grid_zero (Γ := Δ) F' m' c' x' r' (var 0) mm ff (Order.shift_lt hr).wk Prf.hyp0
    simpa only [Δ,A,B,C,P,F',G',m',c',x',r',P',C',Syn.shift,subst_scalarData,subst_coefficientRow,
      subst_monicValues,subst_rightMap,subst_orbitGrid,subst_column,subst_values,
      ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero,subst_qzero] using
      (scalar_body_at (Γ := Δ) P' C' zero zero (var 0)).eqTrans
        ((qmul_congr e (.eqRefl _)).eqTrans (qmul_zero_left _))
  exact right.eqTrans ((right_map_cell A Q one (succ m) one zero zero z z).eqSymm.eqTrans
    ((right_map_assoc_at A B C one (succ m) m one zero zero z z).eqSymm.eqTrans
      ((right_map_cell P C one m one zero zero z z).eqTrans left)))

theorem actual_monic_stage_annihilation_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 7
    (le one (var 2) ⟶ rowShape (var 0) (var 2) (var 4) ⟶ rowShape (var 1) (var 2) (var 3) ⟶
      lt (var 6) (var 2) ⟶ literalAction (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) ≐ qzero) :=
  closeUniv 7 (.impI (.impI (.impI (.impI
    (actual_monic_stage_annihilation _ _ _ _ _ _ _ Prf.hyp1.wk.wk hyp2 Prf.hyp1 Prf.hyp0)))))

end LeanProofs.IPRA.Analysis.GaussianMonicLiteralAnnihilation
