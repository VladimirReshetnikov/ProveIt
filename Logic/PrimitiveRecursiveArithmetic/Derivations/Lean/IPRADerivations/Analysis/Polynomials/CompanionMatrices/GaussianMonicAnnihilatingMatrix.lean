import IPRADerivations.Analysis.Polynomials.CompanionMatrices.GaussianMonicShiftedOrbit

/-!
# Annihilation at every stage of the monic companion orbit

The initial annihilation vanishes on the constant vector. Applying the
companion to the same weighted sum proves annihilation at every shift.
The first m shifts are the entire descending coefficient basis.
-/

namespace LeanProofs.IPRA.Analysis.GaussianMonicAnnihilatingMatrix

open_ipra
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length entry_congr)
open GaussianRationalHorner (qzero qadd qmul evaluate canonical subst_qzero)
open GaussianRationalSyntheticDivision (qone qmul_congr qmul_zero_left qmul_zero_right qadd_congr)
open GaussianRationalFiberVandermonde
  (productData subst_productData table table_lookup subst_table fields subst_fields field_at)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalMatrixFiniteSums
  (scalarDot scalarBody scalarData subst_scalarData scalar_body_at sum_zero_of_terms zeroTerms)
open GaussianRationalFiniteSum (sum sum_shift_first sum_congr_bounded subst_sum)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open GaussianPolynomialMonicCompanion
  (rowShape subst_rowShape monicValues monic_head monic_tail subst_monicValues values_lookup)
open GaussianMonicCompanionAction (scalarCompanion column)
open GaussianPolynomialMultiplicationMatrix (slot subst_slot stage)
open GaussianMonicCyclicBasis (orbit subst_orbit unitRows monicAction lowerBody lower_body_at monic_annihilates_cyclic_basis)
open GaussianMonicShiftedOrbit
  (weighted weighted_succ weighted_cell weighted_term_at subst_weighted orbitTable subst_orbitTable subst_column)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem orbit_index_congr (F m c x r : PTm n) {i j : PTm n} (h : Γ ⊢[PRAAx] i ≐ j) :
    Γ ⊢[PRAAx] entry (orbit F m c x i) r ≐ entry (orbit F m c x j) r := by
  ipra_congr (entry (orbit (var 0) (var 1) (var 2) (var 3) (var 4)) (var 5) : PTm 6)
    with [.eqRefl F,.eqRefl m,.eqRefl c,.eqRefl x,h,.eqRefl r]

private theorem orbit_canonical (F m c x j r : PTm n) (hr : Γ ⊢[PRAAx] lt r m) :
    Γ ⊢[PRAAx] canonical (entry (orbit F m c x j) r) :=
  GaussianRationalHorner.canonical_congr
    (values_lookup (stage F (unitRows m) m zero c j) m x r hr)
    (GaussianRationalHorner.horner_canonical _ _ _)

/-- The finite sum representing the monic polynomial at a shifted stage. -/
def monicOrbit (F m c x j : PTm n) : PTm n :=
  weighted F m c x (succ m) j (monicValues F m x)

ipra_subst monicOrbit [subst_weighted,subst_monicValues,ConciseIPRA.PTm.subst_succ]

/-- The expanded finite sum at shift zero is the already verified original
monic action on the constant vector. -/
theorem monic_orbit_zero_cell (F m c x r : PTm n) (hr : Γ ⊢[PRAAx] lt r m) : Γ ⊢[PRAAx]
    cell (monicOrbit F m c x zero) r zero ≐ monicAction F m c x r := by
  let A := orbitTable F m c x (succ m) zero
  let W := monicValues F m x
  let C := column W (succ m)
  let X := scalarData A C r zero
  have head : Γ ⊢[PRAAx] inst2 scalarBody zero X ≐ entry (orbit F m c x m) r := by
    have j : Γ ⊢[PRAAx] zero+slot (succ m) zero ≐ m := by
      unfold slot
      exact (zero_add _).eqTrans ((succ_monus_succ m zero).eqTrans (monus_zero m))
    exact (weighted_term_at F m c x (succ m) zero W r zero hr (zero_lt_succ m)).eqTrans
      ((qmul_congr (orbit_index_congr F m c x r j) (monic_head F m x)).eqTrans
        (GaussianReciprocalHorner.qmul_one_right _ (orbit_canonical F m c x m r hr)))
  have tail : Γ ⊢[PRAAx] sum (shiftBody scalarBody) m X ≐ sum lowerBody m (productData F x m c r) := by
    refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
    let Δ := lt (var 0) (Syn.shift m) :: Γ.map Fm.shift
    let F' := Syn.shift F
    let m' := Syn.shift m
    let c' := Syn.shift c
    let x' := Syn.shift x
    let r' := Syn.shift r
    let W' := monicValues F' m' x'
    let k : PTm (n+1) := var 0
    have hk : Δ ⊢[PRAAx] lt k m' := Prf.hyp0
    have hj : Δ ⊢[PRAAx] zero+slot (succ m') (succ k) ≐ slot m' k := by
      unfold slot
      exact (zero_add _).eqTrans (succ_monus_succ m' (succ k))
    have e := (weighted_term_at (Γ := Δ) F' m' c' x' (succ m') zero W' r' (succ k)
      (Order.shift_lt hr).wk (Order.succ_le_succ hk)).eqTrans
      ((qmul_congr (orbit_index_congr F' m' c' x' r' hj) (monic_tail F' m' x' k hk)).eqTrans
        (lower_body_at F' x' m' c' r' k).eqSymm)
    simpa only [Δ,A,W,C,X,F',m',c',x',r',W',k,Syn.shift,subst_scalarData,subst_productData,
      subst_column,subst_monicValues,subst_orbitTable,inst2_shiftBody,
      ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero] using e
  exact (weighted_cell F m c x (succ m) zero W r hr).eqTrans
    ((sum_shift_first scalarBody m X).eqTrans (qadd_congr head tail))

private def vanish (F m c x j : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift m) ⟶
    cell (monicOrbit (Syn.shift F) (Syn.shift m) (Syn.shift c) (Syn.shift x) (Syn.shift j)) (var 0) zero ≐ qzero)

ipra_subst vanish [Syn.subst_shift,Syn.shift_subst,subst_monicOrbit,subst_cell,
  ConciseIPRA.PTm.subst_zero,subst_qzero]

private def vanishSyntax (F m c x j : PTm n) : BFm n :=
  .all m (.eq (cell (monicOrbit (Syn.shift F) (Syn.shift m) (Syn.shift c) (Syn.shift x) (Syn.shift j)) (var 0) zero) qzero)

private theorem vanish_formula (F m c x j : PTm n) : formula (vanishSyntax F m c x j) = vanish F m c x j := rfl

private theorem vanish_at (F m c x j r : PTm n)
    (h : Γ ⊢[PRAAx] vanish F m c x j) (hr : Γ ⊢[PRAAx] lt r m) : Γ ⊢[PRAAx]
    cell (monicOrbit F m c x j) r zero ≐ qzero := by
  have gate : Γ ⊢[PRAAx] lt r m ⟶ cell (monicOrbit F m c x j) r zero ≐ qzero := by
    simpa only [vanish,Fm.subst_imp,Fm.subst_eq,subst_lt,subst_cell,subst_monicOrbit,
      Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift,ConciseIPRA.PTm.subst_zero,subst_qzero] using h.allE r
  exact .impE gate hr

private theorem vanish_step (F m c x j r : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hF : Γ ⊢[PRAAx] rowShape F m c)
    (hr : Γ ⊢[PRAAx] lt r m) (h : Γ ⊢[PRAAx] vanish F m c x j) : Γ ⊢[PRAAx]
    cell (monicOrbit F m c x (succ j)) r zero ≐ qzero := by
  let T := scalarCompanion (monicValues F m x) m
  let W := monicOrbit F m c x j
  have zeroDot : Γ ⊢[PRAAx] scalarDot T W m r zero ≐ qzero := by
    apply sum_zero_of_terms
    refine .allI (.impI ?_)
    let Δ := lt (var 0) (Syn.shift m) :: Γ.map Fm.shift
    have hs : Δ ⊢[PRAAx] vanish (Syn.shift F) (Syn.shift m) (Syn.shift c) (Syn.shift x) (Syn.shift j) := by
      simpa only [Δ,Fm.shift,Syn.shift,subst_vanish] using h.shift.wk
    have e := vanish_at (Γ := Δ) (Syn.shift F) (Syn.shift m) (Syn.shift c) (Syn.shift x)
      (Syn.shift j) (var 0) hs Prf.hyp0
    let W' := monicOrbit (Syn.shift F) (Syn.shift m) (Syn.shift c) (Syn.shift x) (Syn.shift j)
    simpa only [Δ,W,W',subst_monicOrbit,Syn.shift,subst_scalarData,ConciseIPRA.PTm.subst_zero,subst_qzero] using
      (scalar_body_at (Γ := Δ) (Syn.shift T) W' (Syn.shift r) zero (var 0)).eqTrans
        ((qmul_congr (.eqRefl _) e).eqTrans (qmul_zero_right _))
  exact (weighted_succ F m c x (succ m) j (monicValues F m x) r hm hF hr).eqTrans zeroDot

private theorem vanish_all (F m c x j : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hF : Γ ⊢[PRAAx] rowShape F m c) :
    Γ ⊢[PRAAx] vanish F m c x j := by
  let A := vanishSyntax (Syn.shift F) (Syn.shift m) (Syn.shift c) (Syn.shift x) (var 0)
  have all : Γ ⊢[PRAAx] .all (vanish (Syn.shift F) (Syn.shift m) (Syn.shift c) (Syn.shift x) (var 0)) := by
    rw [← vanish_formula]
    refine LeanProofs.IPRA.Foundations.BoundedSyntaxInduction.induction A ?_ ?_
    · simp only [A,vanish_formula,subst_vanish,Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero]
      refine .allI (.impI ?_)
      let E := lt (var 0) (Syn.shift m) :: Γ.map Fm.shift
      have mm : E ⊢[PRAAx] le one (Syn.shift m) := by simpa [E,Fm.shift,Syn.shift] using hm.shift.wk
      have ff : E ⊢[PRAAx] rowShape (Syn.shift F) (Syn.shift m) (Syn.shift c) := by
        simpa only [E,Fm.shift,Syn.shift,subst_rowShape] using hF.shift.wk
      simpa only [E,Syn.shift,subst_monicOrbit,subst_cell,ConciseIPRA.PTm.subst_zero,subst_qzero] using
        (monic_orbit_zero_cell (Γ := E) (Syn.shift F) (Syn.shift m) (Syn.shift c) (Syn.shift x) (var 0) Prf.hyp0).eqTrans
          (monic_annihilates_cyclic_basis _ _ _ _ _ mm ff Prf.hyp0)
    · simp only [A,vanish_formula,subst_vanish,subst_repl_shift,Syn.subst_var,Syn.repl_zero]
      let IH := vanish (Syn.shift F) (Syn.shift m) (Syn.shift c) (Syn.shift x) (var 0)
      let Δ := IH :: Γ.map Fm.shift
      refine .allI (.impI ?_)
      let E := lt (var 0) (Syn.shift (Syn.shift m)) :: Δ.map Fm.shift
      have ih : E ⊢[PRAAx] vanish (Syn.shift (Syn.shift F)) (Syn.shift (Syn.shift m))
          (Syn.shift (Syn.shift c)) (Syn.shift (Syn.shift x)) (var 1) := by
        have h : Δ ⊢[PRAAx] IH := Prf.hyp0
        simpa only [E,IH,Fm.shift,subst_vanish,Syn.shift,Syn.subst_var,Fin.succ_zero_eq_one] using h.shift.wk
      have mm : E ⊢[PRAAx] le one (Syn.shift (Syn.shift m)) := by
        have mh : Δ ⊢[PRAAx] le one (Syn.shift m) := by simpa [Δ,Fm.shift,Syn.shift] using hm.shift.wk
        simpa [E,Fm.shift,Syn.shift] using mh.shift.wk
      have ff : E ⊢[PRAAx] rowShape (Syn.shift (Syn.shift F)) (Syn.shift (Syn.shift m)) (Syn.shift (Syn.shift c)) := by
        have fh : Δ ⊢[PRAAx] rowShape (Syn.shift F) (Syn.shift m) (Syn.shift c) := by
          simpa only [Δ,Fm.shift,Syn.shift,subst_rowShape] using hF.shift.wk
        simpa only [E,Fm.shift,Syn.shift,subst_rowShape] using fh.shift.wk
      simpa only [E,Δ,IH,Syn.shift,subst_cell,subst_monicOrbit,subst_qzero,
        ConciseIPRA.PTm.subst_zero,ConciseIPRA.PTm.subst_succ,Syn.subst_var,Fin.succ_zero_eq_one] using
        vanish_step (Γ := E) _ _ _ _ (var 1) (var 0) mm ff Prf.hyp0 ih
  simpa only [subst_vanish,Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero] using all.allE j

theorem monic_annihilates_shift (F m c x j r : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hF : Γ ⊢[PRAAx] rowShape F m c)
    (hr : Γ ⊢[PRAAx] lt r m) : Γ ⊢[PRAAx] cell (monicOrbit F m c x j) r zero ≐ qzero :=
  vanish_at F m c x j r (vanish_all F m c x j hm hF) hr

theorem actual_monic_annihilates_shift_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 6
    (le one (var 1) ⟶ rowShape (var 0) (var 1) (var 2) ⟶ lt (var 5) (var 1) ⟶
      cell (monicOrbit (var 0) (var 1) (var 2) (var 3) (var 4)) (var 5) zero ≐ qzero) :=
  closeUniv 6 (.impI (.impI (.impI (monic_annihilates_shift _ _ _ _ _ _ hyp2 Prf.hyp1 Prf.hyp0))))

private def evaluatedColumn (F m c x r k : PTm n) : PTm n :=
  cell (monicOrbit F m c x (slot m k)) r zero

ipra_subst evaluatedColumn [subst_cell,subst_monicOrbit,subst_slot,ConciseIPRA.PTm.subst_zero]

private def matrixBody : PTm 3 :=
  evaluatedColumn (fields (var 2) 0) (fields (var 2) 1) (fields (var 2) 2) (fields (var 2) 3) (var 0) (var 1)

/-- Applying the given monic polynomial to the companion on each standard
basis vector. Column `k` starts at the literal orbit stage `slot m k`. -/
def monicMatrix (F m c x : PTm n) : PTm n := table matrixBody m m (productData F m c x zero)

ipra_subst monicMatrix [subst_table,subst_productData,ConciseIPRA.PTm.subst_zero]

theorem monic_matrix_cell (F m c x r k : PTm n) (hr : Γ ⊢[PRAAx] lt r m) (hk : Γ ⊢[PRAAx] lt k m) :
    Γ ⊢[PRAAx] cell (monicMatrix F m c x) r k ≐ cell (monicOrbit F m c x (slot m k)) r zero := by
  refine (table_lookup matrixBody m m _ r k hr hk).eqTrans ?_
  simp only [matrixBody,subst_evaluatedColumn,subst_fields,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  change Γ ⊢[PRAAx] evaluatedColumn _ _ _ _ r k ≐ evaluatedColumn F m c x r k
  ipra_congr (evaluatedColumn (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
    with [field_at F m c x zero 0,field_at F m c x zero 1,field_at F m c x zero 2,
      field_at F m c x zero 3,.eqRefl r,.eqRefl k]

/-- The entire matrix of the monic companion polynomial has zero entries. -/
theorem monic_matrix_zero (F m c x r k : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hF : Γ ⊢[PRAAx] rowShape F m c)
    (hr : Γ ⊢[PRAAx] lt r m) (hk : Γ ⊢[PRAAx] lt k m) :
    Γ ⊢[PRAAx] cell (monicMatrix F m c x) r k ≐ qzero :=
  (monic_matrix_cell F m c x r k hr hk).eqTrans (monic_annihilates_shift F m c x (slot m k) r hm hF hr)

/-- The monic companion polynomial annihilates an arbitrary realized
coefficient vector, as an actual matrix dot product. -/
theorem monic_matrix_annihilates (F m c x W r : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hF : Γ ⊢[PRAAx] rowShape F m c)
    (hr : Γ ⊢[PRAAx] lt r m) : Γ ⊢[PRAAx] scalarDot (monicMatrix F m c x) (column W m) m r zero ≐ qzero := by
  apply sum_zero_of_terms
  refine .allI (.impI ?_)
  let Δ := lt (var 0) (Syn.shift m) :: Γ.map Fm.shift
  have mm : Δ ⊢[PRAAx] le one (Syn.shift m) := by
    simpa [Δ,Fm.shift,Syn.shift] using hm.shift.wk
  have ff : Δ ⊢[PRAAx] rowShape (Syn.shift F) (Syn.shift m) (Syn.shift c) := by
    simpa only [Δ,Fm.shift,Syn.shift,subst_rowShape] using hF.shift.wk
  have e := monic_matrix_zero (Γ := Δ) (Syn.shift F) (Syn.shift m) (Syn.shift c) (Syn.shift x)
    (Syn.shift r) (var 0) mm ff (Order.shift_lt hr).wk Prf.hyp0
  simpa only [Δ,Syn.shift,subst_scalarData,subst_monicMatrix,subst_column,
    ConciseIPRA.PTm.subst_zero,subst_qzero] using
    (scalar_body_at (Γ := Δ) (monicMatrix (Syn.shift F) (Syn.shift m) (Syn.shift c) (Syn.shift x))
      (column (Syn.shift W) (Syn.shift m)) (Syn.shift r) zero (var 0)).eqTrans
      ((qmul_congr e (.eqRefl _)).eqTrans (qmul_zero_left _))

theorem actual_monic_matrix_annihilates_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 6
    (le one (var 1) ⟶ rowShape (var 0) (var 1) (var 2) ⟶ lt (var 5) (var 1) ⟶
      scalarDot (monicMatrix (var 0) (var 1) (var 2) (var 3))
        (column (var 4) (var 1)) (var 1) (var 5) zero ≐ qzero) :=
  closeUniv 6 (.impI (.impI (.impI (monic_matrix_annihilates _ _ _ _ _ _ hyp2 Prf.hyp1 Prf.hyp0))))

end LeanProofs.IPRA.Analysis.GaussianMonicAnnihilatingMatrix
