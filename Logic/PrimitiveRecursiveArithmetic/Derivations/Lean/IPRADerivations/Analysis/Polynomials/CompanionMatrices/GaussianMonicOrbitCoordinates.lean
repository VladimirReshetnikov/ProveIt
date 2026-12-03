import IPRADerivations.Analysis.Polynomials.CompanionMatrices.GaussianMonicAnnihilatingMatrix

/-!
# Cyclic coordinates for arbitrary multiplication stages

Each original multiplication stage is a weighted sum of shifted
constant-vector stages. The weights are the original specialized
coefficient entries, in descending coefficient order.
-/

namespace LeanProofs.IPRA.Analysis.GaussianMonicOrbitCoordinates

open_ipra
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length entry_congr)
open GaussianRationalHorner (qzero evaluate subst_qzero)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalMatrixFiniteSums
  (scalarDot scalarBody subst_scalarData scalar_body_at deltaSum delta_body_at sum_delta)
open GaussianRationalFiniteSum (sum_congr_bounded)
open GaussianTranslatedNonconstant (recode recode_eq)
open GaussianPolynomialMonicCompanion
  (rowShape subst_rowShape values subst_values values_lookup monicValues)
open GaussianPolynomialMultiplicationMatrix (stage subst_stage stage_zero normalizedRows normalized_values_entry
  slot slot_range)
open GaussianMonicCompanionAction (column column_lookup scalarCompanion multiplication_stage_succ)
open GaussianMonicCyclicBasis (orbit orbit_basis basis_slot)
open GaussianMonicShiftedOrbit
  (weighted subst_weighted weighted_cell weighted_term_at weighted_succ subst_column)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def weightBody : PTm 2 := entry (var 1) (var 0)

private theorem weight_body_at (k W : PTm n) : inst2 weightBody k W = entry W k := by
  simp only [weightBody,inst2,subst_entry,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]

private theorem weighted_identity (F m c x W r : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hF : Γ ⊢[PRAAx] rowShape F m c) (hr : Γ ⊢[PRAAx] lt r m) :
    Γ ⊢[PRAAx] cell (weighted F m c x m zero W) r zero ≐ recode (entry W r) := by
  refine (weighted_cell F m c x m zero W r hr).eqTrans ?_
  have h : Γ ⊢[PRAAx] scalarDot (GaussianMonicShiftedOrbit.orbitTable F m c x m zero)
      (column W m) m r zero ≐ deltaSum weightBody m r W := by
    unfold scalarDot deltaSum
    refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
    let Δ := lt (var 0) (Syn.shift m) :: Γ.map Fm.shift
    let F' := Syn.shift F
    let m' := Syn.shift m
    let c' := Syn.shift c
    let x' := Syn.shift x
    let W' := Syn.shift W
    let r' := Syn.shift r
    let k : PTm (n+1) := var 0
    have mm : Δ ⊢[PRAAx] le one m' := by simpa [Δ,m',Fm.shift,Syn.shift] using hm.shift.wk
    have ff : Δ ⊢[PRAAx] rowShape F' m' c' := by
      simpa only [Δ,F',m',c',Fm.shift,Syn.shift,subst_rowShape] using hF.shift.wk
    have rr : Δ ⊢[PRAAx] lt r' m' := (Order.shift_lt hr).wk
    have kk : Δ ⊢[PRAAx] lt k m' := Prf.hyp0
    have e : Δ ⊢[PRAAx] orbit F' m' c' x' (zero+slot m' k) ≐ orbit F' m' c' x' (slot m' k) := by
      ipra_congr (orbit (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
        with [.eqRefl F',.eqRefl m',.eqRefl c',.eqRefl x',zero_add _]
    have a := (entry_congr e (.eqRefl r')).eqTrans ((orbit_basis F' m' c' x' (slot m' k) r'
      mm ff (slot_range m' k kk) rr).eqTrans (basis_slot m' k r' kk))
    have delta := delta_body_at (Γ := Δ) weightBody r' k W'
    rw [weight_body_at] at delta
    simpa only [Δ,F',m',c',x',W',r',k,Syn.shift,subst_scalarData,subst_pairT,subst_column,
      GaussianMonicShiftedOrbit.subst_orbitTable,ConciseIPRA.PTm.subst_zero,weight_body_at] using
      (weighted_term_at (Γ := Δ) F' m' c' x' m' zero W' r' k rr kk).eqTrans
        ((qmul_congr a (.eqRefl _)).eqTrans delta.eqSymm)
  exact h.eqTrans (by simpa only [weight_body_at] using GaussianRationalMatrixFiniteSums.sum_delta weightBody m r W hr)

/-- Two descriptions of the same stage agree in every bounded coefficient slot. -/
def stageCoordinates (F G m a c x N W j : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift m) ⟶
    entry (values (stage (Syn.shift F) (Syn.shift G) (Syn.shift m) (Syn.shift a) (Syn.shift c)
        (Syn.shift j)) (Syn.shift m) (Syn.shift x)) (var 0) ≐
      cell (weighted (Syn.shift F) (Syn.shift m) (Syn.shift c) (Syn.shift x) (Syn.shift N)
        (Syn.shift j) (Syn.shift W)) (var 0) zero)

ipra_subst stageCoordinates [Syn.subst_shift,Syn.shift_subst,subst_entry,subst_values,subst_stage,
  subst_cell,subst_weighted,ConciseIPRA.PTm.subst_zero]

/-- The literal stage agrees with an orbit that began at a supplied shift. -/
def shiftedStageCoordinates (F G m a c x N W u j : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift m) ⟶
    entry (values (stage (Syn.shift F) (Syn.shift G) (Syn.shift m) (Syn.shift a) (Syn.shift c)
        (Syn.shift j)) (Syn.shift m) (Syn.shift x)) (var 0) ≐
      cell (weighted (Syn.shift F) (Syn.shift m) (Syn.shift c) (Syn.shift x) (Syn.shift N)
        (Syn.shift u+Syn.shift j) (Syn.shift W)) (var 0) zero)

ipra_subst shiftedStageCoordinates [Syn.subst_shift,Syn.shift_subst,subst_entry,subst_values,subst_stage,
  subst_cell,subst_weighted,PTm.subst_add,ConciseIPRA.PTm.subst_zero]

private def coordinatesSyntax (F G m a c x N W u j : PTm n) : BFm n :=
  .all m (.eq
    (entry (values (stage (Syn.shift F) (Syn.shift G) (Syn.shift m) (Syn.shift a) (Syn.shift c)
        (Syn.shift j)) (Syn.shift m) (Syn.shift x)) (var 0))
    (cell (weighted (Syn.shift F) (Syn.shift m) (Syn.shift c) (Syn.shift x) (Syn.shift N)
        (Syn.shift u+Syn.shift j) (Syn.shift W)) (var 0) zero))

private theorem coordinates_formula (F G m a c x N W u j : PTm n) :
    formula (coordinatesSyntax F G m a c x N W u j) = shiftedStageCoordinates F G m a c x N W u j := rfl

private theorem coordinates_at (F G m a c x N W j r : PTm n)
    (h : Γ ⊢[PRAAx] stageCoordinates F G m a c x N W j) (hr : Γ ⊢[PRAAx] lt r m) : Γ ⊢[PRAAx]
    entry (values (stage F G m a c j) m x) r ≐ cell (weighted F m c x N j W) r zero := by
  have gate : Γ ⊢[PRAAx] lt r m ⟶
      entry (values (stage F G m a c j) m x) r ≐ cell (weighted F m c x N j W) r zero := by
    simpa only [stageCoordinates,Fm.subst_imp,Fm.subst_eq,subst_lt,subst_cell,subst_entry,subst_stage,
      subst_values,subst_weighted,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift,
      ConciseIPRA.PTm.subst_zero] using h.allE r
  exact .impE gate hr

private theorem coordinates_zero (F G m a c x r : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hF : Γ ⊢[PRAAx] rowShape F m c) (hr : Γ ⊢[PRAAx] lt r m) : Γ ⊢[PRAAx]
    entry (values (stage F G m a c zero) m x) r ≐
      cell (weighted F m c x m zero (values G m x)) r zero := by
  have e := GaussianPolynomialMonicCompanion.values_congr (stage_zero (Γ := Γ) F G m a c)
    (.eqRefl m) (.eqRefl x)
  have can : Γ ⊢[PRAAx] GaussianRationalHorner.canonical (entry (values G m x) r) :=
    GaussianRationalHorner.canonical_congr (values_lookup G m x r hr)
      (GaussianRationalHorner.horner_canonical _ _ _)
  exact (entry_congr e (.eqRefl _)).eqTrans
    ((normalized_values_entry G m r x hr).eqTrans
      ((recode_eq _ can).eqSymm.eqTrans (weighted_identity F m c x (values G m x) r hm hF hr).eqSymm))

private theorem weighted_index (F m c x N W r : PTm n) {i j : PTm n} (h : Γ ⊢[PRAAx] i ≐ j) :
    Γ ⊢[PRAAx] cell (weighted F m c x N i W) r zero ≐ cell (weighted F m c x N j W) r zero := by
  ipra_congr (cell (weighted (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6)) (var 7) zero : PTm 8)
    with [.eqRefl F,.eqRefl m,.eqRefl c,.eqRefl x,.eqRefl N,h,.eqRefl W,.eqRefl r]

private theorem shifted_coordinates_at (F G m a c x N W u j r : PTm n)
    (h : Γ ⊢[PRAAx] shiftedStageCoordinates F G m a c x N W u j) (hr : Γ ⊢[PRAAx] lt r m) : Γ ⊢[PRAAx]
    entry (values (stage F G m a c j) m x) r ≐ cell (weighted F m c x N (u+j) W) r zero := by
  have gate : Γ ⊢[PRAAx] lt r m ⟶
      entry (values (stage F G m a c j) m x) r ≐ cell (weighted F m c x N (u+j) W) r zero := by
    simpa only [shiftedStageCoordinates,PTm.subst_add,Fm.subst_imp,Fm.subst_eq,subst_lt,subst_cell,subst_entry,subst_stage,
      subst_values,subst_weighted,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift,
      ConciseIPRA.PTm.subst_zero] using h.allE r
  exact .impE gate hr

private theorem coordinates_step (F G m a c x N W u j r : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hF : Γ ⊢[PRAAx] rowShape F m c)
    (hG : Γ ⊢[PRAAx] rowShape G m a) (hr : Γ ⊢[PRAAx] lt r m)
    (h : Γ ⊢[PRAAx] shiftedStageCoordinates F G m a c x N W u j) : Γ ⊢[PRAAx]
    entry (values (stage F G m a c (succ j)) m x) r ≐
      cell (weighted F m c x N (u+succ j) W) r zero := by
  let T := scalarCompanion (monicValues F m x) m
  let V := column (values (stage F G m a c j) m x) m
  let Y := weighted F m c x N (u+j) W
  have dot : Γ ⊢[PRAAx] scalarDot T V m r zero ≐ scalarDot T Y m r zero := by
    unfold scalarDot
    refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
    let Δ := lt (var 0) (Syn.shift m) :: Γ.map Fm.shift
    let F' := Syn.shift F
    let G' := Syn.shift G
    let m' := Syn.shift m
    let a' := Syn.shift a
    let c' := Syn.shift c
    let x' := Syn.shift x
    let u' := Syn.shift u
    let j' := Syn.shift j
    let V' := column (values (stage F' G' m' a' c' j') m' x') m'
    let N' := Syn.shift N
    let W' := Syn.shift W
    let Y' := weighted F' m' c' x' N' (u'+j') W'
    have hs : Δ ⊢[PRAAx] shiftedStageCoordinates F' G' m' a' c' x' N' W' u' j' := by
      simpa only [Δ,F',G',m',a',c',x',N',W',u',j',Fm.shift,Syn.shift,subst_shiftedStageCoordinates] using h.shift.wk
    have e := (column_lookup (Γ := Δ) (values (stage F' G' m' a' c' j') m' x') m' (var 0) Prf.hyp0).eqTrans
      (shifted_coordinates_at F' G' m' a' c' x' N' W' u' j' (var 0) hs Prf.hyp0)
    simpa only [Δ,F',G',m',a',c',x',N',W',u',j',V,V',Y,Y',Syn.shift,subst_scalarData,subst_column,
      subst_values,subst_stage,subst_weighted,PTm.subst_add,ConciseIPRA.PTm.subst_zero] using
      (scalar_body_at (Γ := Δ) (Syn.shift T) V' (Syn.shift r) zero (var 0)).eqTrans
        ((qmul_congr (.eqRefl _) e).eqTrans
          (scalar_body_at (Syn.shift T) Y' (Syn.shift r) zero (var 0)).eqSymm)
  exact (multiplication_stage_succ F G m a c j x r hm hF hG hr).eqTrans
    (dot.eqTrans ((weighted_succ F m c x N (u+j) W r hm hF hr).eqSymm.eqTrans
      (weighted_index F m c x N W r (add_succ _ _).eqSymm)))

/-- An initial orbit description transports to every literal stage. -/
theorem literal_stage_from_shifted_coordinates (F G m a c x N W u j r : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hF : Γ ⊢[PRAAx] rowShape F m c)
    (hG : Γ ⊢[PRAAx] rowShape G m a) (hStart : Γ ⊢[PRAAx] shiftedStageCoordinates F G m a c x N W u zero)
    (hr : Γ ⊢[PRAAx] lt r m) : Γ ⊢[PRAAx]
    entry (values (stage F G m a c j) m x) r ≐
      cell (weighted F m c x N (u+j) W) r zero := by
  let A := coordinatesSyntax (Syn.shift F) (Syn.shift G) (Syn.shift m) (Syn.shift a) (Syn.shift c) (Syn.shift x) (Syn.shift N) (Syn.shift W) (Syn.shift u) (var 0)
  have all : Γ ⊢[PRAAx] .all (shiftedStageCoordinates (Syn.shift F) (Syn.shift G) (Syn.shift m) (Syn.shift a) (Syn.shift c) (Syn.shift x) (Syn.shift N) (Syn.shift W) (Syn.shift u) (var 0)) := by
    rw [← coordinates_formula]
    refine LeanProofs.IPRA.Foundations.BoundedSyntaxInduction.induction A ?_ ?_
    · simp only [A,coordinates_formula,subst_shiftedStageCoordinates,Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero]
      exact hStart
    · simp only [A,coordinates_formula,subst_shiftedStageCoordinates,subst_repl_shift,Syn.subst_var,Syn.repl_zero]
      let IH := shiftedStageCoordinates (Syn.shift F) (Syn.shift G) (Syn.shift m) (Syn.shift a) (Syn.shift c) (Syn.shift x) (Syn.shift N) (Syn.shift W) (Syn.shift u) (var 0)
      let Δ := IH :: Γ.map Fm.shift
      refine .allI (.impI ?_)
      let F' := Syn.shift (Syn.shift F)
      let G' := Syn.shift (Syn.shift G)
      let m' := Syn.shift (Syn.shift m)
      let a' := Syn.shift (Syn.shift a)
      let c' := Syn.shift (Syn.shift c)
      let x' := Syn.shift (Syn.shift x)
      let N' := Syn.shift (Syn.shift N)
      let W' := Syn.shift (Syn.shift W)
      let u' := Syn.shift (Syn.shift u)
      let E := lt (var 0) m' :: Δ.map Fm.shift
      have ih : E ⊢[PRAAx] shiftedStageCoordinates F' G' m' a' c' x' N' W' u' (var 1) := by
        have h : Δ ⊢[PRAAx] IH := Prf.hyp0
        simpa only [E,IH,F',G',m',a',c',x',N',W',u',Fm.shift,subst_shiftedStageCoordinates,Syn.shift,Syn.subst_var,
          Fin.succ_zero_eq_one] using h.shift.wk
      have mm : E ⊢[PRAAx] le one m' := by
        have mh : Δ ⊢[PRAAx] le one (Syn.shift m) := by simpa [Δ,Fm.shift,Syn.shift] using hm.shift.wk
        simpa [E,m',Fm.shift,Syn.shift] using mh.shift.wk
      have ff : E ⊢[PRAAx] rowShape F' m' c' := by
        have fh : Δ ⊢[PRAAx] rowShape (Syn.shift F) (Syn.shift m) (Syn.shift c) := by
          simpa only [Δ,Fm.shift,Syn.shift,subst_rowShape] using hF.shift.wk
        simpa only [E,F',m',c',Fm.shift,Syn.shift,subst_rowShape] using fh.shift.wk
      have gg : E ⊢[PRAAx] rowShape G' m' a' := by
        have gh : Δ ⊢[PRAAx] rowShape (Syn.shift G) (Syn.shift m) (Syn.shift a) := by
          simpa only [Δ,Fm.shift,Syn.shift,subst_rowShape] using hG.shift.wk
        simpa only [E,G',m',a',Fm.shift,Syn.shift,subst_rowShape] using gh.shift.wk
      simpa only [E,Δ,IH,F',G',m',a',c',x',N',W',u',Syn.shift,subst_cell,subst_entry,subst_values,subst_stage,
        subst_weighted,PTm.subst_add,ConciseIPRA.PTm.subst_zero,ConciseIPRA.PTm.subst_succ,Syn.subst_var,Fin.succ_zero_eq_one] using
        coordinates_step (Γ := E) _ _ _ _ _ _ _ _ _ (var 1) (var 0) mm ff gg Prf.hyp0 ih
  have h : Γ ⊢[PRAAx] shiftedStageCoordinates F G m a c x N W u j := by
    simpa only [subst_shiftedStageCoordinates,Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero] using all.allE j
  exact shifted_coordinates_at F G m a c x N W u j r h hr

/-- Unshifted initial coordinates transport to every literal stage. -/
theorem literal_stage_from_coordinates (F G m a c x N W j r : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hF : Γ ⊢[PRAAx] rowShape F m c)
    (hG : Γ ⊢[PRAAx] rowShape G m a) (hStart : Γ ⊢[PRAAx] stageCoordinates F G m a c x N W zero)
    (hr : Γ ⊢[PRAAx] lt r m) : Γ ⊢[PRAAx]
    entry (values (stage F G m a c j) m x) r ≐ cell (weighted F m c x N j W) r zero := by
  have initial : Γ ⊢[PRAAx] shiftedStageCoordinates F G m a c x N W zero zero := by
    refine .allI (.impI ?_)
    let E := lt (var 0) (Syn.shift m) :: Γ.map Fm.shift
    have init : E ⊢[PRAAx] stageCoordinates (Syn.shift F) (Syn.shift G) (Syn.shift m) (Syn.shift a)
        (Syn.shift c) (Syn.shift x) (Syn.shift N) (Syn.shift W) zero := by
      simpa only [E,Fm.shift,Syn.shift,subst_stageCoordinates,ConciseIPRA.PTm.subst_zero] using hStart.shift.wk
    simpa only [E,Syn.shift,ConciseIPRA.PTm.subst_zero] using
      (coordinates_at (Γ := E) _ _ _ _ _ _ _ _ zero (var 0) init Prf.hyp0).eqTrans
        (weighted_index _ _ _ _ _ _ (var 0) (zero_add zero).eqSymm)
  exact (literal_stage_from_shifted_coordinates F G m a c x N W zero j r hm hF hG initial hr).eqTrans
    (weighted_index F m c x N W r (zero_add _))

theorem literal_stage_coordinates (F G m a c x j r : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hF : Γ ⊢[PRAAx] rowShape F m c)
    (hG : Γ ⊢[PRAAx] rowShape G m a) (hr : Γ ⊢[PRAAx] lt r m) : Γ ⊢[PRAAx]
    entry (values (stage F G m a c j) m x) r ≐
      cell (weighted F m c x m j (values G m x)) r zero := by
  refine literal_stage_from_coordinates F G m a c x m (values G m x) j r hm hF hG (.allI (.impI ?_)) hr
  let E := lt (var 0) (Syn.shift m) :: Γ.map Fm.shift
  have mm : E ⊢[PRAAx] le one (Syn.shift m) := by simpa [E,Fm.shift,Syn.shift] using hm.shift.wk
  have ff : E ⊢[PRAAx] rowShape (Syn.shift F) (Syn.shift m) (Syn.shift c) := by
    simpa only [E,Fm.shift,Syn.shift,subst_rowShape] using hF.shift.wk
  simpa only [E,Syn.shift,subst_values,ConciseIPRA.PTm.subst_zero] using
    coordinates_zero (Γ := E) (Syn.shift F) (Syn.shift G) (Syn.shift m) (Syn.shift a) (Syn.shift c)
      (Syn.shift x) (var 0) mm ff Prf.hyp0

open GaussianPolynomialMultiplicationMatrix (bound subst_bound stage_shape)

/-- Restarting the weighted orbit from a literal stage simply adds its
original shift to every subsequent exponent. -/
theorem weighted_restart (F G m a c x u j r : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hF : Γ ⊢[PRAAx] rowShape F m c)
    (hG : Γ ⊢[PRAAx] rowShape G m a) (hr : Γ ⊢[PRAAx] lt r m) : Γ ⊢[PRAAx]
    cell (weighted F m c x m j (values (stage F G m a c u) m x)) r zero ≐
      cell (weighted F m c x m (u+j) (values G m x)) r zero := by
  let R := stage F G m a c u
  let d := bound a c u
  have initial : Γ ⊢[PRAAx] shiftedStageCoordinates F R m d c x m (values G m x) u zero := by
    refine .allI (.impI ?_)
    let E := lt (var 0) (Syn.shift m) :: Γ.map Fm.shift
    let F' := Syn.shift F
    let G' := Syn.shift G
    let m' := Syn.shift m
    let a' := Syn.shift a
    let c' := Syn.shift c
    let x' := Syn.shift x
    let u' := Syn.shift u
    let R' := stage F' G' m' a' c' u'
    let d' := bound a' c' u'
    have mm : E ⊢[PRAAx] le one m' := by simpa [E,m',Fm.shift,Syn.shift] using hm.shift.wk
    have ff : E ⊢[PRAAx] rowShape F' m' c' := by
      simpa only [E,F',m',c',Fm.shift,Syn.shift,subst_rowShape] using hF.shift.wk
    have gg : E ⊢[PRAAx] rowShape G' m' a' := by
      simpa only [E,G',m',a',Fm.shift,Syn.shift,subst_rowShape] using hG.shift.wk
    have start := GaussianPolynomialMonicCompanion.values_congr (stage_zero (Γ := E) F' R' m' d' c')
      (.eqRefl m') (.eqRefl x')
    have e := (entry_congr start (.eqRefl (var 0))).eqTrans
      ((normalized_values_entry (Γ := E) R' m' (var 0) x' Prf.hyp0).eqTrans
        ((literal_stage_coordinates F' G' m' a' c' x' u' (var 0) mm ff gg Prf.hyp0).eqTrans
          (weighted_index F' m' c' x' m' (values G' m' x') (var 0) (add_zero _).eqSymm)))
    simpa only [E,F',G',m',a',c',x',u',R,R',d,d',Syn.shift,subst_stage,subst_bound,subst_values,
      ConciseIPRA.PTm.subst_zero] using e
  have shape := stage_shape (Γ := Γ) F G m a c u hG
  exact (literal_stage_coordinates F R m d c x j r hm hF shape hr).eqSymm.eqTrans
    (literal_stage_from_shifted_coordinates F R m d c x m (values G m x) u j r hm hF shape initial hr)

theorem actual_literal_stage_coordinates_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 8
    (le one (var 2) ⟶ rowShape (var 0) (var 2) (var 4) ⟶ rowShape (var 1) (var 2) (var 3) ⟶
      lt (var 7) (var 2) ⟶
      entry (values (stage (var 0) (var 1) (var 2) (var 3) (var 4) (var 6)) (var 2) (var 5)) (var 7) ≐
        cell (weighted (var 0) (var 2) (var 4) (var 5) (var 2) (var 6) (values (var 1) (var 2) (var 5)))
          (var 7) zero) :=
  closeUniv 8 (.impI (.impI (.impI (.impI
    (literal_stage_coordinates _ _ _ _ _ _ _ _ Prf.hyp1.wk.wk hyp2 Prf.hyp1 Prf.hyp0)))))

end LeanProofs.IPRA.Analysis.GaussianMonicOrbitCoordinates
