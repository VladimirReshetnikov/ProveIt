import IPRADerivations.AnalyticNumberTheory.GRH.TerminalWeightedGramObserver
import IPRADerivations.AnalyticNumberTheory.GRH.TerminalSourceShortRowsVariation

/-!
# The primitive recursive observer of the original filling determinant

The original integral filling matrix is used in every class block. The
same observed Weyl coordinate tables give the stacked values, their exact
unit-weight Gram matrix, and its determinant. A computed precision shift
pays the finite variation of just these operations.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceShortObserver

open_ipra
open LeanProofs.IPRA.Analysis
open TerminalSourceShortNorm (stackedRows subst_stackedRows sourceShortNorm subst_sourceShortNorm sourceNormCaps)
open TerminalSourceShortRowsVariation (classEntriesBounded classEntriesClose stacked_entries_bounded fixed_filling_entries_close)
open TerminalRowGramVariation (entriesBounded entriesClose subst_entriesBounded subst_entriesClose unit_weights_bounded)
open TerminalWeightedGramObserver (nameF data clock observedTable observe tablesBounded tablesRegular name_regular)
open TerminalWeightedGramNamedCovolume (singleData volumeData capAt subst_capAt raisedCapWith order_of_upper_fraction)
open TerminalWeightedGramCofinalCovolume (source_cofinal_covolume)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalHorner (positive_product)
open GaussianEuclideanDistanceName (pointCN)
open GaussianRadiusExponentialName (input)
open GaussianSignedNameExponentialOrder (realSamples)
open GaussianNamedPositiveExponentialOrder (realOrder real_order_at)
open GaussianBoundedIntegerExponentialStages (expF)
open TerminalRowWeightedGram (weightedGram subst_weightedGram)
open GaussianScalarDeterminant (scalarDet subst_scalarDet)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "unitWeight" => (one : PTm 2)

def rowData (F c b N k z : PTm n) : PTm n := pairT (pairT F z) (pairT (pairT c b) (pairT N k))

def tableBody (a : PR 2) (p d : PTm n) : PTm n :=
  stackedRows (fstT (fstT d)) (ap2 a p (sndT (fstT d)))
    (fstT (fstT (sndT d))) (sndT (fstT (sndT d))) (fstT (sndT (sndT d))) (sndT (sndT (sndT d)))

def tables (a : PR 2) : PR 2 := PTm.toPR (tableBody a (var 0) (var 1))

def sourceClock (b c N k S R C : PTm n) : PTm n := clock (b*c) k (N*(S*R)) one (N*(S*C))

ipra_subst rowData
ipra_subst tableBody [subst_stackedRows]
ipra_subst sourceClock [TerminalWeightedGramObserver.subst_clock, PTm.subst_succ, PTm.subst_zero]

theorem table_at (a : PR 2) (p F c b N k z : PTm n) :
    Γ ⊢[PRAAx] ap2 (tables a) p (rowData F c b N k z) ≐ stackedRows F (ap2 a p z) c b N k := by
  let d := rowData F c b N k z
  have raw : Γ ⊢[PRAAx] ap2 (tables a) p d ≐ tableBody a p d := by
    simpa [tables, ap2] using toPR_eq (Γ := Γ) (tableBody a (var 0) (var 1) : PTm 2) ![p,d]
  have h₁ : Γ ⊢[PRAAx] fstT d ≐ pairT F z := fst_pair _ _
  have h₂ : Γ ⊢[PRAAx] sndT d ≐ pairT (pairT c b) (pairT N k) := snd_pair _ _
  apply raw.eqTrans
  unfold tableBody
  ipra_congr (stackedRows (var 0) (ap2 a (var 1) (var 2)) (var 3) (var 4) (var 5) (var 6) : PTm 7)
    with [h₁.fstE, .eqRefl p, h₁.sndE, h₂.fstE.fstE, h₂.fstE.sndE, h₂.sndE.fstE, h₂.sndE.sndE]
    using [subst_stackedRows, subst_ap2]

private theorem bound_congr {A B b N R : PTm n} (h : Γ ⊢[PRAAx] A ≐ B) (r : Γ ⊢[PRAAx] entriesBounded A b N R) :
    Γ ⊢[PRAAx] entriesBounded B b N R := by
  simpa only [subst_entriesBounded, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] using
    Prf.eqSubst (entriesBounded (var 0) (var 1) (var 2) (var 3) : Fm PTm 4) ![A,b,N,R] ![B,b,N,R]
      (fun i => by fin_cases i <;> first | exact h | exact .eqRefl _) (by simpa using r)

private theorem error_congr {A B X Y b N P P' Q : PTm n} (ha : Γ ⊢[PRAAx] A ≐ B) (hx : Γ ⊢[PRAAx] X ≐ Y)
    (hP : Γ ⊢[PRAAx] P ≐ P') (r : Γ ⊢[PRAAx] entriesClose A X b N P Q) :
    Γ ⊢[PRAAx] entriesClose B Y b N P' Q := by
  have last : ![B, Y, b, N, P', Q] (5 : Fin 6) = Q := rfl
  simpa only [subst_entriesClose, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.cons_val_succ, Matrix.head_cons, Matrix.tail_cons, last] using
    Prf.eqSubst (entriesClose (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : Fm PTm 6) ![A,X,b,N,P,Q] ![B,Y,b,N,P',Q]
      (fun i => by fin_cases i <;> first | exact ha | exact hx | exact hP | exact .eqRefl _) (by simpa using r)

/-- The actual bounded class-coordinate observations give the precise stacked row inputs to the
weighted Gram observer. The filling entries here are fixed across the clocks. -/
theorem stacked_observations (a : PR 2) (F c b N k S R C z : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (hf : Γ ⊢[PRAAx] entriesBounded F b N S)
    (bound : Γ.map Fm.shift ⊢[PRAAx] classEntriesBounded (ap2 a (var 0) (Syn.shift z)) (Syn.shift c) (Syn.shift N) (Syn.shift k) (Syn.shift R))
    (error : (Γ.map Fm.shift).map Fm.shift ⊢[PRAAx] classEntriesClose
      (ap2 a (var 1) (Syn.shift (Syn.shift z))) (ap2 a (var 0) (Syn.shift (Syn.shift z)))
      (Syn.shift (Syn.shift c)) (Syn.shift (Syn.shift N)) (Syn.shift (Syn.shift k))
      (Syn.shift (Syn.shift C)*(unit (var 1)+unit (var 0))) (unit (var 1)*unit (var 0))) :
    let d := rowData F c b N k z
    Γ ⊢[PRAAx] tablesBounded (tables a) (b*c) k (N*(S*R)) d ⋏ tablesRegular (tables a) (b*c) k (N*(S*C)) d := by
  intro d
  refine .andI (.allI ?_) (.allI (.allI ?_))
  · let t : PTm (n+1) := var 0
    let sh (v : PTm n) := Syn.shift v
    have fill : Γ.map Fm.shift ⊢[PRAAx] entriesBounded (sh F) (sh b) (sh N) (sh S) := by
      simpa only [sh, Fm.shift, Syn.shift, subst_entriesBounded] using hf.shift
    have disk := stacked_entries_bounded (sh F) (ap2 a t (sh z)) (sh c) (sh b) (sh N) (sh k) (sh S) (sh R)
      (Order.shift_one_le hb) fill bound
    simpa only [d, sh, t, Syn.shift, subst_rowData, PTm.subst_mul] using
      bound_congr (table_at a t (sh F) (sh c) (sh b) (sh N) (sh k) (sh z)).eqSymm disk
  · let Δ := (Γ.map Fm.shift).map Fm.shift
    let sh (v : PTm n) := Syn.shift (Syn.shift v)
    let p : PTm (n+2) := var 1
    let q : PTm (n+2) := var 0
    let X := ap2 a p (sh z)
    let Y := ap2 a q (sh z)
    have fill : Δ ⊢[PRAAx] entriesBounded (sh F) (sh b) (sh N) (sh S) := by
      simpa only [Δ, sh, Fm.shift, Syn.shift, subst_entriesBounded] using hf.shift.shift
    have src : Δ ⊢[PRAAx] classEntriesBounded X (sh c) (sh N) (sh k) (sh R) := by
      simpa only [Δ, X, p, sh, Fm.shift, Syn.shift, TerminalSourceShortRowsVariation.subst_classEntriesBounded,
        subst_ap2, Syn.subst_var, Fin.succ_zero_eq_one] using bound.shift
    have hp := positive_product (Γ := Δ) _ _ (unit_positive p) (unit_positive q)
    have dist := fixed_filling_entries_close (sh F) X Y (sh c) (sh b) (sh N) (sh k) (sh S) (sh R)
      (sh C*(unit p+unit q)) (unit p*unit q) (Order.shift_one_le (Order.shift_one_le hb)) hp fill src error
    have ed : Δ ⊢[PRAAx] sh N*(sh S*(sh C*(unit p+unit q))) ≐ (sh N*(sh S*sh C))*(unit p+unit q) := by ipra_ring
    simpa only [Δ, d, sh, p, q, Syn.shift, subst_rowData, PTm.subst_mul] using
      error_congr (table_at a p (sh F) (sh c) (sh b) (sh N) (sh k) (sh z)).eqSymm
        (table_at a q (sh F) (sh c) (sh b) (sh N) (sh k) (sh z)).eqSymm ed dist

/-- The original source determinant at the computed clock, before the covolume comparison. -/
theorem source_sample_at (a : PR 2) (p F c b N k S R C z : PTm n) :
    let K := sourceClock b c N k S R C
    Γ ⊢[PRAAx] ap2 (nameF (tables a) unitWeight) p (data (b*c) k zero K (rowData F c b N k z)) ≐
      scalarDet (weightedGram unitWeight (stackedRows F (ap2 a (p+K) z) c b N k) (b*c) k zero) k := by
  intro K
  have plane := TerminalWeightedGramObserver.sample_at (Γ := Γ) (tables a) unitWeight p (b*c) k zero K (rowData F c b N k z)
  apply plane.eqTrans
  unfold observe observedTable
  ipra_congr (scalarDet (weightedGram unitWeight (var 0) (var 1) (var 2) zero) (var 2) : PTm 3)
    with [table_at a (p+K) F c b N k z, .eqRefl _, .eqRefl _] using [subst_scalarDet, subst_weightedGram]

/-- Source upper covolume with the determinant name built from the original class-coordinate
observations. Its regularity follows from the finite data and their common coordinate error. -/
theorem source_observed_covolume (a f : PR 2) (F c b N k S R C z radius y allowance : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hc : Γ ⊢[PRAAx] le one c) (hf : Γ ⊢[PRAAx] entriesBounded F b N S)
    (hi : Γ ⊢[PRAAx] input f radius y) (hr : Γ ⊢[PRAAx] realSamples f y)
    (bound : Γ.map Fm.shift ⊢[PRAAx] classEntriesBounded (ap2 a (var 0) (Syn.shift z)) (Syn.shift c) (Syn.shift N) (Syn.shift k) (Syn.shift R))
    (error : (Γ.map Fm.shift).map Fm.shift ⊢[PRAAx] classEntriesClose
      (ap2 a (var 1) (Syn.shift (Syn.shift z))) (ap2 a (var 0) (Syn.shift (Syn.shift z)))
      (Syn.shift (Syn.shift c)) (Syn.shift (Syn.shift N)) (Syn.shift (Syn.shift k))
      (Syn.shift (Syn.shift C)*(unit (var 1)+unit (var 0))) (unit (var 1)*unit (var 0)))
    (caps : Γ.map Fm.shift ⊢[PRAAx] sourceNormCaps (Syn.shift F)
      (ap2 a (var 0+Syn.shift (sourceClock b c N k S R C)) (Syn.shift z))
      (Syn.shift c) (Syn.shift b) (Syn.shift N) (Syn.shift k)
      (raisedCapWith f (var 0) (Syn.shift k) (Syn.shift radius) (Syn.shift y) (Syn.shift allowance))) :
    let d := data (b*c) k zero (sourceClock b c N k S R C) (rowData F c b N k z)
    Γ ⊢[PRAAx] realSamples (nameF (tables a) unitWeight) d ⋏
      realOrder (nameF (tables a) unitWeight) (expF f) d (volumeData k radius y) := by
  intro d
  have obs := stacked_observations a F c b N k S R C z hb hf bound error
  have reg := name_regular (tables a) unitWeight (b*c) k zero (N*(S*R)) one (N*(S*C)) (rowData F c b N k z)
    obs.andE₁ obs.andE₂ (unit_weights_bounded _ _)
  apply source_cofinal_covolume f (nameF (tables a) unitWeight) b c N k radius y d allowance (Syn.shift F)
    (ap2 a (var 0+Syn.shift (sourceClock b c N k S R C)) (Syn.shift z)) hb hc hi hr reg _ caps
  simpa only [d, Syn.shift, TerminalWeightedGramObserver.subst_data, subst_sourceClock, subst_rowData,
    PTm.subst_mul, PTm.subst_zero] using source_sample_at (Γ := Γ.map Fm.shift) a (var 0) (Syn.shift F) (Syn.shift c)
    (Syn.shift b) (Syn.shift N) (Syn.shift k) (Syn.shift S) (Syn.shift R) (Syn.shift C) (Syn.shift z)

/-- A named bound for the original Weyl norm supplies the corresponding finite cap at the
same clock. The norm observation is read on the exact class-coordinate table used by the
source determinant, and the two observation errors allow equality in the named bound. -/
theorem source_caps_from_named_observations (norm f : PR 2) (p F X c b N k R y : PTm n) (normData : PTm (n+1))
    (read : Γ.map Fm.shift ⊢[PRAAx] lt (var 0) (Syn.shift k) ⟶
      fstT (ap2 norm (Syn.shift p) normData) ≐
        sourceShortNorm (Syn.shift F) (Syn.shift X) (Syn.shift c) (Syn.shift b) (Syn.shift N) (Syn.shift k) (var 0))
    (cap : Γ.map Fm.shift ⊢[PRAAx] lt (var 0) (Syn.shift k) ⟶
      realOrder norm (expF f) normData (singleData (Syn.shift k) (Syn.shift R) (Syn.shift y))) :
    Γ ⊢[PRAAx] sourceNormCaps F X c b N k (raisedCapWith f p k R y two) := by
  refine .allI (.impI ?_)
  let sh (v : PTm n) := Syn.shift v
  let Δ := lt (var 0) (sh k) :: Γ.map Fm.shift
  have v := read.wk.impE (Prf.hyp0 : Δ ⊢[PRAAx] lt (var 0) (sh k))
  have h := cap.wk.impE (Prf.hyp0 : Δ ⊢[PRAAx] lt (var 0) (sh k))
  have observed := RationalValueBounds.upper_two_errors_same (unit_positive (sh p))
    (real_order_at norm (expF f) normData (singleData (sh k) (sh R) (sh y)) (sh p) (sh p) h)
  have exactObserved := RationalValueBounds.upper_congr v (.eqRefl _) (.eqRefl _) (.eqRefl _) observed
  have proof := order_of_upper_fraction _ _ _ _ (unit_positive (sh p)) exactObserved
  simpa only [Δ, sh, raisedCapWith, Syn.shift, RationalArithmetic.subst_add, subst_capAt, capAt, subst_fstT, subst_ap2,
    TerminalWeightedGramNamedCovolume.subst_singleData,
    GaussianEuclideanDistanceName.subst_fraction, GaussianCoefficientNameBounds.subst_unit,
    two, one, PTm.subst_succ, PTm.subst_zero] using proof

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceShortObserver
