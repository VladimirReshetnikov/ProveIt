import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalReturnedCost
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalDiskOutsidePolynomial
import IPRADerivations.Analysis.FiniteOperations.FiniteSums.GaussianUniformFiniteSumBound

/-! Read the actual exterior fold as a weighted sum of signed pole rows. -/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalExteriorFold

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalReciprocal (reciprocal)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalNaturalScale (natScale subst_natScale natScale_congr naturalPoint natScale_as_product
  natScale_product)
open GaussianRationalFiniteSum (sum subst_sum multiply_body_at sum_multiply)
open GaussianRationalFubini (rowBody columnBody rowSumBody columnSumBody row_entry column_entry
  row_sum_at column_sum_at rowFirst columnFirst)
open RetainedHorizontalCostDiskMask (diskBit subst_diskBit)
open RetainedHorizontalCostFold (diskData countBody count_body_at subst_diskData)
open RetainedHorizontalReturnedCost (exteriorFold outside_at subst_maskData)
open RetainedHorizontalDiskOutsidePolynomial (omittedPhysicalPoleSum subst_omittedPhysicalPoleSum
  omitted_physical_pole_at)
open RetainedRightContourRootSum (rootCell foldData subst_foldData cell_at rootContribution)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def gridData (J R a V B : PTm n) : PTm n :=
  pairT (diskData J R a) (foldData R V B)

ipra_subst gridData [subst_diskData,subst_foldData]

private def gridBody (top : Bool) : PTm 3 :=
  natScale (monus one (inst2 (countBody top) (var 1) (fstT (var 2))))
    (inst3 rootCell (var 0) (var 1) (sndT (var 2)))

private theorem grid_at (J R a V B j i : PTm n) (top : Bool) :
    Γ ⊢[PRAAx] inst3 (gridBody top) j i (gridData J R a V B) ≐
      natScale (monus one (diskBit J R a (entry R i) top)) (inst3 rootCell j i (foldData R V B)) := by
  change Γ ⊢[PRAAx] Syn.subst ![j,i,gridData J R a V B]
    (natScale (monus one (inst2 (countBody top) (var 1) (fstT (var 2))))
      (inst3 rootCell (var 0) (var 1) (sndT (var 2)))) ≐ _
  simp only [subst_natScale,PTm.subst_monus,PTm.subst_succ,PTm.subst_zero,
    subst_inst2,subst_inst3,subst_fstT,subst_sndT,Syn.subst_var,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val_two]
  exact natScale_congr
    (congrMonus (.eqRefl _) ((congrInst2 (countBody top) (.eqRefl _) (fst_pair _ _)).eqTrans
      (count_body_at J R a i top)))
    (congrInst3 rootCell (.eqRefl _) (.eqRefl _) (snd_pair _ _))

private theorem grid_column (J R a V B M i : PTm n) (top : Bool) :
    Γ ⊢[PRAAx] inst2 (columnSumBody (gridBody top)) i (pairT M (gridData J R a V B)) ≐
      natScale (monus one (diskBit J R a (entry R i) top)) (rootContribution R V B M i) := by
  let X := gridData J R a V B
  let Z := foldData R V B
  let f := columnBody rootCell
  let c := monus one (diskBit J R a (entry R i) top)
  let t := naturalPoint c
  refine (column_sum_at (gridBody top) i M X).eqTrans ?_
  change Γ ⊢[PRAAx] sum (columnBody (gridBody top)) M (pairT i X) ≐ natScale c (sum f M (pairT i Z))
  refine (GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))).eqTrans
    ((sum_multiply f t M (pairT i Z)).eqTrans (natScale_as_product c _).eqSymm)
  let sh (u : PTm n) := Syn.shift u
  let j : PTm (n+1) := var 0
  let Δ := lt j (sh M) :: Γ.map Fm.shift
  let mask := monus one (diskBit (sh J) (sh R) (sh a) (entry (sh R) (sh i)) top)
  let Z' := foldData (sh R) (sh V) (sh B)
  let X' := gridData (sh J) (sh R) (sh a) (sh V) (sh B)
  have h := (column_entry (Γ := Δ) (gridBody top) j (sh i) X').eqTrans
    ((grid_at (sh J) (sh R) (sh a) (sh V) (sh B) j (sh i) top).eqTrans
      ((natScale_as_product mask _).eqTrans
        (qmul_congr (.eqRefl _) (column_entry rootCell j (sh i) Z').eqSymm)))
  have eq := multiply_body_at (Γ := Δ) f (naturalPoint mask) j (pairT (sh i) Z')
  simpa only [X,Z,t,c,f,X',Z',mask,Δ,sh,Syn.shift,subst_pairT,subst_gridData,subst_foldData,
    subst_diskBit,subst_entry,PTm.subst_monus,PTm.subst_succ,PTm.subst_zero,
    GaussianRationalNaturalScale.subst_naturalPoint] using h.eqTrans eq.eqSymm

private theorem grid_row (J R a V B j : PTm n) (top : Bool) :
    Γ ⊢[PRAAx] inst2 (rowSumBody (gridBody top)) j (pairT (length R) (gridData J R a V B)) ≐
      qmul (entry B j) (omittedPhysicalPoleSum J R a (entry V j) top) := by
  let X := gridData J R a V B
  let t := entry B j
  refine (row_sum_at (gridBody top) j (length R) X).eqTrans ?_
  unfold omittedPhysicalPoleSum GaussianRationalBlockSums.maskedPrefix
  change Γ ⊢[PRAAx] sum (rowBody (gridBody top)) (length R) (pairT j X) ≐ qmul t (sum _ _ _)
  refine (GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))).eqTrans
    (sum_multiply _ t _ _)
  let sh (u : PTm n) := Syn.shift u
  let i : PTm (n+1) := var 0
  let Δ := lt i (sh (length R)) :: Γ.map Fm.shift
  let mask := monus one (diskBit (sh J) (sh R) (sh a) (entry (sh R) i) top)
  let w := entry (sh B) (sh j)
  let p := reciprocal (GaussianRationalMetric.qsub (entry (sh V) (sh j)) (entry (sh R) i))
  let X' := gridData (sh J) (sh R) (sh a) (sh V) (sh B)
  have cell : Δ ⊢[PRAAx] inst2 (rowBody (gridBody top)) i (pairT (sh j) X') ≐ qmul w (natScale mask p) :=
    (row_entry (Γ := Δ) (gridBody top) (sh j) i X').eqTrans
      ((grid_at (sh J) (sh R) (sh a) (sh V) (sh B) (sh j) i top).eqTrans
        ((natScale_congr (.eqRefl _) (cell_at (sh R) (sh V) (sh B) (sh j) i)).eqTrans
          (natScale_product mask w p).eqSymm))
  have read := omitted_physical_pole_at (Γ := Δ) (sh J) (sh R) (sh a) (entry (sh V) (sh j)) i top
  have use {f : PTm 2} {x u : PTm (n+1)} (h : Δ ⊢[PRAAx] inst2 f i x ≐ u) :
      Δ ⊢[PRAAx] inst2 (GaussianRationalFiniteSum.multiplyBody f) i (pairT w x) ≐ qmul w u :=
    (multiply_body_at f w i x).eqTrans (qmul_congr (.eqRefl _) h)
  have mult := use read
  simpa only [X,X',t,w,Δ,sh,Syn.shift,subst_pairT,subst_gridData,subst_diskData,subst_entry,
    RetainedHorizontalDiskOutsidePolynomial.subst_chartPoleData] using
    cell.eqTrans mult.eqSymm

private def exteriorRowData (J R a V B : PTm n) : PTm n :=
  pairT (diskData J R a) (pairT V B)

ipra_subst exteriorRowData [subst_diskData]

private def exteriorRowBody (top : Bool) : PTm 2 :=
  let d := fstT (var 1)
  let p := fstT d
  let w := sndT (var 1)
  qmul (entry (sndT w) (var 0))
    (omittedPhysicalPoleSum (fstT p) (sndT p) (sndT d) (entry (fstT w) (var 0)) top)

private theorem exterior_row_at (J R a V B j : PTm n) (top : Bool) :
    Γ ⊢[PRAAx] inst2 (exteriorRowBody top) j (exteriorRowData J R a V B) ≐
      qmul (entry B j) (omittedPhysicalPoleSum J R a (entry V j) top) := by
  simp only [inst2,exteriorRowBody,subst_qmul,subst_omittedPhysicalPoleSum,subst_entry,
    subst_fstT,subst_sndT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  have h := fst_pair (Γ := Γ) (diskData J R a) (pairT V B)
  have w := snd_pair (Γ := Γ) (diskData J R a) (pairT V B)
  ipra_congr (qmul (entry (var 0) (var 1))
    (omittedPhysicalPoleSum (var 2) (var 3) (var 4) (entry (var 5) (var 1)) top) : PTm 6)
    with [w.sndE,.eqRefl j,h.fstE.fstE,h.fstE.sndE,h.sndE,w.fstE]
    using [exteriorRowData,diskData,subst_omittedPhysicalPoleSum]

/-- The literal complementary returned-root fold equals the weighted
signed pole row sum over the same original query and weight tables. -/
theorem exterior_fold_as_rows (J R a V B M : PTm n) (top : Bool) :
    Γ ⊢[PRAAx] exteriorFold J R a V B M top ≐
      sum (exteriorRowBody top) M (exteriorRowData J R a V B) := by
  let X := gridData J R a V B
  have col : Γ ⊢[PRAAx] exteriorFold J R a V B M top ≐ columnFirst (gridBody top) M (length R) X := by
    unfold exteriorFold columnFirst
    refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
    let sh (u : PTm n) := Syn.shift u
    let i : PTm (n+1) := var 0
    let Δ := lt i (sh (length R)) :: Γ.map Fm.shift
    let f := columnSumBody rootCell
    let Z := foldData (sh R) (sh V) (sh B)
    have read := (outside_at (Γ := Δ) f (sh J) (sh R) (sh a) (pairT (sh M) Z) i top).eqTrans
      (natScale_congr (.eqRefl _) (column_sum_at rootCell i (sh M) Z))
    simpa only [X,Z,f,Δ,sh,Syn.shift,subst_pairT,subst_maskData,subst_foldData,subst_gridData,
      rootContribution] using
      read.eqTrans (grid_column (sh J) (sh R) (sh a) (sh V) (sh B) (sh M) i top).eqSymm
  have row : Γ ⊢[PRAAx] rowFirst (gridBody top) M (length R) X ≐
      sum (exteriorRowBody top) M (exteriorRowData J R a V B) := by
    unfold rowFirst
    refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
    let sh (u : PTm n) := Syn.shift u
    let j : PTm (n+1) := var 0
    let Δ := lt j (sh M) :: Γ.map Fm.shift
    simpa only [X,Δ,sh,Syn.shift,subst_pairT,subst_length,subst_gridData,subst_exteriorRowData] using
      (grid_row (Γ := Δ) (sh J) (sh R) (sh a) (sh V) (sh B) j top).eqTrans
        (exterior_row_at (sh J) (sh R) (sh a) (sh V) (sh B) j top).eqSymm
  exact col.eqTrans ((GaussianRationalFubini.fubini (gridBody top) M (length R) X).eqSymm.eqTrans row)


open GaussianRationalMetric (bounded subst_bounded)
open GaussianRationalReciprocal (bound_congr bounded_product bounded_product_one_left normNumerator)
open GaussianRationalHorner (positive_product)
open GaussianRationalTravelScaling (inverse)
open GaussianDominantPairAlgebra (radius_bounded)
open GaussianCoefficientNameBounds (bounded_radius_mono)
open GaussianUniformFiniteSumBound (uniform_sum_bound)
open GaussianTaylorSplitLogDerivative (logDerivative)
open RetainedHorizontalDiskOutsidePolynomial
  (poleClearance outsidePolynomial subst_outsidePolynomial omitted_physical_log_derivative outside_norm_positive)
open RetainedHorizontalDiskSelectedRoots (normalizedRoot subst_normalizedRoot)
open RetainedHorizontalContourClearance (heightGuard height_guard_at subst_heightGuard factor_lower)
open RetainedHorizontalContourFold (queryRows subst_queryRows query_lookup)
open RetainedHorizontalContourGeometry (rowCount subst_rowCount)
open RetainedHorizontalReturnedCost (weightBounds subst_weightBounds)
ipra_subst logDerivative [GaussianRationalHorner.subst_qmul,GaussianRationalReciprocal.subst_reciprocal,
  GaussianRationalHorner.subst_evaluate,GaussianRationalHornerDerivative.subst_evaluate]

/-- The remaining signed analytic cap, stated on the computed complementary
polynomial at exactly the active horizontal queries. -/
def chartLogCaps (J R a lead V M A E : PTm n) (top : Bool) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift M) ⟶ bounded
    (logDerivative (outsidePolynomial (Syn.shift J) (Syn.shift R) (Syn.shift a) (Syn.shift lead) top)
      (normalizedRoot (Syn.shift J) (entry (Syn.shift V) (var 0)) top))
    (Syn.shift A) (Syn.shift E))

ipra_subst chartLogCaps [subst_logDerivative,subst_outsidePolynomial,subst_normalizedRoot,
  Syn.subst_shift,Syn.shift_subst]

private theorem chart_log_cap_at (J R a lead V M A E j : PTm n) (top : Bool)
    (cap : Γ ⊢[PRAAx] chartLogCaps J R a lead V M A E top) (hj : Γ ⊢[PRAAx] lt j M) :
    Γ ⊢[PRAAx] bounded
      (logDerivative (outsidePolynomial J R a lead top) (normalizedRoot J (entry V j) top)) A E := by
  have read := cap.allE j
  simp only [Fm.subst_imp,subst_lt,subst_bounded,subst_logDerivative,subst_outsidePolynomial,
    subst_normalizedRoot,subst_entry,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] at read
  exact read.impE hj

private theorem query_pole_clearance (J R S L tpos tneg G j : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hG : Γ ⊢[PRAAx] le one G)
    (guard : Γ ⊢[PRAAx] heightGuard R S tpos tneg one G)
    (hj : Γ ⊢[PRAAx] lt j (rowCount S L)) :
    Γ ⊢[PRAAx] poleClearance R (entry (queryRows J S L tpos tneg) j) G := by
  let z := entry (queryRows J S L tpos tneg) j
  refine .allI (.impI ?_)
  let sh (t : PTm n) := Syn.shift t
  let i : PTm (n+1) := var 0
  let Δ := lt i (length (sh R)) :: Γ.map Fm.shift
  have h' : Δ ⊢[PRAAx] heightGuard (sh R) (sh S) (sh tpos) (sh tneg) one (sh G) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,subst_heightGuard,PTm.subst_succ,PTm.subst_zero] using guard.shift.wk
  have hj' : Δ ⊢[PRAAx] lt (sh j) (rowCount (sh S) (sh L)) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,subst_lt,subst_rowCount] using hj.shift.wk
  have read := query_lookup (Γ := Δ) (sh J) (sh S) (sh L) (sh tpos) (sh tneg) (sh j) hj'
  have hS' : Δ ⊢[PRAAx] le one (sh S) := (Order.shift_one_le hS).wk
  have hG' : Δ ⊢[PRAAx] le one (sh G) := (Order.shift_one_le hG).wk
  have gap := factor_lower (sh J) (sh L+sh j) (sh S) (sh tpos) (sh tneg) (entry (sh R) i)
    one (sh G) hS' hG' (height_guard_at (sh R) (sh S) (sh tpos) (sh tneg) one (sh G) i h' Prf.hyp0)
  simpa only [sh,z,Δ,Syn.shift,subst_entry,subst_queryRows] using
    GaussianRationalLowerBounds.lower_congr
      (GaussianRationalSyntheticDivision.qsub_congr read (.eqRefl _)).eqSymm (.eqRefl _) (.eqRefl _) gap

private theorem bounded_inverse_radius : Γ ⊢[PRAAx] bounded (inverse (num 63) (num 32)) one one := by
  have h63 : Γ ⊢[PRAAx] le one (num 63 : PTm n) := Common.one_le_succ (num 62)
  have grow : Γ ⊢[PRAAx] le (num 32 : PTm n) (num 63) :=
    le_of_eq_add (d := num 31) (by ipra_ring)
  exact bounded_radius_mono _ _ _ _ _ h63 (le_refl one)
    (le_congr (Common.mul_one_right _).eqSymm (one_mul _).eqSymm grow) (radius_bounded _ _ h63)

/-- A common real-norm cap for all literal unweighted exterior rows. -/
def physicalRowCaps (J R a V M A E : PTm n) (top : Bool) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift M) ⟶ bounded
    (omittedPhysicalPoleSum (Syn.shift J) (Syn.shift R) (Syn.shift a) (entry (Syn.shift V) (var 0)) top)
    (Syn.shift A) (Syn.shift E))

ipra_subst physicalRowCaps [subst_omittedPhysicalPoleSum,Syn.subst_shift,Syn.shift_subst]

/-- Pay the complete complementary fold from a uniform bound on its
actual weighted signed rows. -/
theorem exterior_fold_of_weighted_row_caps (J R a V B M A E : PTm n) (top : Bool)
    (hE : Γ ⊢[PRAAx] le one E)
    (caps : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift M) ⟶ bounded
      (qmul (entry (Syn.shift B) (var 0)) (omittedPhysicalPoleSum (Syn.shift J) (Syn.shift R)
        (Syn.shift a) (entry (Syn.shift V) (var 0)) top)) (Syn.shift A) (Syn.shift E))) :
    Γ ⊢[PRAAx] bounded (exteriorFold J R a V B M top) (M*A) E := by
  refine bound_congr (exterior_fold_as_rows J R a V B M top).eqSymm (.eqRefl _) (.eqRefl _)
    (uniform_sum_bound _ _ _ _ _ hE (.allI (.impI ?_)))
  let sh (t : PTm n) := Syn.shift t
  let j : PTm (n+1) := var 0
  let Δ := lt j (sh M) :: Γ.map Fm.shift
  have live : Δ ⊢[PRAAx] lt j (sh M) := Prf.hyp0
  have row := caps.allOpen.wk.impE live
  have read := exterior_row_at (Γ := Δ) (sh J) (sh R) (sh a) (sh V) (sh B) j top
  simpa only [Δ,sh,Syn.shift,subst_exteriorRowData] using
    bound_congr read.eqSymm (.eqRefl _) (.eqRefl _) row

/-- A physical exterior row bound pays the actual weighted exterior fold
with the same original queries and weights. -/
theorem exterior_fold_of_row_caps (J R a V B M K D A E : PTm n) (top : Bool)
    (hD : Γ ⊢[PRAAx] le one D) (hE : Γ ⊢[PRAAx] le one E)
    (weights : Γ ⊢[PRAAx] weightBounds B M K D)
    (caps : Γ ⊢[PRAAx] physicalRowCaps J R a V M A E top) :
    Γ ⊢[PRAAx] bounded (exteriorFold J R a V B M top) (M*(K*A)) (D*E) := by
  refine bound_congr (exterior_fold_as_rows J R a V B M top).eqSymm (.eqRefl _) (.eqRefl _)
    (uniform_sum_bound _ _ _ _ _ (positive_product _ _ hD hE) (.allI (.impI ?_)))
  let sh (t : PTm n) := Syn.shift t
  let j : PTm (n+1) := var 0
  let Δ := lt j (sh M) :: Γ.map Fm.shift
  have jM : Δ ⊢[PRAAx] lt j (sh M) := Prf.hyp0
  have wb : Δ ⊢[PRAAx] weightBounds (sh B) (sh M) (sh K) (sh D) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,subst_weightBounds] using weights.shift.wk
  have wm : Δ ⊢[PRAAx] bounded (entry (sh B) j) (sh K) (sh D) := by
    have wb' := wb.allE j
    simp only [Fm.subst_imp,subst_lt,subst_bounded,subst_entry,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] at wb'
    exact wb'.impE jM
  have cb : Δ ⊢[PRAAx] physicalRowCaps (sh J) (sh R) (sh a) (sh V) (sh M) (sh A) (sh E) top := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,subst_physicalRowCaps] using caps.shift.wk
  have row : Δ ⊢[PRAAx] bounded (omittedPhysicalPoleSum (sh J) (sh R) (sh a) (entry (sh V) j) top) (sh A) (sh E) := by
    have c := cb.allE j
    simp only [Fm.subst_imp,subst_lt,subst_bounded,subst_omittedPhysicalPoleSum,subst_entry,Syn.subst_var,
      Syn.inst_zero,Syn.subst_inst_shift] at c
    exact c.impE jM
  have total := bounded_product _ _ _ _ _ _ (Order.shift_one_le hD).wk (Order.shift_one_le hE).wk wm row
  have read := exterior_row_at (Γ := Δ) (sh J) (sh R) (sh a) (sh V) (sh B) j top
  simpa only [Δ,sh,Syn.shift,subst_exteriorRowData,PTm.subst_mul] using
    bound_congr read.eqSymm (.eqRefl _) (.eqRefl _) total

/-- Pay the signed exterior horizontal fold from a chart logarithmic
derivative bound. The original horizontal clearance pays the denominator
of every actual row, including after changing to chart coordinates. -/
theorem horizontal_exterior_fold_of_chart_caps
    (p y h J R a lead S L tpos tneg G K D A E : PTm n) (top : Bool)
    (hS : Γ ⊢[PRAAx] le one S) (hG : Γ ⊢[PRAAx] le one G)
    (hD : Γ ⊢[PRAAx] le one D) (hE : Γ ⊢[PRAAx] le one E)
    (hLead : Γ ⊢[PRAAx] le one (normNumerator lead))
    (guard : Γ ⊢[PRAAx] heightGuard R S tpos tneg one G)
    (weights : Γ ⊢[PRAAx] weightBounds
      (RetainedHorizontalContourFold.weightRows p y h S L tpos tneg) (rowCount S L) K D)
    (cap : Γ ⊢[PRAAx] chartLogCaps J R a lead (queryRows J S L tpos tneg) (rowCount S L) A E top) :
    let V := queryRows J S L tpos tneg
    let B := RetainedHorizontalContourFold.weightRows p y h S L tpos tneg
    let M := rowCount S L
    Γ ⊢[PRAAx] bounded (exteriorFold J R a V B M top) (M*(K*A)) (D*E) := by
  let V := queryRows J S L tpos tneg
  let B := RetainedHorizontalContourFold.weightRows p y h S L tpos tneg
  let M := rowCount S L
  refine exterior_fold_of_row_caps J R a V B M K D A E top hD hE weights (.allI (.impI ?_))
  let sh (t : PTm n) := Syn.shift t
  let j : PTm (n+1) := var 0
  let Δ := lt j (sh M) :: Γ.map Fm.shift
  let z := entry (sh V) j
  have hj : Δ ⊢[PRAAx] lt j (rowCount (sh S) (sh L)) := by
    have h0 : Δ ⊢[PRAAx] lt j (sh M) := Prf.hyp0
    simpa only [M,sh,Syn.shift,subst_rowCount] using h0
  have hG' : Δ ⊢[PRAAx] le one (sh G) := (Order.shift_one_le hG).wk
  have guard' : Δ ⊢[PRAAx] heightGuard (sh R) (sh S) (sh tpos) (sh tneg) one (sh G) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,subst_heightGuard,PTm.subst_succ,PTm.subst_zero] using guard.shift.wk
  have gap : Δ ⊢[PRAAx] poleClearance (sh R) z (sh G) := by
    simpa only [z,V,sh,Δ,Syn.shift,subst_queryRows] using
      query_pole_clearance (sh J) (sh R) (sh S) (sh L) (sh tpos) (sh tneg) (sh G) j
        (Order.shift_one_le hS).wk hG' guard' hj
  have hl : Δ ⊢[PRAAx] le one (normNumerator (sh lead)) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,subst_le,PTm.subst_succ,PTm.subst_zero,
      GaussianRationalReciprocal.normNumerator,ComplexLogarithmRemainder.subst_normSq,GaussianRationalL1.subst_rawGaussian] using hLead.shift.wk
  have eq := omitted_physical_log_derivative (sh J) (sh R) (sh a) (sh lead) z (sh G) top hG' gap
    (outside_norm_positive _ _ _ _ _ _ top hG' gap hl)
  have ca : Δ ⊢[PRAAx] chartLogCaps (sh J) (sh R) (sh a) (sh lead) (sh V) (sh M) (sh A) (sh E) top := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,subst_chartLogCaps] using cap.shift.wk
  have jM : Δ ⊢[PRAAx] lt j (sh M) := Prf.hyp0
  have b := chart_log_cap_at _ _ _ _ _ _ _ _ j top ca jM
  have hE' : Δ ⊢[PRAAx] le one (sh E) := (Order.shift_one_le hE).wk
  exact bound_congr eq.eqSymm (one_mul _) (.eqRefl _)
    (bounded_product_one_left hE' bounded_inverse_radius b)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalExteriorFold
