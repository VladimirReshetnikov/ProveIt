import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Left.RetainedLeftBinMask
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Left.RetainedLeftKernelBinBounds
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Left.RetainedLeftReportCostAggregation
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Left.RetainedLeftWeightedReportBudget
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Left.RetainedLeftContourClearance
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.RetainedContourGuardScaling

/-! The masked Gaussian sum on one literal left contour row. -/

set_option autoImplicit false
set_option maxHeartbeats 670000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLeftMaskedPoleFold

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BoundedSyntax (ltBit lt_bit_cases lt_bit_one_iff)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel_one sel_zero)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GeneratedExponentTables (block)
open NonprincipalExponentTaylorSplit (roots status)
open GaussianNamedNaturalScale (natural_point_bound)
open GaussianCoefficientNameBounds (bounded_radius_mono)
open GaussianRationalFiniteSum (sum subst_sum)
open GaussianRationalFubini (row_entry)
open GaussianRationalHorner (qadd canonical_congr qmul_canonical positive_product)
open GaussianRationalMetric (bounded qsub subst_bounded subst_qsub)
open GaussianRationalNaturalScale (natScale subst_natScale natScale_congr natScale_as_product
  natScale_one_canonical natScale_add)
open GaussianRationalReciprocal (bound_congr bounded_product)
open GaussianRationalSyntheticDivision (qadd_congr)
open RetainedHorizontalCostSample (roundedNumerator subst_roundedNumerator subst_reportHeightDivisions
  subst_safetyDenominator)
open RetainedHorizontalPassingMark (valueRounding)
open RetainedHorizontalContourFold (retained_fold_eq_of_guard)
open RetainedHorizontalMarkedResidual (height_mesh_positive safety_positive)
open RetainedHorizontalReturnedCost (termBounds sum_cost_bound)
open RetainedLeftContourClearance (left_denominator_guard)
open RetainedLeftContourFold (queryRows subst_queryRows weightRows subst_weightRows quotientSample)
open RetainedLeftKernelBinBounds (actual_left_cell_cost_bound)
open RetainedLeftBinDiskCount (binaryMask subst_binaryMask)
open RetainedLeftBinMask (dataTable subst_dataTable binary_mask_congr table_binary_at)
open RetainedLeftMarkAggregate (findMark)
open RetainedLeftReportCellTransport (reportIndex actual_left_report_cell)
open RetainedLeftReportCostAggregation (maskedRowCost rowData subst_rowData row_at subst_valueRounding
  subst_heightNumerator subst_meshDenominator subst_leftNumerator)
open RetainedLeftWeightedLocalRows (actualRowBody actualRowData subst_actualRowData actual_row_at signed_node_factors
  assignedBinData subst_assignedBinData assignedBinWeight)
open RetainedLeftWeightedReportBudget (weighted_left_rows_le_report_budget)
open RetainedLeftWeightedScore (binCaps reportScoreBody reportScoreData reportBudget find_weighted_mark_of_bin_caps)
open RetainedRectangleRootSelection (heightNumerator leftNumerator meshDenominator)
open RetainedContourGuardScaling (real_guard_scale)
open RetainedRightContourRootSum (rootCell foldData subst_foldData cell_at perRootFold)
open RetainedSelectedMeshSchedule (reportHeightDivisions reportLeftDivisions safetyDenominator)
open RetainedVerticalContourClearance (realGuard subst_realGuard)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def maskedBody (mask : PTm 2) : PTm 2 :=
  natScale (inst2 mask (var 0) (fstT (var 1)))
    (inst2 (GaussianRationalFubini.rowBody rootCell) (var 0) (sndT (var 1)))

/-- At one literal contour query take exactly those returned contributions
selected by the supplied bin mask. -/
def maskedWeightedRow (mask : PTm 2) (R V T j p : PTm n) : PTm n :=
  sum (maskedBody mask) (length R) (pairT p (pairT j (foldData R V T)))

private theorem masked_at (mask : PTm 2) (R V T j p k : PTm n) :
    Γ ⊢[PRAAx] inst2 (maskedBody mask) k (pairT p (pairT j (foldData R V T))) ≐
      natScale (inst2 mask k p) (inst3 rootCell j k (foldData R V T)) := by
  change Γ ⊢[PRAAx] Syn.subst ![k, pairT p (pairT j (foldData R V T))] (maskedBody mask) ≐ _
  simp only [maskedBody,subst_natScale,subst_inst2,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  exact natScale_congr (congrInst2 mask (.eqRefl _) (fst_pair _ _))
    ((congrInst2 (GaussianRationalFubini.rowBody rootCell) (.eqRefl _) (snd_pair _ _)).eqTrans
      (row_entry rootCell j k (foldData R V T)))

/-- Sum the paid rounded reciprocal bounds on one row against the very
same mask used for its literal Gaussian root contributions. -/
theorem masked_weighted_row_bound (mask : PTm 2) (R V T j p K E : PTm n)
    (hE : Γ ⊢[PRAAx] le one E)
    (cellCosts : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (length R)) ⟶
      bounded (inst3 rootCell (Syn.shift j) (var 0) (Syn.shift (foldData R V T)))
        (Syn.shift K*roundedNumerator (valueRounding (Syn.shift R)) (safetyDenominator (Syn.shift R))
          (qsub (entry (Syn.shift V) (Syn.shift j)) (entry (Syn.shift R) (var 0)))) (Syn.shift E))) :
    Γ ⊢[PRAAx] bounded (maskedWeightedRow mask R V T j p)
      (K*maskedRowCost mask R p (entry V j)) E := by
  let sh (u : PTm n) := Syn.shift u
  let G := RetainedLeftReportCostAggregation.rowBody mask
  let z := entry V j
  apply sum_cost_bound (maskedBody mask) G (length R) (pairT p (pairT j (foldData R V T)))
    (rowData R p z) K E hE
  refine .allI (.impI ?_)
  let k : PTm (n+1) := var 0
  let Δ := lt k (sh (length R)) :: Γ.map Fm.shift
  let u := inst2 mask k (sh p)
  let v := inst3 rootCell (sh j) k (foldData (sh R) (sh V) (sh T))
  let c := roundedNumerator (valueRounding (sh R)) (safetyDenominator (sh R))
    (qsub (entry (sh V) (sh j)) (entry (sh R) k))
  have live : Δ ⊢[PRAAx] lt k (sh (length R)) := .hyp0
  have vb : Δ ⊢[PRAAx] bounded v (sh K*c) (sh E) := by
    simpa only [Δ,k,sh,Syn.shift,v,c,subst_foldData] using cellCosts.allOpen.wk.impE live
  have scale := bounded_product _ _ _ _ _ _ (le_refl one) (Order.shift_one_le hE).wk
    (natural_point_bound (Γ := Δ) u) vb
  have x := (masked_at (Γ := Δ) mask (sh R) (sh V) (sh T) (sh j) (sh p) k).eqTrans
    (natScale_as_product u v)
  have cost := row_at (Γ := Δ) mask (sh R) (sh p) (entry (sh V) (sh j)) k
  have radius : Δ ⊢[PRAAx] u*(sh K*c) ≐ sh K*inst2 G k (rowData (sh R) (sh p) (entry (sh V) (sh j))) :=
    (by ipra_ring : Δ ⊢[PRAAx] u*(sh K*c) ≐ sh K*(u*c)).eqTrans
      (congrMul (.eqRefl _) cost.eqSymm)
  simpa only [termBounds,Δ,k,sh,Syn.shift,z,subst_pairT,subst_foldData,subst_rowData,subst_entry] using
    bound_congr x.eqSymm radius (one_mul _) scale

/-- On the selected real-clearance mark, pay the entire masked row by the
stored kernel-weight bound times the exact rounded row cost. -/
theorem actual_left_masked_pole_row_bound (mask : PTm 2) (p y h J R N a b A j data K D : PTm n)
    (hA : Γ ⊢[PRAAx] le one A) (hN : Γ ⊢[PRAAx] le one N)
    (hD : Γ ⊢[PRAAx] le one D)
    (hj : Γ ⊢[PRAAx] lt j (two*(A*heightNumerator J N (reportHeightDivisions R) b)))
    (guard : let Q := reportHeightDivisions R
      Γ ⊢[PRAAx] realGuard R J (leftNumerator N Q a) (meshDenominator N Q) one (safetyDenominator R))
    (weight : let Q := reportHeightDivisions R
      let S := A*meshDenominator N Q
      let L := A*leftNumerator N Q a
      let U := A*heightNumerator J N Q b
      Γ ⊢[PRAAx] bounded (entry (weightRows p y h S L U) j) K D) :
    let Q := reportHeightDivisions R
    let S := A*meshDenominator N Q
    let L := A*leftNumerator N Q a
    let U := A*heightNumerator J N Q b
    let V := queryRows J S L U
    let T := weightRows p y h S L U
    Γ ⊢[PRAAx] bounded (maskedWeightedRow mask R V T j data)
      (K*maskedRowCost mask R data (entry V j)) (D*valueRounding R) := by
  intro Q S L U V T
  have pos := positive_product (Γ := Γ) D (valueRounding R) hD (Common.one_le_succ _)
  refine masked_weighted_row_bound mask R V T j data K (D*valueRounding R) pos (.allI (.impI ?_))
  let sh (u : PTm n) := Syn.shift u
  let k : PTm (n+1) := var 0
  let Δ := lt k (sh (length R)) :: Γ.map Fm.shift
  let Q' := reportHeightDivisions (sh R)
  let S' := sh A*meshDenominator (sh N) Q'
  let L' := sh A*leftNumerator (sh N) Q' (sh a)
  let U' := sh A*heightNumerator (sh J) (sh N) Q' (sh b)
  have inRow : Δ ⊢[PRAAx] lt (sh j) (two*U') := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,subst_lt,PTm.subst_mul,two,one,PTm.subst_succ,PTm.subst_zero,
      U',Q',subst_heightNumerator,subst_reportHeightDivisions] using hj.shift.wk (ψ := lt k (sh (length R)))
  have inRoots : Δ ⊢[PRAAx] lt k (length (sh R)) := by
    simpa only [Δ,sh,Syn.shift,subst_length] using (Prf.hyp0 : Δ ⊢[PRAAx] lt k (sh (length R)))
  have good : Δ ⊢[PRAAx] realGuard (sh R) (sh J) (leftNumerator (sh N) Q' (sh a)) (meshDenominator (sh N) Q')
      one (safetyDenominator (sh R)) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,Q',subst_realGuard,subst_leftNumerator,subst_meshDenominator,
      subst_reportHeightDivisions,subst_safetyDenominator,one,PTm.subst_succ,PTm.subst_zero] using
        guard.shift.wk (ψ := lt k (sh (length R)))
  have paid : Δ ⊢[PRAAx] bounded (entry (weightRows (sh p) (sh y) (sh h) S' L' U') (sh j)) (sh K) (sh D) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,S',L',U',Q',subst_bounded,subst_entry,subst_weightRows,PTm.subst_mul,
      subst_leftNumerator,subst_meshDenominator,subst_heightNumerator,subst_reportHeightDivisions] using
        weight.shift.wk (ψ := lt k (sh (length R)))
  have cell := actual_left_cell_cost_bound (sh p) (sh y) (sh h) (sh J) (sh R) (sh N) (sh a) (sh b) (sh A)
    (sh j) k (sh K) (sh D) (Order.shift_one_le hA).wk (Order.shift_one_le hN).wk (Order.shift_one_le hD).wk
    inRow inRoots good paid
  simpa only [Δ,sh,k,Syn.shift,V,T,S,L,U,Q,subst_foldData,subst_queryRows,subst_weightRows,PTm.subst_mul,
    subst_valueRounding,subst_meshDenominator,subst_leftNumerator,subst_heightNumerator,subst_reportHeightDivisions,
    subst_entry] using cell

private def contourData (R V T F U lowerBins upperBins : PTm n) : PTm n :=
  pairT (foldData R V T) (pairT (pairT F U) (pairT lowerBins upperBins))

ipra_subst contourData [subst_foldData]

private def contourBody (mask : PTm 2) : PTm 2 :=
  let x := fstT (var 1)
  let y := sndT (var 1)
  let f := fstT y
  let bins := sndT y
  let R := fstT x
  let j := var 0
  let p := assignedBinData R (fstT f) (sndT f) (fstT bins) (sndT bins) j
  sum (maskedBody mask) (length R) (pairT p (pairT j x))

private theorem contour_row_at (mask : PTm 2) (R V T F U lowerBins upperBins j : PTm n) :
    Γ ⊢[PRAAx] inst2 (contourBody mask) j (contourData R V T F U lowerBins upperBins) ≐
      maskedWeightedRow mask R V T j (assignedBinData R F U lowerBins upperBins j) := by
  let packed := contourData R V T F U lowerBins upperBins
  change Γ ⊢[PRAAx] inst2 (contourBody mask) j packed ≐ _
  simp only [contourBody,inst2,subst_sum,subst_length,subst_assignedBinData,subst_pairT,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  let x := foldData R V T
  let f := pairT F U
  let bins := pairT lowerBins upperBins
  have root := fst_pair (Γ := Γ) x (pairT f bins)
  have data := snd_pair (Γ := Γ) x (pairT f bins)
  have r : Γ ⊢[PRAAx] fstT (fstT packed) ≐ R := root.fstE
  have bin : Γ ⊢[PRAAx] assignedBinData (fstT (fstT packed))
      (fstT (fstT (sndT packed))) (sndT (fstT (sndT packed)))
      (fstT (sndT (sndT packed))) (sndT (sndT (sndT packed))) j ≐ assignedBinData R F U lowerBins upperBins j := by
    ipra_congr (assignedBinData (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
      with [r,data.fstE.fstE,data.fstE.sndE,data.sndE.fstE,data.sndE.sndE,.eqRefl j]
      using [subst_assignedBinData,packed,contourData,x,f,bins]
  have len : Γ ⊢[PRAAx] length (fstT (fstT packed)) ≐ length R := by
    ipra_congr (length (var 0) : PTm 1) with [r] using [subst_length]
  exact GaussianRationalFiniteSum.sum_index_congr _ len (congrPairT bin (congrPairT (.eqRefl j) root))

/-- Sum only the selected poles at each original refined left query. The
selected set follows the literal signed bin assignment of that row. -/
def selectedFold (mask : PTm 2) (R V T F U lowerBins upperBins : PTm n) : PTm n :=
  sum (contourBody mask) (two*U) (contourData R V T F U lowerBins upperBins)

/-- Bounds for the stored differential-weighted samples in the same
bin-specific units as the reported pole score. -/
def signedWeightBounds (J H R F U T C D : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift (two*U)) ⟶
    bounded (entry (Syn.shift T) (var 0))
      (Syn.shift C*assignedBinWeight (Syn.shift J) (Syn.shift H) (Syn.shift R) (Syn.shift F) (Syn.shift U) (var 0))
      (Syn.shift D))

/-- The whole selected Gaussian pole fold is bounded by the exact weighted
row costs on the same mesh when the literal stored kernel weights are paid. -/
theorem actual_left_masked_pole_fold_bound (mask : PTm 2) (p y h J H R N a b A lowerBins upperBins C D : PTm n)
    (hA : Γ ⊢[PRAAx] le one A) (hN : Γ ⊢[PRAAx] le one N) (hD : Γ ⊢[PRAAx] le one D)
    (guard : let Q := reportHeightDivisions R
      Γ ⊢[PRAAx] realGuard R J (leftNumerator N Q a) (meshDenominator N Q) one (safetyDenominator R))
    (weights : let Q := reportHeightDivisions R
      let U := A*heightNumerator J N Q b
      let T := weightRows p y h (A*meshDenominator N Q) (A*leftNumerator N Q a) U
      Γ ⊢[PRAAx] signedWeightBounds J H R (A*(num 8*N)) U T C D) :
    let Q := reportHeightDivisions R
    let F := A*(num 8*N)
    let S := A*meshDenominator N Q
    let L := A*leftNumerator N Q a
    let U := A*heightNumerator J N Q b
    let V := queryRows J S L U
    let T := weightRows p y h S L U
    Γ ⊢[PRAAx] bounded (selectedFold mask R V T F U lowerBins upperBins)
      (C*ap2 (sumF (actualRowBody mask)) (two*U) (actualRowData J H R F U V lowerBins upperBins)) (D*valueRounding R) := by
  intro Q F S L U V T
  have pos := positive_product (Γ := Γ) D (valueRounding R) hD (Common.one_le_succ _)
  refine sum_cost_bound (contourBody mask) (actualRowBody mask) (two*U) (contourData R V T F U lowerBins upperBins)
    (actualRowData J H R F U V lowerBins upperBins) C (D*valueRounding R) pos (.allI (.impI ?_))
  let sh (u : PTm n) := Syn.shift u
  let j : PTm (n+1) := var 0
  let Δ := lt j (sh (two*U)) :: Γ.map Fm.shift
  let Q' := reportHeightDivisions (sh R)
  let F' := sh A*(num 8*sh N)
  let S' := sh A*meshDenominator (sh N) Q'
  let L' := sh A*leftNumerator (sh N) Q' (sh a)
  let U' := sh A*heightNumerator (sh J) (sh N) Q' (sh b)
  let V' := queryRows (sh J) S' L' U'
  let T' := weightRows (sh p) (sh y) (sh h) S' L' U'
  let w := assignedBinWeight (sh J) (sh H) (sh R) F' U' j
  let data := assignedBinData (sh R) F' U' (sh lowerBins) (sh upperBins) j
  have live : Δ ⊢[PRAAx] lt j (sh (two*U)) := .hyp0
  have inRows : Δ ⊢[PRAAx] lt j (two*U') := by
    simpa only [Δ,sh,Syn.shift,U,U',Q,Q',PTm.subst_mul,two,one,PTm.subst_succ,PTm.subst_zero,
      subst_heightNumerator,subst_reportHeightDivisions] using live
  have good : Δ ⊢[PRAAx] realGuard (sh R) (sh J) (leftNumerator (sh N) Q' (sh a)) (meshDenominator (sh N) Q')
      one (safetyDenominator (sh R)) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,Q',subst_realGuard,subst_leftNumerator,subst_meshDenominator,
      subst_reportHeightDivisions,subst_safetyDenominator,one,PTm.subst_succ,PTm.subst_zero] using
        guard.shift.wk (ψ := lt j (sh (two*U)))
  have paid : Δ ⊢[PRAAx] bounded (entry T' j) (sh C*w) (sh D) := by
    simpa only [Δ,sh,Syn.shift,T',w,F',S',L',U',Q',PTm.subst_mul,PTm.subst_num,
      subst_weightRows,subst_entry,subst_meshDenominator,subst_leftNumerator,subst_heightNumerator,
      subst_reportHeightDivisions] using weights.allOpen.wk.impE live
  have row := actual_left_masked_pole_row_bound mask (sh p) (sh y) (sh h) (sh J) (sh R) (sh N) (sh a) (sh b) (sh A)
    j data (sh C*w) (sh D) (Order.shift_one_le hA).wk (Order.shift_one_le hN).wk (Order.shift_one_le hD).wk
    inRows good paid
  have source := contour_row_at (Γ := Δ) mask (sh R) V' T' F' U' (sh lowerBins) (sh upperBins) j
  have cost := (actual_row_at (Γ := Δ) mask (sh J) (sh H) (sh R) F' U' V' (sh lowerBins) (sh upperBins) j).eqTrans
    (signed_node_factors mask (sh J) (sh H) (sh R) F' U' V' (sh lowerBins) (sh upperBins) j)
  have scale := (mul_assoc (Γ := Δ) (sh C) w (maskedRowCost mask (sh R) data (entry V' j))).eqTrans
    (congrMul (.eqRefl _) cost.eqSymm)
  simpa only [Δ,sh,j,Syn.shift,F,F',S,S',L,L',U,U',V,V',T,T',Q,Q',subst_contourData,subst_actualRowData,
    subst_queryRows,subst_weightRows,subst_reportHeightDivisions,subst_meshDenominator,subst_leftNumerator,
    subst_heightNumerator,PTm.subst_mul,PTm.subst_num,subst_valueRounding] using
    bound_congr source.eqSymm scale (.eqRefl _) row

/-- At the original computed passing mark, pay the whole selected
Gaussian pole fold directly from the original weighted report budget. -/
theorem selected_left_pole_fold_le_report_budget (mask charge : PTm 2)
    (p y h J H R b A lowerBins upperBins chargeDen u C D : PTm n)
    (hA : Γ ⊢[PRAAx] le one A) (hD : Γ ⊢[PRAAx] le one D)
    (hcharge : Γ ⊢[PRAAx] le one chargeDen)
    (hN : Γ ⊢[PRAAx] le one (reportLeftDivisions R J y h))
    (hb : Γ ⊢[PRAAx] le b (reportHeightDivisions R))
    (hU : Γ ⊢[PRAAx] le one (A*heightNumerator J (reportLeftDivisions R J y h) (reportHeightDivisions R) b))
    (lowerCaps : Γ ⊢[PRAAx] binCaps mask charge J R chargeDen u lowerBins)
    (upperCaps : Γ ⊢[PRAAx] binCaps mask charge J R chargeDen u upperBins)
    (weights : let Q := reportHeightDivisions R
      let N := reportLeftDivisions R J y h
      let a := findMark (reportScoreBody mask charge) (reportScoreData J H R N chargeDen u upperBins lowerBins)
        J R N (reportBudget charge J H R u)
      let U := A*heightNumerator J N Q b
      let T := weightRows p y h (A*meshDenominator N Q) (A*leftNumerator N Q a) U
      Γ ⊢[PRAAx] signedWeightBounds J H R (A*(num 8*N)) U T C D) :
    let Q := reportHeightDivisions R
    let N := reportLeftDivisions R J y h
    let B := reportBudget charge J H R u
    let a := findMark (reportScoreBody mask charge) (reportScoreData J H R N chargeDen u upperBins lowerBins) J R N B
    let F := A*(num 8*N)
    let S := A*meshDenominator N Q
    let L := A*leftNumerator N Q a
    let U := A*heightNumerator J N Q b
    let V := queryRows J S L U
    let T := weightRows p y h S L U
    Γ ⊢[PRAAx] bounded (selectedFold mask R V T F U lowerBins upperBins)
      (C*(succ F*B)) (D*valueRounding R*chargeDen) := by
  intro Q N B a F S L U V T
  let cost := ap2 (sumF (actualRowBody mask)) (two*U) (actualRowData J H R F U V lowerBins upperBins)
  let E := D*valueRounding R
  have hE : Γ ⊢[PRAAx] le one E := positive_product _ _ hD (Common.one_le_succ _)
  have mark := find_weighted_mark_of_bin_caps mask charge J H R y h chargeDen u upperBins lowerBins upperCaps lowerCaps
  have fold := actual_left_masked_pole_fold_bound mask p y h J H R N a b A lowerBins upperBins C D
    hA hN hD mark.andE₂.andE₁ weights
  have score : Γ ⊢[PRAAx] le (chargeDen*cost) (succ F*B) :=
    weighted_left_rows_le_report_budget mask charge J H R y h b A lowerBins upperBins chargeDen u
      hA hN hb hU lowerCaps upperCaps
  have scale : Γ ⊢[PRAAx] le ((C*cost)*(E*chargeDen)) ((C*(succ F*B))*E) :=
    le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_left (C*E) score)
  exact bounded_radius_mono _ _ _ _ _ hE (positive_product _ _ hE hcharge) scale fold

private def complement (mask : PTm 2) : PTm 2 := monus one mask

/-- Use the complementary bin mask on the same literal weighted rows. -/
def exteriorFold (mask : PTm 2) (R V T F U lowerBins upperBins : PTm n) : PTm n :=
  selectedFold (complement mask) R V T F U lowerBins upperBins

private theorem masked_row_partition (mask : PTm 2) (R V T j p : PTm n)
    (binary : Γ ⊢[PRAAx] binaryMask mask R p) :
    Γ ⊢[PRAAx] GaussianRationalFubini.row rootCell j (length R) (foldData R V T) ≐
      qadd (maskedWeightedRow mask R V T j p) (maskedWeightedRow (complement mask) R V T j p) := by
  let f := GaussianRationalFubini.rowBody rootCell
  let x := pairT j (foldData R V T)
  let y := pairT p x
  let inside := maskedBody mask
  let outside := maskedBody (complement mask)
  refine (GaussianRationalFiniteSum.sum_congr_bounded f (GaussianRationalFiniteSum.addBody inside outside)
    (length R) x y (.allI (.impI ?_))).eqTrans (GaussianRationalFiniteSum.sum_add _ _ _ _)
  let sh (z : PTm n) := Syn.shift z
  let k : PTm (n+1) := var 0
  let Δ := lt k (sh (length R)) :: Γ.map Fm.shift
  let t := inst2 mask k (sh p)
  let v := inst3 rootCell (sh j) k (foldData (sh R) (sh V) (sh T))
  have live : Δ ⊢[PRAAx] lt k (length (sh R)) := by
    simpa only [Δ,sh,Syn.shift,subst_length] using (Prf.hyp0 : Δ ⊢[PRAAx] lt k (sh (length R)))
  have bit : Δ ⊢[PRAAx] t ≐ zero ⋎ t ≐ one := binary.allOpen.wk.impE live
  have total : Δ ⊢[PRAAx] t+monus one t ≐ one := by
    refine .orE bit ?_ ?_
    · exact (congrAdd Prf.hyp0 (monus_eq_of_right_zero Prf.hyp0)).eqTrans (zero_add one)
    · exact (congrAdd Prf.hyp0 (monus_eq_zero_of_eq Prf.hyp0)).eqTrans (add_zero one)
  have hv := canonical_congr (cell_at (Γ := Δ) (sh R) (sh V) (sh T) (sh j) k) (qmul_canonical _ _)
  have added : Δ ⊢[PRAAx] v ≐ qadd (natScale t v) (natScale (monus one t) v) :=
    (natScale_one_canonical v hv).eqSymm.eqTrans
      ((natScale_congr total.eqSymm (.eqRefl _)).eqTrans (natScale_add t (monus one t) v))
  have select := masked_at (Γ := Δ) mask (sh R) (sh V) (sh T) (sh j) (sh p) k
  have rest := masked_at (Γ := Δ) (complement mask) (sh R) (sh V) (sh T) (sh j) (sh p) k
  have term : inst2 (complement mask) k (sh p) = monus one t := by
    simp only [complement,inst2,t,PTm.subst_monus,one,PTm.subst_succ,PTm.subst_zero]
  rw [term] at rest
  rw [GaussianRationalFiniteSum.inst2_addBody]
  simpa only [Δ,sh,k,v,f,x,y,inside,outside,Syn.shift,subst_pairT,subst_foldData] using
    (row_entry (Γ := Δ) rootCell (sh j) k (foldData (sh R) (sh V) (sh T))).eqTrans
      (added.eqTrans (qadd_congr select.eqSymm rest.eqSymm))

/-- Every live signed row uses a binary mask on the returned occurrences. -/
def signedMaskBounds (mask : PTm 2) (R F U lowerBins upperBins : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift (two*U)) ⟶ binaryMask mask (Syn.shift R)
    (assignedBinData (Syn.shift R) (Syn.shift F) (Syn.shift U) (Syn.shift lowerBins) (Syn.shift upperBins) (var 0)))

/-- The original unsplit returned-root fold is exactly the sum of the two
literal signed-mask folds on the same queries and stored weights. -/
theorem partition_selected_fold (mask : PTm 2) (R V T F U lowerBins upperBins : PTm n)
    (binary : Γ ⊢[PRAAx] signedMaskBounds mask R F U lowerBins upperBins) :
    Γ ⊢[PRAAx] perRootFold R V T (two*U) ≐
      qadd (selectedFold mask R V T F U lowerBins upperBins)
        (exteriorFold mask R V T F U lowerBins upperBins) := by
  let f := GaussianRationalFubini.rowSumBody rootCell
  let x := pairT (length R) (foldData R V T)
  let y := contourData R V T F U lowerBins upperBins
  let inside := contourBody mask
  let outside := contourBody (complement mask)
  refine (GaussianRationalFubini.fubini rootCell (two*U) (length R) (foldData R V T)).eqSymm.eqTrans ?_
  refine (GaussianRationalFiniteSum.sum_congr_bounded f (GaussianRationalFiniteSum.addBody inside outside)
    (two*U) x y (.allI (.impI ?_))).eqTrans (GaussianRationalFiniteSum.sum_add _ _ _ _)
  let sh (z : PTm n) := Syn.shift z
  let j : PTm (n+1) := var 0
  let Δ := lt j (sh (two*U)) :: Γ.map Fm.shift
  let p := assignedBinData (sh R) (sh F) (sh U) (sh lowerBins) (sh upperBins) j
  have live : Δ ⊢[PRAAx] lt j (sh (two*U)) := .hyp0
  have checked : Δ ⊢[PRAAx] binaryMask mask (sh R) p := binary.allOpen.wk.impE live
  have split := masked_row_partition mask (sh R) (sh V) (sh T) j p checked
  have source := GaussianRationalFubini.row_sum_at (Γ := Δ) rootCell j (length (sh R)) (foldData (sh R) (sh V) (sh T))
  have select := contour_row_at (Γ := Δ) mask (sh R) (sh V) (sh T) (sh F) (sh U) (sh lowerBins) (sh upperBins) j
  have rest := contour_row_at (Γ := Δ) (complement mask) (sh R) (sh V) (sh T) (sh F) (sh U) (sh lowerBins) (sh upperBins) j
  rw [GaussianRationalFiniteSum.inst2_addBody]
  simpa only [Δ,sh,j,f,x,y,inside,outside,Syn.shift,subst_pairT,subst_length,subst_foldData,subst_contourData] using
    source.eqTrans (split.eqTrans (qadd_congr select.eqSymm rest.eqSymm))

private theorem computed_signed_mask_at (J R N a b A j lowerRadii upperRadii : PTm n)
    (hA : Γ ⊢[PRAAx] le one A) (hN : Γ ⊢[PRAAx] le one N)
    (hb : Γ ⊢[PRAAx] le b (reportHeightDivisions R))
    (hj : Γ ⊢[PRAAx] lt j (two*(A*heightNumerator J N (reportHeightDivisions R) b))) :
    let Q := reportHeightDivisions R
    let F := A*(num 8*N)
    let U := A*heightNumerator J N Q b
    let lo := dataTable J R lowerRadii false
    let hi := dataTable J R upperRadii true
    Γ ⊢[PRAAx] binaryMask RetainedLeftBinMask.mask R (assignedBinData R F U lo hi j) := by
  intro Q F U lo hi
  let mask := RetainedLeftBinMask.mask
  let p := assignedBinData R F U lo hi j
  refine .orE (lt_or_le j U) ?_ ?_
  · let Δ := lt j U :: Γ
    let t := quo (reportIndex F j U false) Q
    have below : Δ ⊢[PRAAx] lt j U := .hyp0
    have live := (actual_left_report_cell J R N a b A j false hA.wk hN.wk hb.wk hj.wk (le_of_lt below)).andE₁
    have same : Δ ⊢[PRAAx] p ≐ entry lo t := sel_one ((lt_bit_one_iff _ _).iffMpr below)
    exact binary_mask_congr mask R same.eqSymm (table_binary_at J R lowerRadii t false live)
  · let Δ := le U j :: Γ
    let t := quo (reportIndex F j U true) Q
    have above : Δ ⊢[PRAAx] le U j := .hyp0
    have bit : Δ ⊢[PRAAx] ltBit j U ≐ zero := by
      refine .orE (lt_bit_cases j U) Prf.hyp0 ?_
      exact .botE _ (le_lt_absurd _ above.wk ((lt_bit_one_iff _ _).wk.iffMp Prf.hyp0))
    have live := (actual_left_report_cell J R N a b A j true hA.wk hN.wk hb.wk hj.wk above).andE₁
    have same : Δ ⊢[PRAAx] p ≐ entry hi t := sel_zero bit
    exact binary_mask_congr mask R same.eqSymm (table_binary_at J R upperRadii t true live)

/-- The original radius tables provide the binary masks required by the
partition at every live signed query, with the original half-open row list. -/
theorem computed_signed_mask_bounds (J R N a b A lowerRadii upperRadii : PTm n)
    (hA : Γ ⊢[PRAAx] le one A) (hN : Γ ⊢[PRAAx] le one N)
    (hb : Γ ⊢[PRAAx] le b (reportHeightDivisions R)) :
    let Q := reportHeightDivisions R
    let F := A*(num 8*N)
    let U := A*heightNumerator J N Q b
    Γ ⊢[PRAAx] signedMaskBounds RetainedLeftBinMask.mask R F U
      (dataTable J R lowerRadii false) (dataTable J R upperRadii true) := by
  intro Q F U
  refine .allI (.impI ?_)
  let sh (z : PTm n) := Syn.shift z
  let j : PTm (n+1) := var 0
  let Δ := lt j (sh (two*U)) :: Γ.map Fm.shift
  let Q' := reportHeightDivisions (sh R)
  let U' := sh A*heightNumerator (sh J) (sh N) Q' (sh b)
  have live : Δ ⊢[PRAAx] lt j (two*U') := by
    simpa only [Δ,sh,Syn.shift,U,U',Q,Q',PTm.subst_mul,two,one,PTm.subst_succ,PTm.subst_zero,
      subst_heightNumerator,subst_reportHeightDivisions] using (Prf.hyp0 : Δ ⊢[PRAAx] lt j (sh (two*U)))
  have height : Δ ⊢[PRAAx] le (sh b) Q' := by
    simpa only [Δ,sh,Syn.shift,Q',subst_reportHeightDivisions] using
      (Order.shift_le hb).wk (ψ := lt j (sh (two*U)))
  have bits := computed_signed_mask_at (sh J) (sh R) (sh N) (sh a) (sh b) (sh A) j (sh lowerRadii) (sh upperRadii)
    (Order.shift_one_le hA).wk (Order.shift_one_le hN).wk height live
  simpa only [Δ,sh,j,Syn.shift,F,U,Q,subst_heightNumerator,subst_reportHeightDivisions,subst_dataTable,
    PTm.subst_mul,PTm.subst_num] using bits

/-- Partition the actual returned-root fold using the exact computed
signed bin radius tables. Both parts retain the original contour samples. -/
theorem computed_left_pole_partition (p y h J R N a b A lowerRadii upperRadii : PTm n)
    (hA : Γ ⊢[PRAAx] le one A) (hN : Γ ⊢[PRAAx] le one N)
    (hb : Γ ⊢[PRAAx] le b (reportHeightDivisions R)) :
    let Q := reportHeightDivisions R
    let F := A*(num 8*N)
    let S := A*meshDenominator N Q
    let L := A*leftNumerator N Q a
    let U := A*heightNumerator J N Q b
    let V := queryRows J S L U
    let T := weightRows p y h S L U
    let lo := dataTable J R lowerRadii false
    let hi := dataTable J R upperRadii true
    let mask := RetainedLeftBinMask.mask
    Γ ⊢[PRAAx] perRootFold R V T (two*U) ≐
      qadd (selectedFold mask R V T F U lo hi) (exteriorFold mask R V T F U lo hi) := by
  intro Q F S L U V T lo hi mask
  exact partition_selected_fold mask R V T F U lo hi
    (computed_signed_mask_bounds J R N a b A lowerRadii upperRadii hA hN hb)

/-- Partition the actual Horner quotient fold at the cleared refined
contour into the selected and remaining returned-root contributions. -/
theorem computed_left_quotient_partition (p y h q ordinal J k N a b A lowerRadii upperRadii : PTm n)
    (hA : Γ ⊢[PRAAx] le one A) (hN : Γ ⊢[PRAAx] le one N)
    (hs : let f := entry (block q) ordinal
      Γ ⊢[PRAAx] status (sndT f) q (fstT f) J k ≐ one)
    (hb : let f := entry (block q) ordinal
      let R := roots (sndT f) q (fstT f) J k
      Γ ⊢[PRAAx] le b (reportHeightDivisions R))
    (guard : let f := entry (block q) ordinal
      let R := roots (sndT f) q (fstT f) J k
      let Q := reportHeightDivisions R
      Γ ⊢[PRAAx] realGuard R J (leftNumerator N Q a) (meshDenominator N Q) one (safetyDenominator R)) :
    let f := entry (block q) ordinal
    let R := roots (sndT f) q (fstT f) J k
    let Q := reportHeightDivisions R
    let F := A*(num 8*N)
    let S := A*meshDenominator N Q
    let L := A*leftNumerator N Q a
    let U := A*heightNumerator J N Q b
    let V := queryRows J S L U
    let T := weightRows p y h S L U
    let lo := dataTable J R lowerRadii false
    let hi := dataTable J R upperRadii true
    let mask := RetainedLeftBinMask.mask
    Γ ⊢[PRAAx] quotientSample p y h q ordinal J k S L U ≐
      qadd (selectedFold mask R V T F U lo hi) (exteriorFold mask R V T F U lo hi) := by
  intro f R Q F S L U V T lo hi mask
  let G := safetyDenominator R
  have hS : Γ ⊢[PRAAx] le one S := positive_product _ _ hA (positive_product _ _
    (positive_product _ _ (Common.one_le_succ (num 7)) hN) (height_mesh_positive R))
  have cleared : Γ ⊢[PRAAx] realGuard R J L S one G :=
    real_guard_scale A R J (leftNumerator N Q a) (meshDenominator N Q) one G guard
  have denominators := left_denominator_guard q ordinal J k S L U one G hS (le_refl one) (safety_positive R) hs cleared
  exact (retained_fold_eq_of_guard q ordinal J k V T (two*U) hs denominators).eqTrans
    (computed_left_pole_partition p y h J R N a b A lowerRadii upperRadii hA hN hb)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLeftMaskedPoleFold
