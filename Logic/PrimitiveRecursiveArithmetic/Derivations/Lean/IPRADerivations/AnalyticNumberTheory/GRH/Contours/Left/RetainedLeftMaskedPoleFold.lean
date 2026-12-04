import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Left.RetainedLeftKernelBinBounds
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Left.RetainedLeftReportCostAggregation
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Left.RetainedLeftWeightedReportBudget

/-! The masked Gaussian sum on one literal left contour row. -/

set_option autoImplicit false
set_option maxHeartbeats 670000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLeftMaskedPoleFold

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianNamedNaturalScale (natural_point_bound)
open GaussianCoefficientNameBounds (bounded_radius_mono)
open GaussianRationalFiniteSum (sum subst_sum)
open GaussianRationalFubini (row_entry)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (bounded qsub subst_bounded subst_qsub)
open GaussianRationalNaturalScale (natScale subst_natScale natScale_congr natScale_as_product)
open GaussianRationalReciprocal (bound_congr bounded_product)
open RetainedHorizontalCostSample (roundedNumerator subst_roundedNumerator subst_reportHeightDivisions
  subst_safetyDenominator)
open RetainedHorizontalPassingMark (valueRounding)
open RetainedHorizontalReturnedCost (termBounds sum_cost_bound)
open RetainedLeftContourFold (queryRows subst_queryRows weightRows subst_weightRows)
open RetainedLeftKernelBinBounds (actual_left_cell_cost_bound)
open RetainedLeftMarkAggregate (findMark)
open RetainedLeftReportCostAggregation (maskedRowCost rowData subst_rowData row_at subst_valueRounding
  subst_heightNumerator subst_meshDenominator subst_leftNumerator)
open RetainedLeftWeightedLocalRows (actualRowBody actualRowData subst_actualRowData actual_row_at signed_node_factors
  assignedBinData subst_assignedBinData assignedBinWeight)
open RetainedLeftWeightedReportBudget (weighted_left_rows_le_report_budget)
open RetainedLeftWeightedScore (binCaps reportScoreBody reportScoreData reportBudget find_weighted_mark_of_bin_caps)
open RetainedRectangleRootSelection (heightNumerator leftNumerator meshDenominator)
open RetainedRightContourRootSum (rootCell foldData subst_foldData)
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

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLeftMaskedPoleFold
