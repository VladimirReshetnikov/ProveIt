import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalCostSample
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalMarkedResidual
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalCostDiskMask
import IPRADerivations.Analysis.Names.Arithmetic.GaussianNameReciprocal
import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.PolynomialFactors.GaussianRationalLinearProduct

/-! Rounded pole costs on the literal horizontal returned-root rows. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalReturnedCost

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianRationalFiniteSum (sum subst_sum)
open GaussianRationalFubini (columnBody column_entry columnSumBody column_sum_at)
open GaussianRationalPowerDifference (bounded_sum_same distance_refl_zero)
open GaussianReconstructionRoots (distance_zero_iff)
open ComplexLogarithmRemainder (normSq)
open ComplexQuarticVariation (weightedPhase weighted_phase_bound)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radius_bounded)
open GaussianNamedNaturalScale (natural_point_bound)
open GaussianRationalNaturalScale (natScale_as_product)
open LeanProofs.IPRA.Probability.Variance (ad)
open GaussianCoefficientNameBounds (bounded_radius_mono)
open GaussianRationalHorner (positive_product qzero)
open GaussianRationalL1 (rawDen rawGaussian raw_den_positive raw_represents)
open GaussianRationalLowerBounds (lower lower_congr lower_from_representation inverse_bound)
open GaussianRationalMetric (bounded subst_bounded qsub subst_qsub)
open GaussianRationalReciprocal (reciprocal bound_congr bounded_negative bounded_product
  bounded_product_one bounded_product_one_left)
open GaussianRationalSyntheticDivision (qsub_congr)
open RetainedHorizontalContourClearance (factor_lower heightGuard subst_heightGuard height_guard_at)
open RetainedHorizontalContourFold (queryRows subst_queryRows query_lookup weightRows subst_weightRows weight_lookup)
open RetainedHorizontalContourGeometry (rowCount subst_rowCount kernel_denominator_lower top_span bottom_span)
open RetainedHorizontalContourKernel (rowWeight powerSample)
open RetainedHorizontalCostSample (roundedNumerator subst_roundedNumerator rounded_numerator_spec)
open RetainedContourGuardScaling (height_guard_scale)
open RetainedHorizontalMarkedResidual (marked_height_guards safety_positive left_mesh_positive height_mesh_positive)
open RetainedHorizontalMarkSearch (findMark)
open RetainedRectangleRootSelection (meshDenominator leftNumerator heightNumerator)
open RetainedSelectedHeightClearance (height_guard_congr)
open RetainedSelectedMeshSchedule (reportLeftDivisions reportHeightDivisions safetyDenominator)
open RetainedSelectedSignedRectangleClock (selected_height_interval)
open RetainedRightContourRootSum (rootCell foldData subst_foldData cell_at rootContribution perRootFold)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- On a cleared contour, the original clipped pole numerator bounds the
actual reciprocal, including when its search stops at the clipping cap. -/
theorem rounded_reciprocal_bound (W G q : PTm n)
    (hW : Γ ⊢[PRAAx] le one W) (hG : Γ ⊢[PRAAx] le one G)
    (hq : Γ ⊢[PRAAx] lower q one G) :
    Γ ⊢[PRAAx] bounded (reciprocal q) (roundedNumerator W G q) W := by
  let u := roundedNumerator W G q
  let D := rawDen q
  let N := normSq (rawGaussian q)
  have hd := raw_den_positive (Γ := Γ) q
  refine .orE (rounded_numerator_spec W G q).andE₁ ?_ ?_
  · exact bounded_radius_mono _ _ _ _ _ (le_refl one) hW.wk
      (le_congr (mul_comm W G) (Common.mul_one_right u).eqSymm Prf.hyp0)
      (inverse_bound q one G (le_refl one) hG.wk hq.wk)
  · let Δ : List (Fm PTm n) := le (W*W*(D*D)) (u*u*N) :: Γ
    have h : Δ ⊢[PRAAx] le (W*W*(D*D)) (u*u*N) := Prf.hyp0
    have first := positive_product _ _ (positive_product _ _ hW hW) (positive_product _ _ hd hd)
    have hu : Δ ⊢[PRAAx] le one u := by
      refine .orE (zero_or_succ u) ?_ (Common.one_le_of_pos Prf.hyp0)
      have hu0 : (u ≐ zero) :: Δ ⊢[PRAAx] u ≐ zero := Prf.hyp0
      have z := (congrMul (congrMul hu0 (.eqRefl u)) (.eqRefl N)).eqTrans
        ((congrMul (zero_mul u) (.eqRefl N)).eqTrans (zero_mul N))
      exact not_succ_le_self zero _ (le_trans first.wk.wk (le_congr (.eqRefl _) z h.wk))
    exact inverse_bound q W u hW.wk hu
      (lower_from_representation q (rawGaussian q) D W u hd.wk hu (raw_represents q) h)

/-- The exact cell of the returned-root fold is controlled by the
rounded pole evaluated at the same horizontal query. -/
theorem horizontal_cell_cost_bound (p y h R J S L tpos tneg W G K D j i : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hW : Γ ⊢[PRAAx] le one W) (hG : Γ ⊢[PRAAx] le one G)
    (hD : Γ ⊢[PRAAx] le one D)
    (guard : Γ ⊢[PRAAx] heightGuard R S tpos tneg one G)
    (hj : Γ ⊢[PRAAx] lt j (rowCount S L)) (hi : Γ ⊢[PRAAx] lt i (length R))
    (weight : Γ ⊢[PRAAx] bounded (entry (weightRows p y h S L tpos tneg) j) K D) :
    let V := queryRows J S L tpos tneg
    let B := weightRows p y h S L tpos tneg
    Γ ⊢[PRAAx] bounded (inst3 rootCell j i (foldData R V B))
      (K*roundedNumerator W G (qsub (entry V j) (entry R i))) (D*W) := by
  let V := queryRows J S L tpos tneg
  let B := weightRows p y h S L tpos tneg
  let q := qsub (entry V j) (entry R i)
  have read := qsub_congr (query_lookup J S L tpos tneg j hj) (.eqRefl (entry R i))
  have gap : Γ ⊢[PRAAx] lower q one G :=
    lower_congr read.eqSymm (.eqRefl _) (.eqRefl _)
      (factor_lower J (L+j) S tpos tneg (entry R i) one G hS hG
        (height_guard_at R S tpos tneg one G i guard hi))
  exact bound_congr (cell_at R V B j i).eqSymm (.eqRefl _) (.eqRefl _)
    (bounded_product _ _ _ _ _ _ hD hW weight (rounded_reciprocal_bound W G q hW hG gap))

def termBounds (f c : PTm 2) (M x z K D : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift M) ⟶ bounded (inst2 f (var 0) (Syn.shift x))
    (Syn.shift K*inst2 c (var 0) (Syn.shift z)) (Syn.shift D))

/-- A sum of paid Gaussian terms has radius given by the corresponding
sum of natural costs. -/
theorem sum_cost_bound (f c : PTm 2) (M x z K D : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (terms : Γ ⊢[PRAAx] termBounds f c M x z K D) :
    Γ ⊢[PRAAx] bounded (sum f M x) (K*ap2 (sumF c) M z) D := by
  let sh (u : PTm n) := Syn.shift u
  let P := bounded (sum f (var 0) (sh x)) (sh K*ap2 (sumF c) (var 0) (sh z)) (sh D)
  have atM : Γ ⊢[PRAAx] P.subst (Syn.inst M) := by
    refine qfIndUpTo M (by dsimp only [P,bounded,RationalArgmin.rationalLE]; trivial) ?_ ?_
    · have zeroRadius : Γ ⊢[PRAAx] bounded qzero zero D :=
        (distance_zero_iff _ _ _ hD).iffMp (distance_refl_zero _ _ hD)
      have budget : Γ ⊢[PRAAx] K*ap2 (sumF c) zero z ≐ zero :=
        (congrMul (.eqRefl K) (LeanProofs.IPRA.sum_zero c z)).eqTrans (mul_zero K)
      simpa only [P,sh,subst_bounded,subst_sum,PTm.subst_mul,subst_ap2,
        Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] using
        bound_congr (GaussianRationalFiniteSum.sum_zero f x).eqSymm budget.eqSymm (.eqRefl D) zeroRadius
    · simp only [P,sh,subst_bounded,subst_sum,PTm.subst_mul,subst_ap2,
        Syn.subst_var,Syn.repl_zero,subst_repl_shift]
      refine .impI ?_
      let i : PTm (n+1) := var 0
      let Δ := lt i (sh M) :: P :: Γ.map Fm.shift
      have term : Δ ⊢[PRAAx] bounded (inst2 f i (sh x)) (sh K*inst2 c i (sh z)) (sh D) :=
        .impE terms.allOpen.wk.wk Prf.hyp0
      have radius : Δ ⊢[PRAAx] sh K*ap2 (sumF c) (succ i) (sh z) ≐
          sh K*ap2 (sumF c) i (sh z)+sh K*inst2 c i (sh z) :=
        (congrMul (.eqRefl (sh K)) (sum_succ' c i (sh z))).eqTrans
        (mul_add (sh K) (ap2 (sumF c) i (sh z)) (inst2 c i (sh z)))
      exact bound_congr (GaussianRationalFiniteSum.sum_succ f i (sh x)).eqSymm radius.eqSymm (.eqRefl _)
        (bounded_sum_same _ _ _ _ _ (Order.shift_one_le hD).wk.wk Prf.hyp1 term)
  simpa only [P,sh,subst_bounded,subst_sum,PTm.subst_mul,subst_ap2,
    Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] using atM

private def columnCostData (V r W G : PTm n) : PTm n :=
  pairT (pairT V r) (pairT W G)

ipra_subst columnCostData

private def columnCostBody : PTm 2 :=
  let p := fstT (var 1)
  let v := sndT (var 1)
  roundedNumerator (fstT v) (sndT v) (qsub (entry (fstT p) (var 0)) (sndT p))

/-- The literal integer sum of the rounded poles for one returned root
over the actual horizontal query table. -/
def returnedColumnCost (R V i M W G : PTm n) : PTm n :=
  ap2 (sumF columnCostBody) M (columnCostData V (entry R i) W G)

ipra_subst returnedColumnCost

/-- Read the actual rounded pole numerator in a returned root column. -/
theorem column_cost_at (V r W G j : PTm n) :
    Γ ⊢[PRAAx] inst2 columnCostBody j (columnCostData V r W G) ≐
      roundedNumerator W G (qsub (entry V j) r) := by
  simp only [inst2,columnCostBody,subst_roundedNumerator,subst_qsub,subst_entry,
    subst_fstT,subst_sndT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  have a := fst_pair (Γ := Γ) (pairT V r) (pairT W G)
  have b := snd_pair (Γ := Γ) (pairT V r) (pairT W G)
  ipra_congr (roundedNumerator (var 0) (var 1) (qsub (entry (var 2) (var 3)) (var 4)) : PTm 5)
    with [b.fstE,b.sndE,a.fstE,.eqRefl j,a.sndE] using [columnCostData,subst_roundedNumerator]

def weightBounds (B M K D : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift M) ⟶ bounded (entry (Syn.shift B) (var 0)) (Syn.shift K) (Syn.shift D))

ipra_subst weightBounds [Syn.subst_shift,Syn.shift_subst]

private theorem weight_bound_at (B M K D j : PTm n)
    (rows : Γ ⊢[PRAAx] weightBounds B M K D) (hj : Γ ⊢[PRAAx] lt j M) :
    Γ ⊢[PRAAx] bounded (entry B j) K D := by
  have atj := rows.allE j
  simp only [Fm.subst_imp,subst_lt,subst_bounded,subst_entry,
    Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] at atj
  exact .impE atj hj

/-- A genuine norm bound on the original finite contribution of one
returned root, retaining the sum of its actual rounded pole samples. -/
theorem horizontal_root_contribution_cost_bound (p y h R J S L tpos tneg W G K D i : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hW : Γ ⊢[PRAAx] le one W) (hG : Γ ⊢[PRAAx] le one G)
    (hD : Γ ⊢[PRAAx] le one D)
    (guard : Γ ⊢[PRAAx] heightGuard R S tpos tneg one G)
    (hi : Γ ⊢[PRAAx] lt i (length R))
    (weights : Γ ⊢[PRAAx] weightBounds (weightRows p y h S L tpos tneg) (rowCount S L) K D) :
    let V := queryRows J S L tpos tneg
    let B := weightRows p y h S L tpos tneg
    let M := rowCount S L
    Γ ⊢[PRAAx] bounded (rootContribution R V B M i) (K*returnedColumnCost R V i M W G) (D*W) := by
  let V := queryRows J S L tpos tneg
  let B := weightRows p y h S L tpos tneg
  let M := rowCount S L
  let x := pairT i (foldData R V B)
  let z := columnCostData V (entry R i) W G
  refine sum_cost_bound (columnBody rootCell) columnCostBody M x z K (D*W)
    (positive_product _ _ hD hW) (.allI (.impI ?_))
  let sh (u : PTm n) := Syn.shift u
  let j : PTm (n+1) := var 0
  let Δ := lt j (sh M) :: Γ.map Fm.shift
  have hj : Δ ⊢[PRAAx] lt j (rowCount (sh S) (sh L)) := by
    have h0 : Δ ⊢[PRAAx] lt j (sh M) := Prf.hyp0
    rw [show sh M = rowCount (sh S) (sh L) by simp only [sh,M,Syn.shift,subst_rowCount]] at h0
    exact h0
  have hi' : Δ ⊢[PRAAx] lt (sh i) (length (sh R)) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,subst_lt,subst_length] using hi.shift.wk
  have guard' : Δ ⊢[PRAAx] heightGuard (sh R) (sh S) (sh tpos) (sh tneg) one (sh G) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,subst_heightGuard,PTm.subst_succ,PTm.subst_zero] using guard.shift.wk
  have weights' : Δ ⊢[PRAAx] weightBounds (weightRows (sh p) (sh y) (sh h) (sh S) (sh L) (sh tpos)
      (sh tneg)) (rowCount (sh S) (sh L)) (sh K) (sh D) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,subst_weightBounds,subst_weightRows,subst_rowCount] using weights.shift.wk
  have cell := horizontal_cell_cost_bound (sh p) (sh y) (sh h) (sh R) (sh J) (sh S) (sh L)
    (sh tpos) (sh tneg) (sh W) (sh G) (sh K) (sh D) j (sh i)
    (Order.shift_one_le hS).wk (Order.shift_one_le hW).wk (Order.shift_one_le hG).wk
    (Order.shift_one_le hD).wk guard' hj hi' (weight_bound_at _ _ _ _ _ weights' hj)
  have left : Δ ⊢[PRAAx] inst2 (columnBody rootCell) j (sh x) ≐
      inst3 rootCell j (sh i) (foldData (sh R) (sh V) (sh B)) := by
    simpa only [sh,x,Syn.shift,subst_pairT,subst_foldData] using
      (column_entry (Γ := Δ) rootCell j (sh i) (foldData (sh R) (sh V) (sh B)))
  have right : Δ ⊢[PRAAx] inst2 columnCostBody j (sh z) ≐
      roundedNumerator (sh W) (sh G) (qsub (entry (sh V) j) (entry (sh R) (sh i))) := by
    simpa only [sh,z,Syn.shift,subst_columnCostData,subst_entry] using
      (column_cost_at (Γ := Δ) (sh V) (entry (sh R) (sh i)) (sh W) (sh G) j)
  exact bound_congr left.eqSymm (congrMul (.eqRefl (sh K)) right.eqSymm)
    (by simp only [Syn.shift,PTm.subst_mul]; exact .eqRefl _) (by
      simpa only [sh,V,B,Syn.shift,subst_queryRows,subst_weightRows] using cell)

private def totalCostData (R V M W G : PTm n) : PTm n :=
  pairT (pairT R V) (pairT M (pairT W G))

ipra_subst totalCostData

private def totalCostBody : PTm 2 :=
  let t := fstT (var 1)
  let d := sndT (var 1)
  returnedColumnCost (fstT t) (sndT t) (var 0) (fstT d) (fstT (sndT d)) (sndT (sndT d))

/-- The total rounded pole cost of all original root occurrences
at every actual horizontal cell. -/
def returnedPoleCost (R V M W G : PTm n) : PTm n :=
  ap2 (sumF totalCostBody) (length R) (totalCostData R V M W G)

private theorem total_cost_at (R V M W G i : PTm n) :
    Γ ⊢[PRAAx] inst2 totalCostBody i (totalCostData R V M W G) ≐ returnedColumnCost R V i M W G := by
  simp only [inst2,totalCostBody,subst_returnedColumnCost,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  have a := fst_pair (Γ := Γ) (pairT R V) (pairT M (pairT W G))
  have b := snd_pair (Γ := Γ) (pairT R V) (pairT M (pairT W G))
  ipra_congr (returnedColumnCost (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
    with [a.fstE,a.sndE,.eqRefl i,b.fstE,b.sndE.fstE,b.sndE.sndE]
    using [totalCostData,subst_returnedColumnCost]

/-- Bound the full original weighted horizontal fold by actual rounded
pole costs on its own mesh and on the entire returned root list. -/
theorem horizontal_returned_fold_cost_bound (p y h R J S L tpos tneg W G K D : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hW : Γ ⊢[PRAAx] le one W) (hG : Γ ⊢[PRAAx] le one G)
    (hD : Γ ⊢[PRAAx] le one D)
    (guard : Γ ⊢[PRAAx] heightGuard R S tpos tneg one G)
    (weights : Γ ⊢[PRAAx] weightBounds (weightRows p y h S L tpos tneg) (rowCount S L) K D) :
    let V := queryRows J S L tpos tneg
    let B := weightRows p y h S L tpos tneg
    let M := rowCount S L
    Γ ⊢[PRAAx] bounded (perRootFold R V B M) (K*returnedPoleCost R V M W G) (D*W) := by
  let V := queryRows J S L tpos tneg
  let B := weightRows p y h S L tpos tneg
  let M := rowCount S L
  let x := pairT M (foldData R V B)
  let z := totalCostData R V M W G
  refine sum_cost_bound (columnSumBody rootCell) totalCostBody (length R) x z K (D*W)
    (positive_product _ _ hD hW) (.allI (.impI ?_))
  let sh (u : PTm n) := Syn.shift u
  let i : PTm (n+1) := var 0
  let Δ := lt i (sh (length R)) :: Γ.map Fm.shift
  have hi : Δ ⊢[PRAAx] lt i (length (sh R)) := by
    have h0 : Δ ⊢[PRAAx] lt i (sh (length R)) := Prf.hyp0
    rw [show sh (length R) = length (sh R) by simp only [sh,Syn.shift,subst_length]] at h0
    exact h0
  have guard' : Δ ⊢[PRAAx] heightGuard (sh R) (sh S) (sh tpos) (sh tneg) one (sh G) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,subst_heightGuard,PTm.subst_succ,PTm.subst_zero] using guard.shift.wk
  have weights' : Δ ⊢[PRAAx] weightBounds (weightRows (sh p) (sh y) (sh h) (sh S) (sh L) (sh tpos)
      (sh tneg)) (rowCount (sh S) (sh L)) (sh K) (sh D) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,subst_weightBounds,subst_weightRows,subst_rowCount] using weights.shift.wk
  have column := horizontal_root_contribution_cost_bound (sh p) (sh y) (sh h) (sh R) (sh J) (sh S) (sh L)
    (sh tpos) (sh tneg) (sh W) (sh G) (sh K) (sh D) i
    (Order.shift_one_le hS).wk (Order.shift_one_le hW).wk (Order.shift_one_le hG).wk
    (Order.shift_one_le hD).wk guard' hi weights'
  have left : Δ ⊢[PRAAx] inst2 (columnSumBody rootCell) i (sh x) ≐
      rootContribution (sh R) (sh V) (sh B) (sh M) i := by
    simpa only [sh,x,Syn.shift,subst_pairT,subst_foldData,rootContribution] using
      (column_sum_at (Γ := Δ) rootCell i (sh M) (foldData (sh R) (sh V) (sh B)))
  have right : Δ ⊢[PRAAx] inst2 totalCostBody i (sh z) ≐ returnedColumnCost (sh R) (sh V) i (sh M) (sh W) (sh G) := by
    simpa only [sh,z,Syn.shift,subst_totalCostData] using
      (total_cost_at (Γ := Δ) (sh R) (sh V) (sh M) (sh W) (sh G) i)
  exact bound_congr left.eqSymm (congrMul (.eqRefl (sh K)) right.eqSymm)
    (by simp only [Syn.shift,PTm.subst_mul]; exact .eqRefl _) (by
      simpa only [sh,V,B,M,Syn.shift,subst_queryRows,subst_weightRows,subst_rowCount] using column)

private theorem horizontal_power_sample_bound (p N x S tpos tneg : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] bounded (powerSample p N x S tpos tneg) (num 3*pw N (num 3)) one := by
  let a := monus (two*S) x
  let w := weightedPhase p p a S tneg tpos S N
  let C := pw N (num 3)
  have phase := weighted_phase_bound p p a S tneg tpos S N (.andI hN hS)
  have norm : Γ ⊢[PRAAx] bounded w (num 3) one :=
    bounded_radius_mono _ _ _ _ _ (unit_positive p) (le_refl one)
      (le_congr (Common.mul_one_right _).eqSymm (.eqRefl _)
        (mul_le_mul_left (num 3) (rw_le p a S N))) phase
  exact bound_congr (natScale_as_product C w).eqSymm (mul_comm _ _) (.eqRefl _)
    (bounded_product_one (natural_point_bound C) norm)

/-- The sampled horizontal kernel pays the actual mesh step and both
imaginary-distance factors in its denominator. -/
theorem horizontal_row_weight_bound (p y h x S J tpos tneg : PTm n)
    (hy : Γ ⊢[PRAAx] le one y) (hh : Γ ⊢[PRAAx] le one h)
    (hS : Γ ⊢[PRAAx] le one S) (hJ : Γ ⊢[PRAAx] le one J)
    (height : Γ ⊢[PRAAx] le (S*J) (ad tpos tneg)) :
    Γ ⊢[PRAAx] bounded (rowWeight p y h x S tpos tneg)
      (num 3*(pw (y+h) (num 3)+pw y (num 3))) (S*(h*(J*J))) := by
  let U := ad tpos tneg
  let K := num 3*(pw (y+h) (num 3)+pw y (num 3))
  have hU : Γ ⊢[PRAAx] le one U := le_trans (positive_product _ _ hS hJ) height
  have hN : Γ ⊢[PRAAx] le one (h*(U*U)) :=
    positive_product _ _ hh (positive_product _ _ hU hU)
  have hD : Γ ⊢[PRAAx] le one (S*(h*(J*J))) :=
    positive_product _ _ hS (positive_product _ _ hh (positive_product _ _ hJ hJ))
  have hY := le_trans hy (le_add_right y h)
  have upper := horizontal_power_sample_bound p (y+h) x S tpos tneg hY hS
  have lower' := horizontal_power_sample_bound p y x S tpos tneg hy hS
  have diff : Γ ⊢[PRAAx] bounded
      (qsub (powerSample p (y+h) x S tpos tneg) (powerSample p y x S tpos tneg)) K one :=
    bound_congr (.eqRefl _) (by dsimp only [K]; ipra_ring) (.eqRefl _)
      (bounded_sum_same _ _ _ _ _ (le_refl one) upper (bounded_negative _ _ _ (le_refl one) lower'))
  have inverse := inverse_bound _ _ _ hN (positive_product _ _ hS hS)
    (kernel_denominator_lower h x S tpos tneg hS)
  have raw : Γ ⊢[PRAAx] bounded (rowWeight p y h x S tpos tneg) (K*(S*S)) (S*(h*(U*U))) :=
    bound_congr (.eqRefl _) (one_mul _) (.eqRefl _)
      (bounded_product _ _ _ _ _ _ hS hN (radius_bounded one S hS)
        (bounded_product_one_left hN diff inverse))
  have span : Γ ⊢[PRAAx] le ((S*J)*(S*J)) (U*U) := Common.mul_le_mul height height
  have rescale : Γ ⊢[PRAAx] le ((K*(S*S))*(S*(h*(J*J)))) (K*(S*(h*(U*U)))) :=
    le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_left (K*S*h) span)
  exact bounded_radius_mono _ _ _ _ _ (positive_product _ _ hS hN) hD rescale raw

/-- All actual stored weights satisfy the same horizontal kernel bound. -/
theorem horizontal_weight_bounds (p y h S J L tpos tneg : PTm n)
    (hy : Γ ⊢[PRAAx] le one y) (hh : Γ ⊢[PRAAx] le one h)
    (hS : Γ ⊢[PRAAx] le one S) (hJ : Γ ⊢[PRAAx] le one J)
    (height : Γ ⊢[PRAAx] le (S*J) (ad tpos tneg)) :
    Γ ⊢[PRAAx] weightBounds (weightRows p y h S L tpos tneg) (rowCount S L)
      (num 3*(pw (y+h) (num 3)+pw y (num 3))) (S*(h*(J*J))) := by
  refine .allI (.impI ?_)
  let sh (u : PTm n) := Syn.shift u
  let i : PTm (n+1) := var 0
  let Δ := lt i (sh (rowCount S L)) :: Γ.map Fm.shift
  have hi : Δ ⊢[PRAAx] lt i (rowCount (sh S) (sh L)) := by
    have h0 : Δ ⊢[PRAAx] lt i (sh (rowCount S L)) := Prf.hyp0
    rw [show sh (rowCount S L) = rowCount (sh S) (sh L) by simp only [sh,Syn.shift,subst_rowCount]] at h0
    exact h0
  have hh' : Δ ⊢[PRAAx] le (sh S*sh J) (ad (sh tpos) (sh tneg)) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,subst_le,ad,PTm.subst_mul,PTm.subst_add,PTm.subst_monus] using height.shift.wk
  have cell := horizontal_row_weight_bound (sh p) (sh y) (sh h) (sh L+i) (sh S) (sh J)
    (sh tpos) (sh tneg) (Order.shift_one_le hy).wk (Order.shift_one_le hh).wk
    (Order.shift_one_le hS).wk (Order.shift_one_le hJ).wk hh'
  simpa only [Δ,sh,i,Syn.shift,subst_weightRows,PTm.subst_mul,PTm.subst_add,PTm.subst_num,
    PTm.subst_succ,PTm.subst_zero,pw,subst_ap2] using
    bound_congr (weight_lookup (sh p) (sh y) (sh h) (sh S) (sh L) (sh tpos) (sh tneg) i hi).eqSymm
      (.eqRefl _) (.eqRefl _) cell

/-- The cost-selected height bounds each actual horizontal root fold at
the same left abscissa and any common refinement of the report mesh. -/
theorem marked_horizontal_returned_fold_bound (p y h q J R atop abot a A W : PTm n) (top : Bool)
    (hy : Γ ⊢[PRAAx] le one y) (hh : Γ ⊢[PRAAx] le one h) (hJ : Γ ⊢[PRAAx] le one J)
    (hA : Γ ⊢[PRAAx] le one A) (hW : Γ ⊢[PRAAx] le one W)
    (hb : Γ ⊢[PRAAx] le (findMark q J R atop abot) (reportHeightDivisions R)) :
    let N := reportLeftDivisions R J y h
    let M := reportHeightDivisions R
    let S := A*meshDenominator N M
    let L := A*leftNumerator N M a
    let U := A*heightNumerator J N M (findMark q J R atop abot)
    let tpos := if top then U else zero
    let tneg := if top then zero else U
    let V := queryRows J S L tpos tneg
    let B := weightRows p y h S L tpos tneg
    let K := num 3*(pw (y+h) (num 3)+pw y (num 3))
    Γ ⊢[PRAAx] bounded (perRootFold R V B (rowCount S L))
      (K*returnedPoleCost R V (rowCount S L) W (safetyDenominator R)) ((S*(h*(J*J)))*W) := by
  let b := findMark q J R atop abot
  let N := reportLeftDivisions R J y h
  let M := reportHeightDivisions R
  let S₀ := meshDenominator N M
  let U₀ := heightNumerator J N M b
  let S := A*S₀
  let L := A*leftNumerator N M a
  let U := A*U₀
  let tpos := if top then U else zero
  let tneg := if top then zero else U
  let G := safetyDenominator R
  have hS₀ : Γ ⊢[PRAAx] le one S₀ :=
    positive_product _ _ (positive_product _ _ (Common.one_le_succ (num 7)) (left_mesh_positive R J y h))
      (height_mesh_positive R)
  have hS := positive_product _ _ hA hS₀
  have hG := safety_positive (Γ := Γ) R
  have selected := marked_height_guards q J R atop abot N hb
  have bottom := height_guard_congr R S (A*zero) U zero U G (mul_zero A) (.eqRefl U)
    (height_guard_scale A R S₀ zero U₀ one G selected.andE₁)
  have upper := height_guard_congr R S U (A*zero) U zero G (.eqRefl U) (mul_zero A)
    (height_guard_scale A R S₀ U₀ zero one G selected.andE₂)
  have guard : Γ ⊢[PRAAx] heightGuard R S tpos tneg one G := by
    cases top
    · exact bottom
    · exact upper
  have floor : Γ ⊢[PRAAx] le (S*J) U :=
    le_congr (mul_assoc A S₀ J).eqSymm (.eqRefl U)
      (mul_le_mul_left A (selected_height_interval J N M b hb).andE₁)
  have height : Γ ⊢[PRAAx] le (S*J) (ad tpos tneg) := by
    cases top
    · exact le_congr (.eqRefl _) (bottom_span U).eqSymm floor
    · exact le_congr (.eqRefl _) (top_span U).eqSymm floor
  have hD := positive_product _ _ hS (positive_product _ _ hh (positive_product _ _ hJ hJ))
  exact horizontal_returned_fold_cost_bound p y h R J S L tpos tneg W G _ _ hS hW hG hD guard
    (horizontal_weight_bounds p y h S J L tpos tneg hy hh hS hJ height)

/-! The report cost uses the selected disk mask. Keep the complementary
weighted Gaussian sum available for the analytic remainder estimate. -/

open GaussianRationalHorner (canonical qadd)
open GaussianRationalNaturalScale (natScale subst_natScale natScale_add natScale_congr natScale_one_canonical)
open GaussianRationalFiniteSum (sum_canonical)
open GaussianRationalSyntheticDivision (qadd_congr)
open RetainedHorizontalCostDiskMask (diskBit subst_diskBit disk_bit_cases)

private def maskData (J R a x : PTm n) : PTm n := pairT (pairT (pairT J R) a) x

ipra_subst maskData

private def diskBody (top : Bool) : PTm 2 :=
  let d := fstT (var 1)
  let r := sndT (fstT d)
  diskBit (fstT (fstT d)) r (sndT d) (entry r (var 0)) top

private theorem disk_body_at (J R a x i : PTm n) (top : Bool) :
    Γ ⊢[PRAAx] inst2 (diskBody top) i (maskData J R a x) ≐ diskBit J R a (entry R i) top := by
  simp only [inst2,diskBody,subst_diskBit,subst_fstT,subst_sndT,subst_entry,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  have d := fst_pair (Γ := Γ) (pairT (pairT J R) a) x
  ipra_congr (diskBit (var 0) (var 1) (var 2) (entry (var 1) (var 3)) top : PTm 4)
    with [d.fstE.fstE,d.fstE.sndE,d.sndE,.eqRefl i] using [maskData,subst_diskBit]

private def underlyingBody (f : PTm 2) : PTm 2 := inst2 f (var 0) (sndT (var 1))

private theorem underlying_at (f : PTm 2) (J R a x i : PTm n) :
    Γ ⊢[PRAAx] inst2 (underlyingBody f) i (maskData J R a x) ≐ inst2 f i x := by
  have sub : inst2 (underlyingBody f) i (maskData J R a x) =
      inst2 f i (sndT (maskData J R a x)) := by
    simp only [underlyingBody,inst2,Syn.subst_subst]
    congr 1
    funext k
    fin_cases k <;> simp
  rw [sub]
  exact congrInst2 f (.eqRefl _) (snd_pair _ _)

private def insideBody (f : PTm 2) (top : Bool) : PTm 2 :=
  natScale (diskBody top) (underlyingBody f)

private def outsideBody (f : PTm 2) (top : Bool) : PTm 2 :=
  natScale (monus one (diskBody top)) (underlyingBody f)

private theorem inside_at (f : PTm 2) (J R a x i : PTm n) (top : Bool) :
    Γ ⊢[PRAAx] inst2 (insideBody f top) i (maskData J R a x) ≐
      natScale (diskBit J R a (entry R i) top) (inst2 f i x) := by
  simp only [inst2,insideBody,subst_natScale]
  exact natScale_congr (disk_body_at _ _ _ _ _ _) (underlying_at _ _ _ _ _ _)

/-- Read the complementary mask on an actual Gaussian column. -/
theorem outside_at (f : PTm 2) (J R a x i : PTm n) (top : Bool) :
    Γ ⊢[PRAAx] inst2 (outsideBody f top) i (maskData J R a x) ≐
      natScale (monus one (diskBit J R a (entry R i) top)) (inst2 f i x) := by
  simp only [inst2,outsideBody,subst_natScale,PTm.subst_monus,PTm.subst_succ,PTm.subst_zero]
  exact natScale_congr (congrMonus (.eqRefl _) (disk_body_at _ _ _ _ _ _))
    (underlying_at _ _ _ _ _ _)

private def insideCostBody (top : Bool) : PTm 2 :=
  diskBody top * underlyingBody totalCostBody

/-- Read the report disk bit times the actual rounded cost of one root column. -/
theorem inside_cost_at (J R a V M W G i : PTm n) (top : Bool) :
    Γ ⊢[PRAAx] inst2 (insideCostBody top) i (maskData J R a (totalCostData R V M W G)) ≐
      diskBit J R a (entry R i) top * returnedColumnCost R V i M W G := by
  simp only [inst2,insideCostBody,PTm.subst_mul]
  exact congrMul (disk_body_at _ _ _ _ _ _)
    ((underlying_at _ _ _ _ _ _).eqTrans (total_cost_at _ _ _ _ _ _))

/-- The weighted sum of the actual returned occurrences inside the report disk. -/
def selectedFold (J R a V B M : PTm n) (top : Bool) : PTm n :=
  sum (insideBody (columnSumBody rootCell) top) (length R)
    (maskData J R a (pairT M (foldData R V B)))

/-- The complementary weighted Gaussian sum, on precisely the same mesh. -/
def exteriorFold (J R a V B M : PTm n) (top : Bool) : PTm n :=
  sum (outsideBody (columnSumBody rootCell) top) (length R)
    (maskData J R a (pairT M (foldData R V B)))

/-- The report mask applied to the rounded pole costs on the actual mesh. -/
def selectedPoleCost (J R a V M W G : PTm n) (top : Bool) : PTm n :=
  ap2 (sumF (insideCostBody top)) (length R) (maskData J R a (totalCostData R V M W G))

private theorem disk_complement (J R a r : PTm n) (top : Bool) :
    let u := diskBit J R a r top
    Γ ⊢[PRAAx] u+monus one u ≐ one := by
  let u := diskBit J R a r top
  refine .orE (disk_bit_cases J R a r top) ?_ ?_
  · have h : (u ≐ zero) :: Γ ⊢[PRAAx] u ≐ zero := Prf.hyp0
    exact (congrAdd h (monus_eq_of_right_zero h)).eqTrans (zero_add one)
  · have h : (u ≐ one) :: Γ ⊢[PRAAx] u ≐ one := Prf.hyp0
    exact (congrAdd h (monus_eq_zero_of_eq h)).eqTrans (add_zero one)

/-- Split the literal returned fold by the original disk predicate, retaining
the original mesh, weights and root multiplicities in both summands. -/
theorem returned_fold_disk_partition (J R a V B M : PTm n) (top : Bool) :
    Γ ⊢[PRAAx] perRootFold R V B M ≐
      qadd (selectedFold J R a V B M top) (exteriorFold J R a V B M top) := by
  let f := columnSumBody rootCell
  let x := pairT M (foldData R V B)
  let z := maskData J R a x
  change Γ ⊢[PRAAx] sum f (length R) x ≐
    qadd (sum (insideBody f top) (length R) z) (sum (outsideBody f top) (length R) z)
  refine (GaussianRationalFiniteSum.sum_congr_bounded f (GaussianRationalFiniteSum.addBody (insideBody f top) (outsideBody f top)) (length R) x z
    (.allI (.impI ?_))).eqTrans (GaussianRationalFiniteSum.sum_add _ _ _ _)
  let sh (u : PTm n) := Syn.shift u
  let i : PTm (n+1) := var 0
  let Δ := lt i (sh (length R)) :: Γ.map Fm.shift
  let q := inst2 f i (sh x)
  let u := diskBit (sh J) (sh R) (sh a) (entry (sh R) i) top
  have xu : Δ ⊢[PRAAx] inst2 (insideBody f top) i (sh z) ≐ natScale u q := by
    simpa only [sh,z,u,q,Syn.shift,subst_maskData] using inside_at f (sh J) (sh R) (sh a) (sh x) i top
  have yu : Δ ⊢[PRAAx] inst2 (outsideBody f top) i (sh z) ≐ natScale (monus one u) q := by
    simpa only [sh,z,u,q,Syn.shift,subst_maskData] using outside_at f (sh J) (sh R) (sh a) (sh x) i top
  have read := column_sum_at (Γ := Δ) rootCell i (sh M) (foldData (sh R) (sh V) (sh B))
  have hq : Δ ⊢[PRAAx] canonical q := by
    have read' : Δ ⊢[PRAAx] q ≐ rootContribution (sh R) (sh V) (sh B) (sh M) i := by
      simpa only [q,f,x,sh,Syn.shift,subst_pairT,subst_foldData,rootContribution] using read
    exact GaussianRationalHorner.canonical_congr read' (sum_canonical _ _ _)
  change Δ ⊢[PRAAx] q ≐ inst2 (GaussianRationalFiniteSum.addBody (insideBody f top) (outsideBody f top)) i (sh z)
  rw [GaussianRationalFiniteSum.inst2_addBody]
  exact ((natScale_one_canonical q hq).eqSymm.eqTrans
    ((natScale_congr (disk_complement (sh J) (sh R) (sh a) (entry (sh R) i) top).eqSymm (.eqRefl q)).eqTrans
      (natScale_add u (monus one u) q))).eqTrans (qadd_congr xu.eqSymm yu.eqSymm)


/-- Bound the selected part on the actual mesh by the rounded cost for
those same root occurrences. The exterior sum remains separate. -/
theorem selected_horizontal_fold_cost_bound
    (p y h R J a S L tpos tneg W G K D : PTm n) (top : Bool)
    (hS : Γ ⊢[PRAAx] le one S) (hW : Γ ⊢[PRAAx] le one W) (hG : Γ ⊢[PRAAx] le one G)
    (hD : Γ ⊢[PRAAx] le one D)
    (guard : Γ ⊢[PRAAx] heightGuard R S tpos tneg one G)
    (weights : Γ ⊢[PRAAx] weightBounds (weightRows p y h S L tpos tneg) (rowCount S L) K D) :
    let V := queryRows J S L tpos tneg
    let B := weightRows p y h S L tpos tneg
    let M := rowCount S L
    Γ ⊢[PRAAx] bounded (selectedFold J R a V B M top)
      (K*selectedPoleCost J R a V M W G top) (D*W) := by
  let V := queryRows J S L tpos tneg
  let B := weightRows p y h S L tpos tneg
  let M := rowCount S L
  let x := maskData J R a (pairT M (foldData R V B))
  let z := maskData J R a (totalCostData R V M W G)
  refine sum_cost_bound (insideBody (columnSumBody rootCell) top) (insideCostBody top)
    (length R) x z K (D*W) (positive_product _ _ hD hW) (.allI (.impI ?_))
  let sh (u : PTm n) := Syn.shift u
  let i : PTm (n+1) := var 0
  let Δ := lt i (sh (length R)) :: Γ.map Fm.shift
  let bit := diskBit (sh J) (sh R) (sh a) (entry (sh R) i) top
  have hi : Δ ⊢[PRAAx] lt i (length (sh R)) := by
    have h0 : Δ ⊢[PRAAx] lt i (sh (length R)) := Prf.hyp0
    simpa only [sh,Syn.shift,subst_length] using h0
  have guard' : Δ ⊢[PRAAx] heightGuard (sh R) (sh S) (sh tpos) (sh tneg) one (sh G) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,subst_heightGuard,PTm.subst_succ,PTm.subst_zero] using guard.shift.wk
  have weights' : Δ ⊢[PRAAx] weightBounds (weightRows (sh p) (sh y) (sh h) (sh S) (sh L) (sh tpos)
      (sh tneg)) (rowCount (sh S) (sh L)) (sh K) (sh D) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,subst_weightBounds,subst_weightRows,subst_rowCount] using weights.shift.wk
  have column := horizontal_root_contribution_cost_bound (sh p) (sh y) (sh h) (sh R) (sh J) (sh S)
    (sh L) (sh tpos) (sh tneg) (sh W) (sh G) (sh K) (sh D) i
    (Order.shift_one_le hS).wk (Order.shift_one_le hW).wk (Order.shift_one_le hG).wk
    (Order.shift_one_le hD).wk guard' hi weights'
  have read := column_sum_at (Γ := Δ) rootCell i (sh M) (foldData (sh R) (sh V) (sh B))
  have sx : Δ ⊢[PRAAx] inst2 (insideBody (columnSumBody rootCell) top) i (sh x) ≐
      natScale bit (rootContribution (sh R) (sh V) (sh B) (sh M) i) := by
    simpa only [bit,x,sh,Syn.shift,subst_maskData,subst_pairT,subst_foldData,rootContribution] using
      (inside_at (columnSumBody rootCell) (sh J) (sh R) (sh a)
        (pairT (sh M) (foldData (sh R) (sh V) (sh B))) i top).eqTrans
        (natScale_congr (.eqRefl _) read)
  let c := returnedColumnCost (sh R) (sh V) i (sh M) (sh W) (sh G)
  have sz : Δ ⊢[PRAAx] inst2 (insideCostBody top) i (sh z) ≐ bit*c := by
    simpa only [c,bit,z,sh,Syn.shift,subst_maskData,subst_totalCostData] using
      inside_cost_at (sh J) (sh R) (sh a) (sh V) (sh M) (sh W) (sh G) i top
  have hs : Δ ⊢[PRAAx] le one (sh D*sh W) :=
    positive_product _ _ (Order.shift_one_le hD).wk (Order.shift_one_le hW).wk
  have col : Δ ⊢[PRAAx] bounded (rootContribution (sh R) (sh V) (sh B) (sh M) i)
      (sh K*c) (sh D*sh W) := by
    simpa only [Δ,c,V,B,M,sh,Syn.shift,subst_queryRows,subst_weightRows,subst_rowCount] using column
  change Δ ⊢[PRAAx] bounded (inst2 (insideBody (columnSumBody rootCell) top) i (sh x))
    (sh K*inst2 (insideCostBody top) i (sh z)) (sh (D*W))
  exact bound_congr (sx.eqTrans (natScale_as_product _ _)).eqSymm
    ((by ipra_ring : Δ ⊢[PRAAx] bit*(sh K*c) ≐ sh K*(bit*c)).eqTrans
      (congrMul (.eqRefl _) sz.eqSymm))
    (by simp only [sh,Syn.shift,PTm.subst_mul]; exact .eqRefl _)
    (bounded_product_one_left hs (natural_point_bound bit) col)


/-- Convert a certified bound on the actual reciprocal to an admissible
numerator for the original rounded search. -/
theorem rounded_numerator_le_of_reciprocal (W G q u : PTm n)
    (hW : Γ ⊢[PRAAx] le one W) (hG : Γ ⊢[PRAAx] le one G)
    (hq : Γ ⊢[PRAAx] lower q one G)
    (bound : Γ ⊢[PRAAx] bounded (reciprocal q) u W) :
    Γ ⊢[PRAAx] le (roundedNumerator W G q) u := by
  open GaussianRationalReciprocal (normNumerator inverseNumerator reciprocal_represents norm_conjugate
    conjugate) in
  let N := normNumerator q
  let D := rawDen q
  have hn : Γ ⊢[PRAAx] le one N := GaussianRationalLowerBounds.norm_positive q one G (le_refl one) hG hq
  have hd : Γ ⊢[PRAAx] le one D := raw_den_positive q
  have eqN : Γ ⊢[PRAAx] normSq (inverseNumerator q) ≐ D*D*N :=
    (ComplexLogarithmRemainder.normSq_scale D (conjugate (rawGaussian q))).eqTrans
      (congrMul (.eqRefl _) (norm_conjugate _))
  have squared := GaussianRationalMetric.bounded_to_cleared _ _ _ _ _ hn hW
    (reciprocal_represents q hn) bound
  have clear : Γ ⊢[PRAAx] le (W*W*(D*D)) (u*u*N) :=
    Common.mul_cancel_le hn (le_congr
      ((congrMul (.eqRefl (W*W)) eqN).eqTrans (by ipra_ring)) (by ipra_ring) squared)
  have hu := GaussianDominantScalarOrder.factor_positive_left u (u*N)
    (le_congr (.eqRefl one) (mul_assoc u u N)
      (le_trans (positive_product _ _ (positive_product _ _ hW hW) (positive_product _ _ hd hd)) clear))
  have hl : Γ ⊢[PRAAx] lower q W u :=
    lower_from_representation q (rawGaussian q) D W u hd hu (raw_represents q) clear
  exact RetainedHorizontalCostSample.rounded_numerator_le_of_lower W G q u W u hu hl (le_congr (mul_comm u W) (.eqRefl _) (le_refl _))

/-- Moving a cleared pole sample only increases its original rounded
numerator by the paid Lipschitz allowance. -/
theorem rounded_pole_variation (W G q r A B E : PTm n)
    (hW : Γ ⊢[PRAAx] le one W) (hG : Γ ⊢[PRAAx] le one G) (hB : Γ ⊢[PRAAx] le one B)
    (hq : Γ ⊢[PRAAx] lower q one G) (hr : Γ ⊢[PRAAx] lower r one G)
    (close : Γ ⊢[PRAAx] GaussianRationalMetric.distanceBounded q r A B)
    (paid : Γ ⊢[PRAAx] le ((G*G*A)*W) (E*B)) :
    Γ ⊢[PRAAx] le (roundedNumerator W G q) (roundedNumerator W G r+E) := by
  let v := roundedNumerator W G r
  let wq := reciprocal q
  let wr := reciprocal r
  let d := qsub wq wr
  have diff : Γ ⊢[PRAAx] bounded d E W :=
    bounded_radius_mono _ _ _ _ _ hB hW paid (GaussianNameReciprocal.inverse_distance q r G A B hG hB hq hr close)
  have round : Γ ⊢[PRAAx] bounded wr v W := rounded_reciprocal_bound W G r hW hG hr
  have back : Γ ⊢[PRAAx] qadd wr d ≐ wq :=
    GaussianRationalLinearProduct.add_sub_right wr wq (GaussianRationalReciprocal.reciprocal_canonical q)
  exact rounded_numerator_le_of_reciprocal W G q (v+E) hW hG hq
    (bound_congr back (.eqRefl _) (.eqRefl _) (bounded_sum_same _ _ _ _ _ hW round diff))

/-- The literal report sampling clock pays two units of rounded numerator
for any shift within one real-coordinate quadrature cell. -/
theorem rounded_pole_report_cell_variation (R q r : PTm n)
    (hq : Γ ⊢[PRAAx] lower q one (safetyDenominator R))
    (hr : Γ ⊢[PRAAx] lower r one (safetyDenominator R))
    (close : Γ ⊢[PRAAx] GaussianRationalMetric.distanceBounded q r (num 7)
      (num 4*RetainedHorizontalPassingMark.quadratureCount R)) :
    let W := RetainedHorizontalPassingMark.valueRounding R
    let G := safetyDenominator R
    Γ ⊢[PRAAx] le (roundedNumerator W G q) (roundedNumerator W G r+two) := by
  let W := RetainedHorizontalPassingMark.valueRounding R
  let G := safetyDenominator R
  let Q := RetainedHorizontalPassingMark.quadratureCount R
  have hW : Γ ⊢[PRAAx] le one W := Common.one_le_succ _
  have hG := safety_positive (Γ := Γ) R
  have hQ : Γ ⊢[PRAAx] le one Q :=
    positive_product _ _ (positive_product _ _ hW hG) hG
  refine rounded_pole_variation W G q r (num 7) (num 4*Q) two hW hG
    (positive_product _ _ (Common.one_le_succ (num 3)) hQ) hq hr close ?_
  exact le_congr (by unfold Q RetainedHorizontalPassingMark.quadratureCount; ipra_ring)
    (by unfold two; ipra_ring) (mul_le_mul_left Q (le_succ_self (num 7)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalReturnedCost
