import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.RightLine.PrincipalRightRefinedBareEulerRow

/-! Refine the real queries while preserving the original contour window and weights. -/

set_option autoImplicit false
set_option maxHeartbeats 1350000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRightRefinedBareEulerWindow

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_decode subst_sequence)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open CountedDiskPrincipalSplitChart (reportSplitStage)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (positive_product qmul)
open GaussianRationalMetric (distanceBounded qsub)
open GaussianRationalReciprocal (reciprocal)
open GaussianRationalRiemannRefinement (sum_distance)
open GaussianRationalRoundedPower (distance_mul_left)
open GaussianRationalSumSegments (segment segment_lookup subst_segment)
open GaussianRationalSyntheticDivision (qmul_congr qsub_congr)
open GaussianReconstructionRoots (distance_triangle)
open GaussianRootSchedule (binaryLength subst_binaryLength)
open GaussianTaylorSplitLogDerivative (logDerivative)
open PrincipalPoleContourGuards (pole subst_pole)
open PrincipalRightBareEuler (bareValue subst_bareValue)
open PrincipalRightCorrectedFold (principalFoldBody foldWithPoleData subst_foldWithPoleData)
open PrincipalRightLiteralEulerWindow (subst_cutoff subst_sourceWeightClock subst_reportSplitStage)
open PrincipalRightLiteralPrefix (sourceWeightClock)
open PrincipalRightRefinedBareEulerRow
  (refinedRowNumerator refinedRowDenominator refined_row_denominator_positive scheduled_refined_row_against_bare
    subst_refinedRowNumerator subst_refinedRowDenominator)
open PrincipalRightScheduledFold (principal_right_fold_against_schedule scheduledRightFold scheduled_fold_body_at)
open PrincipalRightUniformSplitTransfer (splitTransferCost)
open PrincipalRightUnitPrefix (cutoff)
open PrincipalTaylorSplit (roots source subst_roots subst_source)
open QuadraticRightBoxGrid (centeredVertex)
open RetainedContourAppendPoint (appendPoint)
open RetainedRegularContourColumns (windowWeights)
open RetainedRightContourKernelError (phaseBudget)
open RetainedRightContourPrecision (windowQueries)
open RetainedRightContourRootSum
  (queryRows query_lookup rowCount subst_rowCount perRootFold rootContribution rowWeight weightRows
    subst_queryRows subst_weightRows weight_lookup)
open RetainedRightContourValueTransfer
  (productBody product_at weightedWindow weightNumerator weightDenominator weight_denominator_positive weight_bound
    window_index subst_weightNumerator subst_weightDenominator)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def refinedValue (q S H m X p j : PTm n) : PTm n := bareValue q (S*m) H X p (j*m)

ipra_subst refinedValue [subst_bareValue]

private def tableData (q S H m X p : PTm n) : PTm n := pairT (pairT q S) (pairT (pairT H m) (pairT X p))

private def tableBody : PTm 2 :=
  let x := fstT (var 1)
  let y := sndT (var 1)
  refinedValue (fstT x) (sndT x) (fstT (fstT y)) (sndT (fstT y)) (fstT (sndT y)) (sndT (sndT y)) (var 0)

/-- Each refined observation occupies its original full-mesh row. -/
def refinedRows (q S H m X p : PTm n) : PTm n :=
  sequence tableBody (rowCount S H) (tableData q S H m X p)

ipra_subst tableData
ipra_subst refinedRows [subst_sequence,subst_rowCount,subst_tableData]

theorem refined_row_at (q S H m X p j : PTm n) (hj : Γ ⊢[PRAAx] lt j (rowCount S H)) :
    Γ ⊢[PRAAx] entry (refinedRows q S H m X p) j ≐ bareValue q (S*m) H X p (j*m) := by
  refine (sequence_decode tableBody hj).eqTrans ?_
  simp only [tableBody,inst2,subst_refinedValue,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  have a := fst_pair (Γ := Γ) (pairT q S) (pairT (pairT H m) (pairT X p))
  have b := snd_pair (Γ := Γ) (pairT q S) (pairT (pairT H m) (pairT X p))
  change Γ ⊢[PRAAx] _ ≐ refinedValue q S H m X p j
  ipra_congr (refinedValue (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) : PTm 7)
    with [a.fstE,a.sndE,b.fstE.fstE,b.fstE.sndE,b.sndE.fstE,b.sndE.sndE,.eqRefl j] using [tableData]

/-- The original width, start, and oriented weights, with only the
observations evaluated at the refined real query. -/
def refinedWindow (K y h q S H U m X p : PTm n) : PTm n :=
  weightedWindow K y h S H U (refinedRows q S H m X p)

theorem scheduled_refined_window_against_bare (K y h q J L S H U m r p Y : PTm n)
    (hy : Γ ⊢[PRAAx] le one y) (hh : Γ ⊢[PRAAx] le one h)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hS : Γ ⊢[PRAAx] le one S) (hm : Γ ⊢[PRAAx] le one m)
    (hU : Γ ⊢[PRAAx] le U (S*H)) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hX : Γ ⊢[PRAAx] le (succ r) (cutoff q J L))
    (hB : Γ ⊢[PRAAx] le (binaryLength (succ r)) (S*m))
    (hClock : Γ ⊢[PRAAx] le (sourceWeightClock q J L (S*m)) p)
    (hY : Γ ⊢[PRAAx] le one Y) (hYY : Γ ⊢[PRAAx] le (Y*Y) (succ r)) :
    let X := succ r
    let T := S*m
    let E := refinedRowNumerator q J L T X p Y
    let D := refinedRowDenominator q J L T X p Y
    Γ ⊢[PRAAx] distanceBounded (scheduledRightFold K y h q J L S H U)
      (refinedWindow K y h q S H U m X p)
      ((two*U)*(weightNumerator y h*E)) (weightDenominator h S*D) := by
  intro X T E D
  let M := two*U
  let a := monus (S*H) U
  let t := reportSplitStage q J L
  let C := source q J (succ t)
  let R := roots q J t
  let P := pole J
  let V := windowQueries J S H U
  let W := windowWeights K y h S H U
  let A := segment (refinedRows q S H m X p) a M
  let N := weightNumerator y h
  let F := weightDenominator h S
  have hD := refined_row_denominator_positive q J L T X p Y (positive_product S m hS hm) (Common.one_le_succ r) hY
  have hF := weight_denominator_positive h S hh hS
  change Γ ⊢[PRAAx] distanceBounded (sum principalFoldBody M (foldWithPoleData C R P V W))
    (sum productBody M (pairT W A)) (M*(N*E)) (F*D)
  refine sum_distance principalFoldBody productBody M (foldWithPoleData C R P V W) (pairT W A)
    (N*E) (F*D) (positive_product _ _ hF hD) (.allI (.impI ?_))
  let s (v : PTm n) := Syn.shift v
  let i : PTm (n+1) := var 0
  let a' := monus (s S*s H) (s U)
  let j := a'+i
  let Δ := lt i (two*s U) :: Γ.map Fm.shift
  let V' := windowQueries (s J) (s S) (s H) (s U)
  let W' := windowWeights (s K) (s y) (s h) (s S) (s H) (s U)
  let A₀ := refinedRows (s q) (s S) (s H) (s m) (succ (s r)) (s p)
  let A' := segment A₀ a' (two*s U)
  have hi : Δ ⊢[PRAAx] lt i (two*s U) := Prf.hyp0
  have hu : Δ ⊢[PRAAx] le (s U) (s S*s H) := by
    simpa only [s,Δ,Syn.shift,PTm.subst_mul] using (Order.shift_le hU).wk
  have hj : Δ ⊢[PRAAx] lt j (rowCount (s S) (s H)) := window_index (s S) (s H) (s U) i hu hi
  have hl : Δ ⊢[PRAAx] le (num 8) (s L) := by
    simpa only [s,Δ,Syn.shift,PTm.subst_num] using (Order.shift_le hL).wk
  have hHeight : Δ ⊢[PRAAx] le (s H) (s J+num 8) := by
    simpa only [s,Δ,Syn.shift,PTm.subst_add,PTm.subst_num] using (Order.shift_le hH).wk
  have hx : Δ ⊢[PRAAx] le (succ (s r)) (cutoff (s q) (s J) (s L)) := by
    simpa only [s,Δ,Syn.shift,PTm.subst_succ,subst_cutoff] using (Order.shift_le hX).wk
  have hb : Δ ⊢[PRAAx] le (binaryLength (succ (s r))) (s S*s m) := by
    simpa only [s,Δ,Syn.shift,PTm.subst_succ,PTm.subst_mul,subst_binaryLength] using (Order.shift_le hB).wk
  have hc : Δ ⊢[PRAAx] le (sourceWeightClock (s q) (s J) (s L) (s S*s m)) (s p) := by
    simpa only [s,Δ,Syn.shift,PTm.subst_mul,subst_sourceWeightClock] using (Order.shift_le hClock).wk
  have hyy : Δ ⊢[PRAAx] le (s Y*s Y) (succ (s r)) := by
    simpa only [s,Δ,Syn.shift,PTm.subst_mul,PTm.subst_succ] using (Order.shift_le hYY).wk
  have hs := (Order.shift_one_le hS).wk (ψ := lt i (two*s U))
  have hm' := (Order.shift_one_le hm).wk (ψ := lt i (two*s U))
  have hy' := (Order.shift_one_le hY).wk (ψ := lt i (two*s U))
  have hh' := (Order.shift_one_le hh).wk (ψ := lt i (two*s U))
  have point := scheduled_refined_row_against_bare (s q) (s J) (s L) (s S) (s H) j (s m) (s r) (s p) (s Y)
    (Order.shift_one_le hq).wk hl hs hm' (le_of_lt hj) hHeight hx hb hc hy' hyy
  let z := centeredVertex (s J) (s S) (s H) (two*s S) j
  let w := rowWeight (s K) (s y) (s h) (s S) (s H) j
  let C' := source (s q) (s J) (succ (reportSplitStage (s q) (s J) (s L)))
  let P' := pole (s J)
  have ev : Δ ⊢[PRAAx] entry V' i ≐ z :=
    (segment_lookup (queryRows (s J) (s S) (s H)) a' (two*s U) i hi).eqTrans (query_lookup _ _ _ _ hj)
  have ew : Δ ⊢[PRAAx] entry W' i ≐ w :=
    (segment_lookup (weightRows (s K) (s y) (s h) (s S) (s H)) a' (two*s U) i hi).eqTrans (weight_lookup _ _ _ _ _ _ hj)
  have ep : Δ ⊢[PRAAx] logDerivative C' (entry V' i) ≐ logDerivative C' z := by
    ipra_congr (logDerivative (var 0) (var 1) : PTm 2) with [.eqRefl C',ev] using [logDerivative]
  have eq : Δ ⊢[PRAAx] reciprocal (qsub (entry V' i) P') ≐ reciprocal (qsub z P') := by
    ipra_congr (reciprocal (qsub (var 0) (var 1)) : PTm 2) with [ev,.eqRefl P']
  have ea := (segment_lookup A₀ a' (two*s U) i hi).eqTrans (refined_row_at (s q) (s S) (s H) (s m) (succ (s r)) (s p) j hj)
  have eLeft := (scheduled_fold_body_at (Γ := Δ) (s q) (s J) (s L) V' W' i).eqTrans (qmul_congr ew (qsub_congr ep eq))
  have eRight := (product_at (Γ := Δ) W' A' i).eqTrans (qmul_congr ew ea)
  have wt := weight_bound (Γ := Δ) (s K) (s y) (s h) (s S) (s H) j (Order.shift_one_le hy).wk hh' hs
  have den := weight_denominator_positive (s h) (s S) hh' hs
  have den' := refined_row_denominator_positive (s q) (s J) (s L) (s S*s m) (succ (s r)) (s p) (s Y)
    (positive_product _ _ hs hm') (Common.one_le_succ _) hy'
  have near := distance_mul_left den den' wt point
  simp only [C,R,P,t,V,W,A,M,a,N,F,E,D,X,T,Syn.shift,windowQueries,windowWeights,subst_segment,
    subst_pairT,subst_queryRows,subst_weightRows,subst_refinedRows,subst_foldWithPoleData,subst_source,subst_roots,
    subst_pole,subst_reportSplitStage,subst_weightNumerator,subst_weightDenominator,
    subst_refinedRowNumerator,subst_refinedRowDenominator,PTm.subst_monus,PTm.subst_mul,two,PTm.subst_succ,PTm.subst_zero]
  exact distance_congr eLeft.eqSymm eRight.eqSymm (.eqRefl _) (.eqRefl _) near

/-- The original returned-root contour contribution reaches the bare
Euler window with independently refined real queries and unchanged weights. -/
theorem returned_refined_window_against_bare (K y h q J L S H U m r p Y : PTm n)
    (hy : Γ ⊢[PRAAx] le one y) (hh : Γ ⊢[PRAAx] le one h)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hS : Γ ⊢[PRAAx] le one S) (hm : Γ ⊢[PRAAx] le one m)
    (hU : Γ ⊢[PRAAx] le U (S*H)) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hX : Γ ⊢[PRAAx] le (succ r) (cutoff q J L))
    (hB : Γ ⊢[PRAAx] le (binaryLength (succ r)) (S*m))
    (hClock : Γ ⊢[PRAAx] le (sourceWeightClock q J L (S*m)) p)
    (hY : Γ ⊢[PRAAx] le one Y) (hYY : Γ ⊢[PRAAx] le (Y*Y) (succ r)) :
    let X := succ r
    let T := S*m
    let t := reportSplitStage q J L
    let R := roots q J t
    let Q := appendPoint R (pole J)
    let V := windowQueries J S H U
    let W := windowWeights K y h S H U
    let M := two*U
    let A := (two*H)*((num 3*phaseBudget y h)*splitTransferCost q J)
    let B := num 6*h*unit (succ t)
    let E := M*(weightNumerator y h*refinedRowNumerator q J L T X p Y)
    let D := weightDenominator h S*refinedRowDenominator q J L T X p Y
    Γ ⊢[PRAAx] distanceBounded
      (qsub (perRootFold Q V W M) (qmul (radiusPoint two one) (rootContribution Q V W M (length R))))
      (refinedWindow K y h q S H U m X p) (A*D+E*B) (B*D) := by
  intro X T t R Q V W M A B E D
  have hB₀ : Γ ⊢[PRAAx] le one B :=
    positive_product _ _ (positive_product _ _ (Common.one_le_succ (num 5)) hh) (unit_positive (succ t))
  have hD : Γ ⊢[PRAAx] le one D :=
    positive_product _ _ (weight_denominator_positive h S hh hS)
      (refined_row_denominator_positive q J L T X p Y (positive_product S m hS hm) (Common.one_le_succ r) hY)
  exact distance_triangle _ _ _ A B E D hB₀ hD
    (principal_right_fold_against_schedule K y h q J L S H U hy hh hq hL hS hH hU)
    (scheduled_refined_window_against_bare K y h q J L S H U m r p Y hy hh hq hL hS hm hU hH hX hB hClock hY hYY)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRightRefinedBareEulerWindow
