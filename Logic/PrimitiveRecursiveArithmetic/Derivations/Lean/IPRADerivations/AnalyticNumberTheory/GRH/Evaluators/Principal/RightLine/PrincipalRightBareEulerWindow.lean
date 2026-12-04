import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.RightLine.PrincipalRightBareEuler
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.RightLine.PrincipalRightLiteralEulerWindow

/-! The bare principal Euler rows on the exact original weighted contour window. -/

set_option autoImplicit false
set_option maxHeartbeats 1150000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRightBareEulerWindow

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_decode subst_sequence)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open CountedDiskPrincipalSplitChart (reportSplitStage)
open CountedGridResolutionTerm (resolutionT)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (positive_product qmul)
open GaussianRationalMetric (distanceBounded qsub)
open GaussianRationalRiemannRefinement (sum_distance)
open GaussianRationalRoundedPower (distance_mul_left)
open GaussianRationalSumSegments (segment segment_lookup subst_segment)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReconstructionRoots (distance_triangle)
open GaussianRootSchedule (binaryLength subst_binaryLength)
open PrincipalPoleContourGuards (pole)
open PrincipalRightBareEuler (bareValue subst_bareValue model_row_against_bare)
open PrincipalRightLiteralEulerRows (modelRows modelValue modelWindow model_row_at subst_modelRows)
open PrincipalRightLiteralEulerWindow
  (rowNumerator rowDenominator row_denominator_positive returned_window_against_finite_euler
    subst_cutoff subst_sourcePhaseClock subst_sourceWeightClock subst_reportSplitStage)
open PrincipalRightLiteralPrefix (sourcePhaseClock sourceWeightClock)
open PrincipalRightUniformSplitTransfer (splitTransferCost)
open PrincipalRightUnitPrefix (cutoff)
open PrincipalTaylorPrescribedAcceptance (subst_resolutionT)
open PrincipalTaylorSplit (roots source subst_source)
open QuarticTaylorCoefficientProgram (anchor subst_anchor)
open RetainedContourAppendPoint (appendPoint)
open RetainedRegularContourColumns (windowWeights)
open RetainedRightContourKernelError (phaseBudget)
open RetainedRightContourPrecision (windowQueries)
open RetainedRightContourRootSum (rowCount subst_rowCount perRootFold rootContribution weightRows subst_weightRows weight_lookup)
open RetainedRightContourValueTransfer
  (productBody product_at weightedWindow weightNumerator weightDenominator weight_denominator_positive weight_bound
    window_index subst_weightNumerator subst_weightDenominator)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def bareData (q S H X p : PTm n) : PTm n := pairT (pairT q S) (pairT H (pairT X p))

private def bareBody : PTm 2 :=
  let x := fstT (var 1)
  let y := sndT (var 1)
  bareValue (fstT x) (sndT x) (fstT y) (fstT (sndT y)) (sndT (sndT y)) (var 0)

def bareRows (q S H X p : PTm n) : PTm n :=
  sequence bareBody (rowCount S H) (bareData q S H X p)

ipra_subst bareData
ipra_subst bareRows [subst_sequence,subst_rowCount,subst_bareData]

theorem bare_row_at (q S H X p j : PTm n) (hj : Γ ⊢[PRAAx] lt j (rowCount S H)) :
    Γ ⊢[PRAAx] entry (bareRows q S H X p) j ≐ bareValue q S H X p j := by
  refine (sequence_decode bareBody hj).eqTrans ?_
  simp only [bareBody,inst2,subst_bareValue,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  have a := fst_pair (Γ := Γ) (pairT q S) (pairT H (pairT X p))
  have b := snd_pair (Γ := Γ) (pairT q S) (pairT H (pairT X p))
  ipra_congr (bareValue (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
    with [a.fstE,a.sndE,b.fstE,b.sndE.fstE,b.sndE.sndE,.eqRefl j] using [bareData]

/-- The bare signed finite Euler head on the identical weighted window. -/
def bareWindow (K y h q S H U X p : PTm n) : PTm n :=
  weightedWindow K y h S H U (bareRows q S H X p)

def cancellationDenominator (q J L S X : PTm n) : PTm n :=
  let D := num 16*resolutionT q L (J+num 8)
  let Q := num 64*X
  let U := unit (sourcePhaseClock q J L)
  num 16*((D*(Q*U))*S)

def cancellationNumerator (q J L S X : PTm n) : PTm n :=
  let D := num 16*resolutionT q L (J+num 8)
  let U := unit (sourcePhaseClock q J L)
  let Q := num 64*X
  let E := num 65*U+(X*num 4)*Q+(X*num 18)*Q
  let Vden := D*(Q*U)
  let Verr := num 9*(Q*U)+E*D
  (num 34*binaryLength X)*(((num 16*anchor J)*Verr)*S+Vden)

ipra_subst cancellationDenominator [subst_resolutionT,subst_unit,subst_sourcePhaseClock]
ipra_subst cancellationNumerator [subst_resolutionT,subst_unit,subst_sourcePhaseClock,subst_binaryLength,subst_anchor]

theorem cancellation_denominator_positive (q J L S X : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hX : Γ ⊢[PRAAx] le one X) :
    Γ ⊢[PRAAx] le one (cancellationDenominator q J L S X) := by
  have h16 := Common.one_le_succ (Γ := Γ) (num 15)
  have hQ := positive_product _ _ (Common.one_le_succ (num 63)) hX
  have hD := positive_product _ _ h16 (unit_positive (Γ := Γ) (succ (CountedGridResolutionTerm.precisionExponentT q L (J+num 8))))
  exact positive_product _ _ h16
    (positive_product _ _ (positive_product _ _ hD (positive_product _ _ hQ (unit_positive _))) hS)

/-- Sum the checked cancellation errors with the original window weights. -/
theorem model_window_against_bare (K y h q J L S H U X p : PTm n)
    (hy : Γ ⊢[PRAAx] le one y) (hh : Γ ⊢[PRAAx] le one h)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hS : Γ ⊢[PRAAx] le one S) (hU : Γ ⊢[PRAAx] le U (S*H))
    (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hX : Γ ⊢[PRAAx] le one X) (hcut : Γ ⊢[PRAAx] le X (cutoff q J L))
    (hClock : Γ ⊢[PRAAx] le (sourceWeightClock q J L S) p) :
    let E := cancellationNumerator q J L S X
    let D := cancellationDenominator q J L S X
    Γ ⊢[PRAAx] distanceBounded (modelWindow K y h q J L S H U X p)
      (bareWindow K y h q S H U X p)
      ((two*U)*(weightNumerator y h*E)) (weightDenominator h S*D) := by
  intro E D
  let M := two*U
  let a := monus (S*H) U
  let C := source q J (succ (reportSplitStage q J L))
  let W := segment (weightRows K y h S H) a M
  let A := segment (modelRows q J C S H X p) a M
  let B := segment (bareRows q S H X p) a M
  let R := weightNumerator y h
  let F := weightDenominator h S
  have hD := cancellation_denominator_positive q J L S X hS hX
  have hF := weight_denominator_positive h S hh hS
  change Γ ⊢[PRAAx] distanceBounded (sum productBody M (pairT W A)) (sum productBody M (pairT W B)) (M*(R*E)) (F*D)
  refine sum_distance productBody productBody M (pairT W A) (pairT W B)
    (R*E) (F*D) (positive_product _ _ hF hD) (.allI (.impI ?_))
  let s (v : PTm n) := Syn.shift v
  let i : PTm (n+1) := var 0
  let a' := monus (s S*s H) (s U)
  let j := a'+i
  let Δ := lt i (two*s U) :: Γ.map Fm.shift
  let C' := source (s q) (s J) (succ (reportSplitStage (s q) (s J) (s L)))
  let W₀ := weightRows (s K) (s y) (s h) (s S) (s H)
  let A₀ := modelRows (s q) (s J) C' (s S) (s H) (s X) (s p)
  let B₀ := bareRows (s q) (s S) (s H) (s X) (s p)
  let W' := segment W₀ a' (two*s U)
  let A' := segment A₀ a' (two*s U)
  let B' := segment B₀ a' (two*s U)
  have hi : Δ ⊢[PRAAx] lt i (two*s U) := Prf.hyp0
  have hu : Δ ⊢[PRAAx] le (s U) (s S*s H) := by
    simpa only [s,Δ,Syn.shift,PTm.subst_mul] using (Order.shift_le hU).wk
  have hj : Δ ⊢[PRAAx] lt j (rowCount (s S) (s H)) := window_index (s S) (s H) (s U) i hu hi
  have hl : Δ ⊢[PRAAx] le (num 8) (s L) := by
    simpa only [s,Δ,Syn.shift,PTm.subst_num] using (Order.shift_le hL).wk
  have hHeight : Δ ⊢[PRAAx] le (s H) (s J+num 8) := by
    simpa only [s,Δ,Syn.shift,PTm.subst_add,PTm.subst_num] using (Order.shift_le hH).wk
  have hCut : Δ ⊢[PRAAx] le (s X) (cutoff (s q) (s J) (s L)) := by
    simpa only [s,Δ,Syn.shift,subst_cutoff] using (Order.shift_le hcut).wk
  have hClock' : Δ ⊢[PRAAx] le (sourceWeightClock (s q) (s J) (s L) (s S)) (s p) := by
    simpa only [s,Δ,Syn.shift,subst_sourceWeightClock] using (Order.shift_le hClock).wk
  have hs := (Order.shift_one_le hS).wk (ψ := lt i (two*s U))
  have point : Δ ⊢[PRAAx] distanceBounded (modelValue (s q) (s J) C' (s S) (s H) (s X) (s p) j)
      (bareValue (s q) (s S) (s H) (s X) (s p) j)
      (cancellationNumerator (s q) (s J) (s L) (s S) (s X)) (cancellationDenominator (s q) (s J) (s L) (s S) (s X)) :=
    model_row_against_bare (s q) (s J) (s L) (s S) (s H) j (s X) (s p)
      (Order.shift_one_le hq).wk hl hs (le_of_lt hj) hHeight (Order.shift_one_le hX).wk hCut hClock'
  have ew := (segment_lookup W₀ a' (two*s U) i hi).eqTrans (weight_lookup (s K) (s y) (s h) (s S) (s H) j hj)
  have ea := (segment_lookup A₀ a' (two*s U) i hi).eqTrans (model_row_at (s q) (s J) C' (s S) (s H) (s X) (s p) j hj)
  have eb := (segment_lookup B₀ a' (two*s U) i hi).eqTrans (bare_row_at (s q) (s S) (s H) (s X) (s p) j hj)
  have eLeft := (product_at (Γ := Δ) W' A' i).eqTrans (qmul_congr ew ea)
  have eRight := (product_at (Γ := Δ) W' B' i).eqTrans (qmul_congr ew eb)
  have hh' := (Order.shift_one_le hh).wk (ψ := lt i (two*s U))
  have wt := weight_bound (Γ := Δ) (s K) (s y) (s h) (s S) (s H) j (Order.shift_one_le hy).wk hh' hs
  have den := weight_denominator_positive (s h) (s S) hh' hs
  have near := distance_mul_left den (cancellation_denominator_positive (s q) (s J) (s L) (s S) (s X) hs
    (Order.shift_one_le hX).wk) wt point
  simp only [W,A,B,M,a,C,R,F,E,D,Syn.shift,subst_segment,subst_pairT,subst_weightRows,subst_modelRows,
    subst_bareRows,subst_source,subst_reportSplitStage,subst_weightNumerator,subst_weightDenominator,
    subst_cancellationNumerator,subst_cancellationDenominator,PTm.subst_monus,PTm.subst_mul,two,PTm.subst_succ,PTm.subst_zero]
  exact distance_congr eLeft.eqSymm eRight.eqSymm (.eqRefl _) (.eqRefl _) near

/-- The ordered returned-root expression and its distinguished pole term
approximate the bare Euler head on the original weighted window. -/
theorem returned_window_against_bare (K y h q J L S H U r p Y : PTm n)
    (hy : Γ ⊢[PRAAx] le one y) (hh : Γ ⊢[PRAAx] le one h)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hS : Γ ⊢[PRAAx] le one S) (hU : Γ ⊢[PRAAx] le U (S*H))
    (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hX : Γ ⊢[PRAAx] le (succ r) (cutoff q J L))
    (hB : Γ ⊢[PRAAx] le (binaryLength (succ r)) S)
    (hClock : Γ ⊢[PRAAx] le (sourceWeightClock q J L S) p)
    (hY : Γ ⊢[PRAAx] le one Y) (hYY : Γ ⊢[PRAAx] le (Y*Y) (succ r)) :
    let X := succ r
    let t := reportSplitStage q J L
    let R := roots q J t
    let Q := appendPoint R (pole J)
    let V := windowQueries J S H U
    let W := windowWeights K y h S H U
    let M := two*U
    let A := (two*H)*((num 3*phaseBudget y h)*splitTransferCost q J)
    let B := num 6*h*unit (succ t)
    let E := M*(weightNumerator y h*rowNumerator q J L S X p Y)
    let D := weightDenominator h S*rowDenominator q J L S X p Y
    let Ec := M*(weightNumerator y h*cancellationNumerator q J L S X)
    let Dc := weightDenominator h S*cancellationDenominator q J L S X
    Γ ⊢[PRAAx] distanceBounded
      (qsub (perRootFold Q V W M) (qmul (radiusPoint two one) (rootContribution Q V W M (length R))))
      (bareWindow K y h q S H U X p) ((A*D+E*B)*Dc+Ec*(B*D)) ((B*D)*Dc) := by
  intro X t R Q V W M A B E D Ec Dc
  have hX' : Γ ⊢[PRAAx] le one X := Common.one_le_succ r
  have hWeight := weight_denominator_positive h S hh hS
  have hB₀ : Γ ⊢[PRAAx] le one B :=
    positive_product _ _ (positive_product _ _ (Common.one_le_succ (num 5)) hh) (unit_positive (succ t))
  have hD : Γ ⊢[PRAAx] le one D :=
    positive_product _ _ hWeight (row_denominator_positive q J L S X p Y hS hX' hY)
  have hDc : Γ ⊢[PRAAx] le one Dc :=
    positive_product _ _ hWeight (cancellation_denominator_positive q J L S X hS hX')
  exact distance_triangle _ _ _ _ _ _ _ (positive_product _ _ hB₀ hD) hDc
    (returned_window_against_finite_euler K y h q J L S H U r p Y hy hh hq hL hS hU hH hX hB hClock hY hYY)
    (model_window_against_bare K y h q J L S H U X p hy hh hq hL hS hU hH hX' hX hClock)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRightBareEulerWindow
