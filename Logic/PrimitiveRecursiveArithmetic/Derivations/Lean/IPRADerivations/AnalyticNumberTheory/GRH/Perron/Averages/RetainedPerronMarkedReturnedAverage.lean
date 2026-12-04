import IPRADerivations.AnalyticNumberTheory.GRH.Perron.Averages.RetainedPerronPrimeAverageError
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedNonprincipalCircleCap
import IPRADerivations.AnalyticNumberTheory.GRH.Perron.Schedule.RetainedPerronReturnedClock
import IPRADerivations.AnalyticNumberTheory.GRH.Perron.Averages.RetainedPerronScheduledAverage
import IPRADerivations.AnalyticNumberTheory.GRH.Perron.Closure.RetainedPerronCommonClosureMesh
import IPRADerivations.AnalyticNumberTheory.GRH.Perron.Schedule.RetainedPerronTurnNormalization
import IPRADerivations.AnalyticNumberTheory.GRH.Euler.RightLine.RetainedRightReturnedEulerFold
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.RetainedSelectedSignedRectangleClock

/-! Compare the original marked right contour to the sampled prime-power average. -/

set_option autoImplicit false
set_option maxHeartbeats 680000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPerronMarkedReturnedAverage

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open ComplexQuarticDyadicTail (dyadic)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianFactorBudget (power_positive)
open GaussianReconstructionRoots (distance_triangle)
open GaussianRootSchedule (binaryLength)
open RetainedPerronPrimeAverageError (sampled_average_against_literal_primes)
open RetainedPerronPrimeCutoff (sampledPrimeSum)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_triangle_same)
open GaussianRationalHorner (positive_product qadd_canonical)
open GaussianRationalMetric (distanceBounded)
open GeneratedExponentTables (block count)
open NonprincipalExponentTaylorSplit (roots)
open RetainedHorizontalMarkSearch (findMark)
open RetainedHorizontalNonprincipalCenter (split_success)
open RetainedNonprincipalCircleCap (actual_nonprincipal_mark)
open RetainedPerronCommonClosureMesh (commonClosureRefinement)
open RetainedPerronCommonCutoffClocks (commonTurnPrecision commonRefinementBudgetAtHeight)
open RetainedPerronComputedCutoffRows (refinementAtHeight refined_window_geometry_at_height_with_refinement)
open RetainedPerronMixedGeometry (closingPrecisionAtHeight)
open RetainedPerronMixedPayments (closingHeight closingWindingIndex)
open RetainedPerronReturnedClock (returnedMarkedObservation returned_marked_observation_paid)
open RetainedPerronScheduledAverage (scheduled_perron_average_at_height_with_clocks)
open RetainedPerronTurnNormalization (normalizeContour normalize_contour_distance)
open RetainedPrimePowerEulerName (shell)
open RetainedRadiusMark (radiusMark)
open RetainedRectangleMeshCap (sizeBase)
open RetainedRectangleRootSelection (meshDenominator heightNumerator)
open RetainedRightContourIntegration (quotientSample)
open RetainedRightContourRootSum (retained_right_height)
open RetainedRightContourValueTransfer (valueClock)
open RetainedRightPerronSmoothedAverage (sampledAverage)
open RetainedRightReturnedEulerFold (returned_root_window_euler_error_at)
open RetainedRightReturnedEulerQuotient (comparisonStage original_split_floor)
open RetainedSelectedMeshSchedule (reportLeftDivisions reportHeightDivisions safetyDenominator)
open RetainedSelectedSignedRectangleClock (selected_height_interval)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem original_mesh_positive (R J y h : PTm n) :
    Γ ⊢[PRAAx] le one (meshDenominator (reportLeftDivisions R J y h) (reportHeightDivisions R)) := by
  have hSafety : Γ ⊢[PRAAx] le one (safetyDenominator R) :=
    positive_product _ _ (Common.one_le_succ (num 1023)) (Common.one_le_succ _)
  have hJ : Γ ⊢[PRAAx] le one (J+num 2) :=
    le_trans Common.one_le_two (le_add_left two J)
  have hL : Γ ⊢[PRAAx] le one (reportLeftDivisions R J y h) := by
    unfold reportLeftDivisions
    exact positive_product _ _ (power_positive _ _ hSafety)
      (positive_product _ _
        (positive_product _ _ (positive_product _ _ (Common.one_le_succ (num 9999)) hJ)
          (power_positive (sizeBase y h) _ (Common.one_le_succ _))) (Common.one_le_succ _))
  have hH : Γ ⊢[PRAAx] le one (reportHeightDivisions R) :=
    positive_product _ _ (power_positive _ _ (Common.one_le_succ (num 1023)))
      (power_positive _ _ (Common.one_le_succ _))
  exact positive_product _ _ (positive_product _ _ (Common.one_le_succ (num 7)) hL) hH

/-- Compare the normalized root quotient to the sampled prime-power average on
a paid mesh and at the supplied row-weight and full-turn precisions.
The selected height is that of the computed mark on the original successful split. -/
theorem computed_marked_right_average_with_clocks (v y h q o z K F t : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hy : Γ ⊢[PRAAx] le one y) (hh : Γ ⊢[PRAAx] le one h) :
    let v' := succ v
    let b := pw (y+h) (num 3)+pw y (num 3)
    let s := returnedMarkedObservation b y h v'
    let J := closingHeight b s v'
    let H := succ J
    let k := comparisonStage (succ (succ (valueClock v' y h H))) q J
    let C := entry (block q) o
    let R := roots (sndT C) q (fstT C) J k
    let N := reportLeftDivisions R J y h
    let M := reportHeightDivisions R
    let mark := findMark q J R (radiusMark J R true) (radiusMark J R false)
    let S₀ := meshDenominator N M
    let U₀ := heightNumerator J N M mark
    let T := closingWindingIndex s v'
    let p := closingPrecisionAtHeight b s v' H H
    let G := two*shell s
    let A := commonClosureRefinement J J S₀ U₀ F
    (Γ ⊢[PRAAx] le p K) →
    (Γ ⊢[PRAAx] le (commonRefinementBudgetAtHeight p y h G J J S₀ U₀ H T (dyadic (shell s))) F) →
    (Γ ⊢[PRAAx] le (commonTurnPrecision p y h G J J S₀ H T (dyadic (shell s))) t) →
    (Γ ⊢[PRAAx] distanceBounded
      (normalizeContour t z (quotientSample K y h q o J k (A*S₀) H (A*U₀)))
      (sampledAverage s y h q o) one (unit v)) := by
  intro v' b s J H k C R N M mark S₀ U₀ T p G A hK hF ht
  let r := succ (succ (valueClock v' y h H))
  let S := A*S₀
  let U := A*U₀
  have hk := original_split_floor r q J k (le_succ_self (Γ := Γ) k)
  have status := split_success q o J k hq ho hk
  have marks : Γ ⊢[PRAAx] le mark M := (actual_nonprincipal_mark q o J k hq ho hk).andE₁
  have band := selected_height_interval J N M mark marks
  have hS₀ : Γ ⊢[PRAAx] le one S₀ := original_mesh_positive R J y h
  have hH : Γ ⊢[PRAAx] le H (J+num 8) :=
    le_congr (by dsimp only [H]; ipra_ring) (.eqRefl _)
      (add_le_add_left J (le_of_eq_add (d := num 7) (by ipra_ring) : Γ ⊢[PRAAx] le one (num 8)))
  have geo := refined_window_geometry_at_height_with_refinement s p y h G J J S₀ U₀ H T F hS₀ band.andE₂ hF
  have time := returned_marked_observation_paid (Γ := Γ) b y h v'
  have root := returned_root_window_euler_error_at v' s K y h q o J k S H U hy hh hq ho
    geo.andE₁ hH geo.andE₂ status time.andE₂ (le_succ_self k)
  have read := retained_right_height K y h q o J k S H U hq ho geo.andE₁ hH hk geo.andE₂ status
  have right := distance_congr read.eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _) root
  have sample := scheduled_perron_average_at_height_with_clocks s y h q o J S₀ U₀ H v' z K F t
    hq ho hy hh hS₀ time.andE₁ band.andE₁ band.andE₂ band.andE₂ hK hF ht
  have extra := unit_positive (Γ := Γ) v'
  have joined := distance_triangle_same _ _ _ _ _ _ extra right sample
  have twice : Γ ⊢[PRAAx] unit v' ≐ unit v*two := pw_succ two v
  have canonical : Γ ⊢[PRAAx] GaussianRationalHorner.canonical (sampledAverage s y h q o) := by
    unfold sampledAverage RetainedPrimeAverageUnsmoothing.smoothed
    exact qadd_canonical _ _
  exact normalize_contour_distance t z (quotientSample K y h q o J k S H U) (sampledAverage s y h q o)
    one (unit v) (unit_positive v) canonical
    (distance_radius_mono _ _ _ _ one (unit v) extra (unit_positive v)
      (le_of_eq_add (d := zero) ((congrMul (.eqRefl one) twice).eqTrans (by ipra_ring))) joined)

theorem computed_marked_right_average_with_refinement (v y h q o z K F : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hy : Γ ⊢[PRAAx] le one y) (hh : Γ ⊢[PRAAx] le one h) :
    let v' := succ v
    let b := pw (y+h) (num 3)+pw y (num 3)
    let s := returnedMarkedObservation b y h v'
    let J := closingHeight b s v'
    let H := succ J
    let k := comparisonStage (succ (succ (valueClock v' y h H))) q J
    let C := entry (block q) o
    let R := roots (sndT C) q (fstT C) J k
    let N := reportLeftDivisions R J y h
    let M := reportHeightDivisions R
    let mark := findMark q J R (radiusMark J R true) (radiusMark J R false)
    let S₀ := meshDenominator N M
    let U₀ := heightNumerator J N M mark
    let T := closingWindingIndex s v'
    let p := closingPrecisionAtHeight b s v' H H
    let G := two*shell s
    let A := commonClosureRefinement J J S₀ U₀ F
    let t := commonTurnPrecision p y h G J J S₀ H T (dyadic (shell s))
    (Γ ⊢[PRAAx] le p K) →
    (Γ ⊢[PRAAx] le (commonRefinementBudgetAtHeight p y h G J J S₀ U₀ H T (dyadic (shell s))) F) →
    (Γ ⊢[PRAAx] distanceBounded
      (normalizeContour t z (quotientSample K y h q o J k (A*S₀) H (A*U₀)))
      (sampledAverage s y h q o) one (unit v)) := by
  intro v' b s J H k C R N M mark S₀ U₀ T p G A t hK hF
  exact computed_marked_right_average_with_clocks v y h q o z K F t hq ho hy hh hK hF (le_refl _)

/-- The computed original horizontal mark on the actual successful split
gives a normalized right quotient within the requested dyadic tolerance
of the sampled smoothed prime-power average. -/
theorem computed_marked_right_average (v y h q o z : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hy : Γ ⊢[PRAAx] le one y) (hh : Γ ⊢[PRAAx] le one h) :
    let v' := succ v
    let b := pw (y+h) (num 3)+pw y (num 3)
    let s := returnedMarkedObservation b y h v'
    let J := closingHeight b s v'
    let H := succ J
    let k := comparisonStage (succ (succ (valueClock v' y h H))) q J
    let C := entry (block q) o
    let R := roots (sndT C) q (fstT C) J k
    let N := reportLeftDivisions R J y h
    let M := reportHeightDivisions R
    let mark := findMark q J R (radiusMark J R true) (radiusMark J R false)
    let S₀ := meshDenominator N M
    let U₀ := heightNumerator J N M mark
    let T := closingWindingIndex s v'
    let p := closingPrecisionAtHeight b s v' H H
    let G := two*shell s
    let A := refinementAtHeight s p y h G J J S₀ U₀ H T
    let t := commonTurnPrecision p y h G J J S₀ H T (dyadic (shell s))
    Γ ⊢[PRAAx] distanceBounded
      (normalizeContour t z (quotientSample p y h q o J k (A*S₀) H (A*U₀)))
      (sampledAverage s y h q o) one (unit v) :=
  computed_marked_right_average_with_refinement v y h q o z _ _ hq ho hy hh
    (le_refl _) (le_refl _)

/-- Read the same marked right edge against the original literal prime sum.
The error includes the finite unsmoothing and proper-power contributions. -/
theorem computed_marked_right_prime_sum (v y h q o z : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hy : Γ ⊢[PRAAx] le one y) (hh : Γ ⊢[PRAAx] le one h) :
    let v' := succ v
    let b := pw (y+h) (num 3)+pw y (num 3)
    let s := returnedMarkedObservation b y h v'
    let J := closingHeight b s v'
    let H := succ J
    let k := comparisonStage (succ (succ (valueClock v' y h H))) q J
    let C := entry (block q) o
    let R := roots (sndT C) q (fstT C) J k
    let N := reportLeftDivisions R J y h
    let M := reportHeightDivisions R
    let mark := findMark q J R (radiusMark J R true) (radiusMark J R false)
    let S₀ := meshDenominator N M
    let U₀ := heightNumerator J N M mark
    let T := closingWindingIndex s v'
    let p := closingPrecisionAtHeight b s v' H H
    let G := two*shell s
    let A := refinementAtHeight s p y h G J J S₀ U₀ H T
    let t := commonTurnPrecision p y h G J J S₀ H T (dyadic (shell s))
    let L := binaryLength y
    let P := h*(num 65*binaryLength (y+h))+(succ (succ (isqrt y)*succ L))*(num 65*L)
    Γ ⊢[PRAAx] distanceBounded
      (normalizeContour t z (quotientSample p y h q o J k (A*S₀) H (A*U₀)))
      (sampledPrimeSum s y q o) (num 64+P*unit v) (unit v*num 64) := by
  let b := pw (y+h) (num 3)+pw y (num 3)
  let s := returnedMarkedObservation b y h (succ v)
  have marked := computed_marked_right_average v y h q o z hq ho hy hh
  have primes := sampled_average_against_literal_primes s y h q o hq ho hh
  have h64 : Γ ⊢[PRAAx] le one (num 64) := Common.one_le_succ (num 63)
  exact distance_congr (.eqRefl _) (.eqRefl _) (congrAdd (one_mul (num 64)) (.eqRefl _))
    (.eqRefl _) (distance_triangle _ _ _ _ _ _ _ (unit_positive v) h64 marked primes)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPerronMarkedReturnedAverage
