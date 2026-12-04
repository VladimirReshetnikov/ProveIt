import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalMarkSearch
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.RetainedSelectedHeightClearance

/-!
# The signed contour residual at the computed cost mark

The bounded search certifies both horizontal guards on the report's
height mesh. Scale them to the common contour denominator and use
the same returned root list in the signed residual.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalMarkedResidual

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GeneratedExponentTables (block count)
open NonprincipalExponentTaylorSplit (roots status)
open RetainedSelectedMeshSchedule (reportHeightDivisions reportLeftDivisions safetyDenominator)
open RetainedRectangleMeshCap (sizeBase)
open RetainedHorizontalMarkSearch (findMark find_mark_accepted)
open RetainedHorizontalPassingMark (accepts)
open RetainedRectangleRootSelection (meshDenominator leftNumerator heightNumerator)
open RetainedSelectedSignedRectangleClock (selected_height_window)
open RetainedSignedRectangleClock (selected_left_at_least_quarter)
open RetainedSelectedHeightClearance (height_guard_congr)
open RetainedHorizontalContourClearance (heightGuard)
open RetainedContourGuardScaling (height_guard_scale)
open RetainedInteriorCommonMesh (commonDenominator)
open RetainedScheduledContourResidual (precisionDenominator scheduled_residual_of_three_guards_at)
open RetainedScheduledOccurrenceContour (kernelPrecision meshFactor scaleFactor sampleClock sampleClockAt)
open RetainedUniformRootPhaseCaps (capOfRoots)
open RetainedRootPhaseSchedule (clock)
open RetainedSignedGaussianResidual (value)
open RetainedVerticalContourClearance (realGuard)
open GaussianRationalHorner (positive_product qzero)
open GaussianRationalMetric (distanceBounded)
open GaussianRootSchedule (binaryLength)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem safety_positive (R : PTm n) : Γ ⊢[PRAAx] le one (safetyDenominator R) :=
  positive_product _ _ (Common.one_le_succ (num 1023)) (Common.one_le_succ (length R))

theorem height_mesh_positive (R : PTm n) : Γ ⊢[PRAAx] le one (reportHeightDivisions R) :=
  positive_product _ _ (pw_one_le (Common.one_le_succ (num 1023)) (num 2))
    (pw_one_le (Common.one_le_succ (length R)) (num 3))

theorem left_mesh_positive (R J y h : PTm n) : Γ ⊢[PRAAx] le one (reportLeftDivisions R J y h) := by
  have j : Γ ⊢[PRAAx] le one (J+num 2) := le_trans (Common.one_le_succ (num 1)) (le_add_left _ _)
  have z : Γ ⊢[PRAAx] le one (sizeBase y h) := Common.one_le_succ _
  exact positive_product _ _ (pw_one_le (safety_positive R) (num 2))
    (positive_product _ _
      (positive_product _ _ (positive_product _ _ (Common.one_le_succ (num 9999)) j)
        (pw_one_le z (num 2))) (Common.one_le_succ (length R)))

/-- The computed mark gives the literal signed clearance on the common mesh. -/
theorem marked_height_guards (q J R a c N : PTm n)
    (hb : Γ ⊢[PRAAx] le (findMark q J R a c) (reportHeightDivisions R)) :
    let M := reportHeightDivisions R
    let S := meshDenominator N M
    let U := heightNumerator J N M (findMark q J R a c)
    let G := safetyDenominator R
    Γ ⊢[PRAAx] heightGuard R S zero U one G ⋏ heightGuard R S U zero one G := by
  intro M S U G
  let b := findMark q J R a c
  let t := J*M+b
  let F := num 8*N
  have accepted := find_mark_accepted q J R a c hb
  have edge : Γ ⊢[PRAAx] F*t ≐ U := mul_comm _ _
  exact .andI
    (height_guard_congr R S (F*zero) (F*t) zero U G (mul_zero F) edge
      (height_guard_scale F R M zero t one G accepted.andE₂.andE₁))
    (height_guard_congr R S (F*t) (F*zero) U zero G edge (mul_zero F)
      (height_guard_scale F R M t zero one G accepted.andE₁))

/-- Use the computed horizontal mark and its clearance certificate with
an independently paid residual mesh and clocks. -/
theorem marked_report_residual_at (y h q ordinal J k H a atop abot D F K t z : PTm n)
    (hy : Γ ⊢[PRAAx] le one y) (hh : Γ ⊢[PRAAx] le one h)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hJ : Γ ⊢[PRAAx] le one J) (hWin : Γ ⊢[PRAAx] le (succ J) H)
    (hH : Γ ⊢[PRAAx] le H (J+num 8)) (hk : Γ ⊢[PRAAx] le (num 550) k)
    (hD : Γ ⊢[PRAAx] le one D)
    (hs : let O := entry (block q) ordinal
      Γ ⊢[PRAAx] status (sndT O) q (fstT O) J k ≐ one) :
    let O := entry (block q) ordinal
    let R := roots (sndT O) q (fstT O) J k
    let b := findMark q J R atop abot
    let N := reportLeftDivisions R J y h
    let M := reportHeightDivisions R
    let S := meshDenominator N M
    let L := leftNumerator N M a
    let U := heightNumerator J N M b
    let E := safetyDenominator R
    let B := binaryLength (y+h)
    let C := capOfRoots y h J S U R
    let V := precisionDenominator R D
    let W := E+commonDenominator R
    let p := kernelPrecision C y h W H V
    let A := F*commonDenominator R
    (Γ ⊢[PRAAx] le (meshFactor C p B H J y h V R) F) →
    (Γ ⊢[PRAAx] le (sampleClockAt C p B H J y h V R S F) K) →
    (Γ ⊢[PRAAx] le (clock C V) t) →
    (Γ ⊢[PRAAx] le a N) → (Γ ⊢[PRAAx] le b M) →
    (Γ ⊢[PRAAx] realGuard R J L S one E) →
    (Γ ⊢[PRAAx] accepts q J R atop abot b ⋏
      distanceBounded (value (t+num 3) K y h q ordinal J k H (A*S) (A*L) (A*U)) qzero one D) := by
  intro O R b N M S L U E B C V W p A hFpaid hK htClock ha hb hleft
  have hN := left_mesh_positive (Γ := Γ) R J y h
  have hM := height_mesh_positive (Γ := Γ) R
  have hS : Γ ⊢[PRAAx] le one S :=
    positive_product _ _ (positive_product _ _ (Common.one_le_succ (num 7)) hN) hM
  have hL : Γ ⊢[PRAAx] le L (two*S) := by
    have first := mul_le_mul_right M (add_le_add_left (two*N) ha)
    apply le_trans first
    apply le_of_eq_add (d := num 13*N*M)
    dsimp only [S,meshDenominator]
    ipra_ring
  have geometry := selected_height_window J H N M b hJ hN hM hb hWin
  have guards := marked_height_guards q J R atop abot N hb
  exact .andI (find_mark_accepted q J R atop abot hb).andE₂.andE₂
    (scheduled_residual_of_three_guards_at y h q ordinal J k H S L U E D z F K t hy hh hq ho hH hk
      hS hL (selected_left_at_least_quarter N M a) geometry.andE₂ (safety_positive R) hD hs
      hFpaid hK htClock guards.andE₁ guards.andE₂ hleft)

/-- At the passing mark, use the original left and height meshes for the same
signed residual and retain the exact horizontal cost certificate. -/
theorem marked_report_residual (y h q ordinal J k H a atop abot D : PTm n)
    (hy : Γ ⊢[PRAAx] le one y) (hh : Γ ⊢[PRAAx] le one h)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hJ : Γ ⊢[PRAAx] le one J) (hWin : Γ ⊢[PRAAx] le (succ J) H)
    (hH : Γ ⊢[PRAAx] le H (J+num 8)) (hk : Γ ⊢[PRAAx] le (num 550) k)
    (hD : Γ ⊢[PRAAx] le one D)
    (hs : let O := entry (block q) ordinal
      Γ ⊢[PRAAx] status (sndT O) q (fstT O) J k ≐ one) :
    let O := entry (block q) ordinal
    let R := roots (sndT O) q (fstT O) J k
    let b := findMark q J R atop abot
    let N := reportLeftDivisions R J y h
    let M := reportHeightDivisions R
    let S := meshDenominator N M
    let L := leftNumerator N M a
    let U := heightNumerator J N M b
    let E := safetyDenominator R
    let B := binaryLength (y+h)
    let C := capOfRoots y h J S U R
    let V := precisionDenominator R D
    let W := E+commonDenominator R
    let p := kernelPrecision C y h W H V
    let A := scaleFactor C p B H J y h V R
    let K := sampleClock C p B H J y h V R S
    (Γ ⊢[PRAAx] le a N) → (Γ ⊢[PRAAx] le b M) →
    (Γ ⊢[PRAAx] realGuard R J L S one E) →
    (Γ ⊢[PRAAx] accepts q J R atop abot b ⋏
      distanceBounded (value (clock C V+num 3) K y h q ordinal J k H (A*S) (A*L) (A*U)) qzero one D) := by
  intro O R b N M S L U E B C V W p A K ha hb hleft
  exact marked_report_residual_at y h q ordinal J k H a atop abot D
    (meshFactor C p B H J y h V R) K (clock C V) zero hy hh hq ho hJ hWin hH hk hD hs
    (le_refl _) (le_refl _) (le_refl _) ha hb hleft

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalMarkedResidual
