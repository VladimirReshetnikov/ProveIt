import IPRADerivations.AnalyticNumberTheory.GRH.RetainedScheduledOccurrenceContour
import IPRADerivations.AnalyticNumberTheory.GRH.RetainedContourStrictCrossing
import IPRADerivations.AnalyticNumberTheory.GRH.RetainedRootSignedResidual

/-! # A computed tolerance for the original selected contour residual -/

set_option autoImplicit false
set_option maxHeartbeats 790000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedScheduledContourResidual

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalHorner (qzero positive_product)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalDistanceOrder (distance_radius_mono)
open GaussianRationalSyntheticDivision (canonicalCoefficients canonical_coefficient_at)
open GaussianCoefficientNameBounds (unit)
open GaussianRootSchedule (binaryLength binary_length_correct)
open RetainedUniformRootPhaseCaps (capOfRoots)
open RetainedScheduledOccurrenceContour (kernelPrecision meshFactor scaleFactor sampleClock scheduled_column)
open RetainedContourOccurrenceReserve (reserve)
open RetainedContourGuardScaling (refined_guards)
open RetainedContourStrictCrossing (strict_crossing_of_guards)
open RetainedHorizontalContourClearance (heightGuard)
open RetainedVerticalContourClearance (realGuard)
open RetainedInteriorCommonMesh (commonDenominator common_denominator_positive)
open RetainedRootSignedResidual (occurrenceTolerance original_residual_of_occurrences)
open RetainedRootPhaseSchedule (phaseBudget degree refinement_positive refinement clock)
open RetainedInteriorRegularTolerance (regularPrecision)
open RetainedWeightedColumnTolerance (precision)
open RetainedExteriorPoleTolerance (perimeterBound)
open RetainedRotatedPoleTolerance (minDegree minMesh)
open RetainedKernelNumeratorPolynomial (requiredClock)
open RetainedSignedGaussianResidual (value)
open GeneratedExponentTables (block count)
open NonprincipalExponentTaylorSplit (roots status source)
open QuadraticTaylorSplit (horizon splitStage)
open CharacterMachinFullTurnName (fullTurnName)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

ipra_subst regularPrecision [two]
ipra_subst precision [two]
ipra_subst perimeterBound
ipra_subst minDegree [two]
ipra_subst minMesh [two]
ipra_subst phaseBudget
ipra_subst degree
ipra_subst refinement
ipra_subst commonDenominator
ipra_subst clock
ipra_subst kernelPrecision
ipra_subst meshFactor
ipra_subst scaleFactor
ipra_subst sampleClock [two]

def precisionDenominator (R D : PTm n) : PTm n := succ (length R*two*D)

private theorem schedule_positive (p B H C J y h V R : PTm n) :
    Γ ⊢[PRAAx] le one (scaleFactor C p B H J y h V R) :=
  positive_product _ _ (refinement_positive _ _ _ _ _ _) (common_denominator_positive R)

/-- All live indices satisfy the same contour estimate. The coarse
certified edge gaps give both the strict inclusion and the refined gaps. -/
theorem scheduled_occurrences (y h B E H J S L U R z V : PTm n)
    (hy : Γ ⊢[PRAAx] le one y) (hh : Γ ⊢[PRAAx] le one h) (hB : Γ ⊢[PRAAx] le (y+h) (unit B))
    (hS : Γ ⊢[PRAAx] le one S) (hL : Γ ⊢[PRAAx] le L (two*S)) (hlo : Γ ⊢[PRAAx] le S (num 4*L))
    (hU : Γ ⊢[PRAAx] le U (S*H)) (hE : Γ ⊢[PRAAx] le one E) (hV : Γ ⊢[PRAAx] le one V)
    (can : Γ ⊢[PRAAx] canonicalCoefficients R)
    (hb : Γ ⊢[PRAAx] heightGuard R S zero U one E) (ht : Γ ⊢[PRAAx] heightGuard R S U zero one E)
    (hr : Γ ⊢[PRAAx] realGuard R J (two*S) S one E) (hl : Γ ⊢[PRAAx] realGuard R J L S one E) :
    let C := capOfRoots y h J S U R
    let p := kernelPrecision C y h E H V
    let A := scaleFactor C p B H J y h V R
    let K := sampleClock C p B H J y h V R S
    Γ ⊢[PRAAx] occurrenceTolerance K y h J S L U A H R (ap2 fullTurnName (clock C V) z) two V := by
  intro C p A K
  refine .allI (.impI ?_)
  let s (x : PTm n) := Syn.shift x
  let i : PTm (n+1) := var 0
  let Δ := lt i (length (s R)) :: Γ.map Fm.shift
  have live : Δ ⊢[PRAAx] lt i (length (s R)) := .hyp0
  have hSs : Δ ⊢[PRAAx] le one (s S) := (Order.shift_one_le hS).wk
  have hBs : Δ ⊢[PRAAx] le (s y+s h) (unit (s B)) := by simpa [s,Δ,Fm.shift,Syn.shift] using hB.shift.wk
  have hLs : Δ ⊢[PRAAx] le (s L) (two*s S) := by simpa [s,Δ,Fm.shift,Syn.shift] using hL.shift.wk
  have hlos : Δ ⊢[PRAAx] le (s S) (num 4*s L) := by simpa [s,Δ,Fm.shift,Syn.shift] using hlo.shift.wk
  have hUs : Δ ⊢[PRAAx] le (s U) (s S*s H) := by simpa [s,Δ,Fm.shift,Syn.shift] using hU.shift.wk
  have cans : Δ ⊢[PRAAx] canonicalCoefficients (s R) := by simpa [s,Δ,Fm.shift,Syn.shift] using can.shift.wk
  have bs : Δ ⊢[PRAAx] heightGuard (s R) (s S) zero (s U) one (s E) :=
    by simpa [s,Δ,Fm.shift,Syn.shift] using hb.shift.wk
  have ts : Δ ⊢[PRAAx] heightGuard (s R) (s S) (s U) zero one (s E) :=
    by simpa [s,Δ,Fm.shift,Syn.shift] using ht.shift.wk
  have rs : Δ ⊢[PRAAx] realGuard (s R) (s J) (two*s S) (s S) one (s E) :=
    by simpa [s,Δ,Fm.shift,Syn.shift] using hr.shift.wk
  have ls : Δ ⊢[PRAAx] realGuard (s R) (s J) (s L) (s S) one (s E) :=
    by simpa [s,Δ,Fm.shift,Syn.shift] using hl.shift.wk
  let C' := capOfRoots (s y) (s h) (s J) (s S) (s U) (s R)
  let p' := kernelPrecision C' (s y) (s h) (s E) (s H) (s V)
  let A' := scaleFactor C' p' (s B) (s H) (s J) (s y) (s h) (s V) (s R)
  have gs := refined_guards A' (s R) (s J) (s S) (s L) (s U) one (s E) bs ts rs ls
  have sr := strict_crossing_of_guards (s R) (s J) (s S) (s L) (s U) (s E) i hSs live bs ts rs ls
  have out := scheduled_column (s y) (s h) (s B) (s E) (s H) (s J) (s S) (s L) (s U) (s R) i (s z) (s V)
    (Order.shift_one_le hy).wk (Order.shift_one_le hh).wk hBs hSs hLs hlos hUs (Order.shift_one_le hE).wk
    (Order.shift_one_le hV).wk live (canonical_coefficient_at _ _ cans live) sr gs.andE₁ gs.andE₂.andE₁
    gs.andE₂.andE₂.andE₁ gs.andE₂.andE₂.andE₂
  let K' := sampleClock C' p' (s B) (s H) (s J) (s y) (s h) (s V) (s R) (s S)
  have eC : s C = C' := RetainedUniformRootPhaseCaps.subst_capOfRoots _ _ _ _ _ _ _
  have ep : s p = p' := by
    change Syn.subst _ (kernelPrecision C y h E H V) = p'
    rw [subst_kernelPrecision]
    change kernelPrecision (s C) (s y) (s h) (s E) (s H) (s V) = p'
    rw [eC]
  have eA : s A = A' := by
    change Syn.subst _ (scaleFactor C p B H J y h V R) = A'
    rw [subst_scaleFactor]
    change scaleFactor (s C) (s p) (s B) (s H) (s J) (s y) (s h) (s V) (s R) = A'
    rw [eC,ep]
  have eK : s K = K' := by
    change Syn.subst _ (sampleClock C p B H J y h V R S) = K'
    rw [subst_sampleClock]
    change sampleClock (s C) (s p) (s B) (s H) (s J) (s y) (s h) (s V) (s R) (s S) = K'
    rw [eC,ep]
  have ef : s (ap2 fullTurnName (clock C V) z) = ap2 fullTurnName (clock C' (s V)) (s z) := by
    change Syn.subst _ (ap2 fullTurnName (clock C V) z) = _
    rw [subst_ap2,subst_clock]
    exact congrArg (fun c => ap2 fullTurnName (clock c (s V)) (s z)) eC
  have eMul (x : PTm n) : s (A*x) = A'*s x := by
    change Syn.subst _ (A*x) = A'*s x
    rw [PTm.subst_mul]
    exact congrArg (fun a => a*s x) eA
  have eLen : s (length R) = length (s R) := LeanProofs.IPRA.Foundations.SequenceComposition.subst_length _ _
  have eTwo : s (two : PTm n) = two := by simp [s,Syn.shift,two]
  change (lt i (s (length R)) :: Γ.map Fm.shift) ⊢[PRAAx] distanceBounded
    (RetainedRegularContourColumns.weightedColumn (s K) (s y) (s h) (s J) (s (A*S)) (s (A*L)) (s (A*U)) (s H) (s R) i)
    (GaussianRationalHorner.qmul (RetainedRectangleResidueSampling.residueRow (s K) (s y) (s h) (s J)
      (s S) (s L) (s U) (entry (s R) i)) (s (ap2 fullTurnName (clock C V) z))) (s two) (s V)
  rw [eLen,eK,eMul,eMul,eMul,ef,eTwo]
  exact out

/-- For a successful retained split and the four coarse rational gap
certificates, the original sampled residual is within 1/D of zero
at a single primitive-recursive mesh and Machin precision. -/
theorem scheduled_residual (y h q ordinal J k H S L U E D z : PTm n)
    (hy : Γ ⊢[PRAAx] le one y) (hh : Γ ⊢[PRAAx] le one h)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hJ : Γ ⊢[PRAAx] le H (J+num 8)) (hk : Γ ⊢[PRAAx] le (num 550) k)
    (hS : Γ ⊢[PRAAx] le one S) (hL : Γ ⊢[PRAAx] le L (two*S)) (hlo : Γ ⊢[PRAAx] le S (num 4*L))
    (hU : Γ ⊢[PRAAx] le U (S*H)) (hE : Γ ⊢[PRAAx] le one E) (hD : Γ ⊢[PRAAx] le one D)
    (hs : let O := entry (block q) ordinal
      Γ ⊢[PRAAx] status (sndT O) q (fstT O) J k ≐ one) :
    let O := entry (block q) ordinal
    let R := roots (sndT O) q (fstT O) J k
    let B := binaryLength (y+h)
    let C := capOfRoots y h J S U R
    let V := precisionDenominator R D
    let p := kernelPrecision C y h E H V
    let A := scaleFactor C p B H J y h V R
    let K := sampleClock C p B H J y h V R S
    (Γ ⊢[PRAAx] heightGuard R S zero U one E) →
    (Γ ⊢[PRAAx] heightGuard R S U zero one E) →
    (Γ ⊢[PRAAx] realGuard R J (two*S) S one E) →
    (Γ ⊢[PRAAx] realGuard R J L S one E) →
    (Γ ⊢[PRAAx] distanceBounded (value (clock C V+num 3) K y h q ordinal J k H (A*S) (A*L) (A*U)) qzero one D) := by
  intro O R B C V p A K hb ht hr hl
  let S₁ := source (sndT O) q (fstT O) J (succ k)
  let B₁ := horizon q J (succ k)
  let τ := splitStage q J k
  have htag : Γ ⊢[PRAAx] GaussianTaylorSplitCore.status S₁ B₁ ≐ one :=
    (GaussianTaylorSplitCore.returned_status S₁ B₁ τ).eqSymm.eqTrans hs
  have can : Γ ⊢[PRAAx] canonicalCoefficients R := GaussianTaylorSplitCore.returned_roots_canonical S₁ B₁ τ htag
  have hB : Γ ⊢[PRAAx] le (y+h) (unit B) := (binary_length_correct _).andE₁
  have hV : Γ ⊢[PRAAx] le one V := Common.one_le_succ _
  have hA : Γ ⊢[PRAAx] le one A := schedule_positive p B H C J y h V R
  have hs' := positive_product _ _ hA hS
  have hu' : Γ ⊢[PRAAx] le (A*U) ((A*S)*H) :=
    le_congr (.eqRefl _) (mul_assoc A S H).eqSymm (mul_le_mul_left A hU)
  have g := refined_guards A R J S L U one E hb ht hr hl
  have roots := scheduled_occurrences y h B E H J S L U R z V hy hh hB hS hL hlo hU hE hV can hb ht hr hl
  have e := original_residual_of_occurrences (clock C V) z K y h q ordinal J k H S L U A one E two V
    hq ho hs' hJ hk hu' hA (le_refl one) hE hV hs g.andE₁ g.andE₂.andE₁ g.andE₂.andE₂.andE₂ roots
  exact distance_radius_mono _ qzero _ V one D hV hD
    (le_congr (.eqRefl _) (one_mul V).eqSymm (le_succ_self _)) e

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedScheduledContourResidual
