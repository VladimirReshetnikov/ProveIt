import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedScheduledOccurrenceContour
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.RetainedContourStrictCrossing
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Right.RetainedRightCrossingSeparation
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedRootSignedResidual

/-! # A computed tolerance for the original selected contour residual -/

set_option autoImplicit false
set_option maxHeartbeats 790000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedScheduledContourResidual

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianRationalHorner (qzero positive_product)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalDistanceOrder (distance_radius_mono)
open GaussianRationalSyntheticDivision (canonicalCoefficients canonical_coefficient_at)
open GaussianCoefficientNameBounds (unit)
open GaussianRootSchedule (binaryLength binary_length_correct)
open RetainedUniformRootPhaseCaps (capOfRoots)
open RetainedScheduledOccurrenceContour (kernelPrecision meshFactor scaleFactor sampleClock sampleClockAt
  scale_factor_positive scheduled_column_of_crossed_clearance_at subst_sampleClockAt)
open RetainedContourOccurrenceReserve (reserve)
open RetainedContourGuardScaling (refined_right_guard refined_side_guards)
open RetainedContourStrictCrossing (strict_crossing_of_right_ne right_ne_of_clearance)
open RetainedHorizontalContourClearance (heightGuard rootGapDenominator)
open RetainedVerticalContourClearance (realGuard real_guard_at realGapNumerator)
open RetainedInteriorCommonMesh (commonDenominator common_denominator_positive)
open RetainedRightCrossingSeparation (crossed_root_right_ne right_clearance_of_ne root_denominator_le_common)
open RetainedRectangleRootSelection (crossingBit)
open RetainedInteriorRootSquare (realPositive realNegative)
open RetainedRootSignedResidual (occurrenceTolerance original_residual_of_occurrences)
open RetainedRootPhaseSchedule (phaseBudget degree refinement refinement_positive clock)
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
ipra_subst sampleClock [two, subst_sampleClockAt, subst_meshFactor]

def precisionDenominator (R D : PTm n) : PTm n := succ (length R*two*D)

/-- The right clearance is only queried for a live crossed occurrence.
`T` is the mesh used for the literal sampling rows. -/
def crossedRightClearance (R J S L U T E : PTm n) : Fm PTm n :=
  let s := @Syn.shift PTm _ n
  let i : PTm (n+1) := var 0
  let r := entry (s R) i
  .all (lt i (length (s R)) ⟶ (crossingBit (s J) (s S) (s L) (s U) r ≐ one) ⟶
    le (one*rootGapDenominator (s T) r) (s E*realGapNumerator (s J) (two*s T) (s T) r))

private theorem crossed_clearance_of_real_guard (R J S L U T E : PTm n)
    (hr : Γ ⊢[PRAAx] realGuard R J (two*T) T one E) :
    Γ ⊢[PRAAx] crossedRightClearance R J S L U T E := by
  refine .allI (.impI (.impI ?_))
  let s (x : PTm n) := Syn.shift x
  let i : PTm (n+1) := var 0
  let r := entry (s R) i
  let Δ := (crossingBit (s J) (s S) (s L) (s U) r ≐ one) :: lt i (length (s R)) :: Γ.map Fm.shift
  have hg : Δ ⊢[PRAAx] realGuard (s R) (s J) (two*s T) (s T) one (s E) := by
    simpa [Δ,r,i,s,Fm.shift,Syn.shift] using hr.shift.wk.wk
  exact real_guard_at (s R) (s J) (two*s T) (s T) one (s E) i hg .hyp1

/-- Apply the contour estimate to every live occurrence at a paid mesh
and at the supplied row-weight and Machin clocks. -/
theorem scheduled_occurrences_of_crossed_clearance_at (y h B E H J S L U R z V F K t : PTm n)
    (hy : Γ ⊢[PRAAx] le one y) (hh : Γ ⊢[PRAAx] le one h) (hB : Γ ⊢[PRAAx] le (y+h) (unit B))
    (hS : Γ ⊢[PRAAx] le one S) (hL : Γ ⊢[PRAAx] le L (two*S)) (hlo : Γ ⊢[PRAAx] le S (num 4*L))
    (hU : Γ ⊢[PRAAx] le U (S*H)) (hE : Γ ⊢[PRAAx] le one E) (hV : Γ ⊢[PRAAx] le one V)
    (can : Γ ⊢[PRAAx] canonicalCoefficients R)
    (hb : Γ ⊢[PRAAx] heightGuard R S zero U one E) (ht : Γ ⊢[PRAAx] heightGuard R S U zero one E)
    (hl : Γ ⊢[PRAAx] realGuard R J L S one E) :
    let C := capOfRoots y h J S U R
    let p := kernelPrecision C y h E H V
    let A := F*commonDenominator R
    (Γ ⊢[PRAAx] le (meshFactor C p B H J y h V R) F) →
    (Γ ⊢[PRAAx] le (sampleClockAt C p B H J y h V R S F) K) →
    (Γ ⊢[PRAAx] le (clock C V) t) →
    (Γ ⊢[PRAAx] crossedRightClearance R J S L U (A*S) E) →
    (Γ ⊢[PRAAx] occurrenceTolerance K y h J S L U A H R (ap2 fullTurnName t z) two V) := by
  intro C p A hFpaid hK hClock hr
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
  have ls : Δ ⊢[PRAAx] realGuard (s R) (s J) (s L) (s S) one (s E) :=
    by simpa [s,Δ,Fm.shift,Syn.shift] using hl.shift.wk
  let C' := capOfRoots (s y) (s h) (s J) (s S) (s U) (s R)
  let p' := kernelPrecision C' (s y) (s h) (s E) (s H) (s V)
  let A' := s F*commonDenominator (s R)
  let r := entry (s R) i
  let hit := crossingBit (s J) (s S) (s L) (s U) r ≐ one
  let T := A'*s S
  have rs : Δ ⊢[PRAAx] hit ⟶ le (one*rootGapDenominator T r)
      (s E*realGapNumerator (s J) (two*T) T r) := by
    simpa only [crossedRightClearance, Δ, s, Syn.shift, i, r, hit, T, A, A',
      subst_commonDenominator, PTm.subst_mul] using Prf.impE hr.allOpen.wk live
  have hFs : Δ ⊢[PRAAx] le (meshFactor C' p' (s B) (s H) (s J) (s y) (s h) (s V) (s R)) (s F) := by
    simpa only [Δ, s, Syn.shift, C, C', p, p', RetainedUniformRootPhaseCaps.subst_capOfRoots,
      subst_kernelPrecision, subst_meshFactor] using (Order.shift_le hFpaid).wk (ψ := lt i (length (s R)))
  have hKs : Δ ⊢[PRAAx] le (sampleClockAt C' p' (s B) (s H) (s J) (s y) (s h) (s V) (s R) (s S) (s F)) (s K) := by
    simpa only [Δ, s, Syn.shift, C, C', p, p', RetainedUniformRootPhaseCaps.subst_capOfRoots,
      subst_kernelPrecision, subst_sampleClockAt] using (Order.shift_le hK).wk (ψ := lt i (length (s R)))
  have hts : Δ ⊢[PRAAx] le (clock C' (s V)) (s t) := by
    simpa only [Δ, s, Syn.shift, C, C', RetainedUniformRootPhaseCaps.subst_capOfRoots, subst_clock]
      using (Order.shift_le hClock).wk (ψ := lt i (length (s R)))
  have hFp : Δ ⊢[PRAAx] le one (s F) := le_trans (refinement_positive _ _ _ _ _ _) hFs
  have hT : Δ ⊢[PRAAx] le one T :=
    positive_product _ _ (positive_product _ _ hFp (common_denominator_positive (s R))) hSs
  have right : Δ ⊢[PRAAx] hit ⟶ neg (realPositive (s J) r ≐ two*GaussianRationalL1.rawDen r+realNegative r) :=
    .impI (right_ne_of_clearance (s J) T (s E) r hT.wk (Prf.impE rs.wk .hyp0))
  have gs := refined_side_guards A' (s R) (s J) (s S) (s L) (s U) one (s E) bs ts ls
  have sr := strict_crossing_of_right_ne (s R) (s J) (s S) (s L) (s U) (s E) i hSs live bs ts right ls
  have out := scheduled_column_of_crossed_clearance_at (s y) (s h) (s B) (s E) (s H) (s J) (s S) (s L) (s U)
    (s R) i (s z) (s V) (s F) (s K) (s t)
    (Order.shift_one_le hy).wk (Order.shift_one_le hh).wk hBs hSs hLs hlos hUs (Order.shift_one_le hE).wk
    (Order.shift_one_le hV).wk live (canonical_coefficient_at _ _ cans live) sr hFs hKs hts gs.andE₁ gs.andE₂.andE₁
    rs gs.andE₂.andE₂
  change (lt i (s (length R)) :: Γ.map Fm.shift) ⊢[PRAAx] distanceBounded
    (RetainedRegularContourColumns.weightedColumn (s K) (s y) (s h) (s J) (s (A*S)) (s (A*L)) (s (A*U)) (s H) (s R) i)
    (GaussianRationalHorner.qmul (RetainedRectangleResidueSampling.residueRow (s K) (s y) (s h) (s J)
      (s S) (s L) (s U) (entry (s R) i)) (s (ap2 fullTurnName t z))) (s two) (s V)
  simpa only [s, Syn.shift, A, A', subst_commonDenominator, subst_ap2, PTm.subst_mul,
    LeanProofs.IPRA.Foundations.SequenceComposition.subst_length, two, ConciseIPRA.PTm.subst_succ,
    ConciseIPRA.PTm.subst_zero] using out

/-- All live indices satisfy the same contour estimate. The sampled right clearance is only used for occurrences that cross the coarse rectangle. -/
theorem scheduled_occurrences_of_crossed_clearance (y h B E H J S L U R z V : PTm n)
    (hy : Γ ⊢[PRAAx] le one y) (hh : Γ ⊢[PRAAx] le one h) (hB : Γ ⊢[PRAAx] le (y+h) (unit B))
    (hS : Γ ⊢[PRAAx] le one S) (hL : Γ ⊢[PRAAx] le L (two*S)) (hlo : Γ ⊢[PRAAx] le S (num 4*L))
    (hU : Γ ⊢[PRAAx] le U (S*H)) (hE : Γ ⊢[PRAAx] le one E) (hV : Γ ⊢[PRAAx] le one V)
    (can : Γ ⊢[PRAAx] canonicalCoefficients R)
    (hb : Γ ⊢[PRAAx] heightGuard R S zero U one E) (ht : Γ ⊢[PRAAx] heightGuard R S U zero one E)
    (hl : Γ ⊢[PRAAx] realGuard R J L S one E) :
    let C := capOfRoots y h J S U R
    let p := kernelPrecision C y h E H V
    let A := scaleFactor C p B H J y h V R
    let K := sampleClock C p B H J y h V R S
    (Γ ⊢[PRAAx] crossedRightClearance R J S L U (A*S) E) →
    (Γ ⊢[PRAAx] occurrenceTolerance K y h J S L U A H R (ap2 fullTurnName (clock C V) z) two V) := by
  intro C p A K hr
  exact scheduled_occurrences_of_crossed_clearance_at y h B E H J S L U R z V
    (meshFactor C p B H J y h V R) K (clock C V) hy hh hB hS hL hlo hU hE hV can hb ht hl
    (le_refl _) (le_refl _) (le_refl _) hr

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
  have right := refined_right_guard A R J S one E hr
  exact scheduled_occurrences_of_crossed_clearance y h B E H J S L U R z V hy hh hB hS hL hlo hU hE hV
    can hb ht hl (crossed_clearance_of_real_guard R J S L U (A*S) E right)

private theorem selected_roots_canonical (q J k O : PTm n)
    (hs : Γ ⊢[PRAAx] status (sndT O) q (fstT O) J k ≐ one) :
    Γ ⊢[PRAAx] canonicalCoefficients (roots (sndT O) q (fstT O) J k) := by
  let S := source (sndT O) q (fstT O) J (succ k)
  let B := horizon q J (succ k)
  let t := splitStage q J k
  exact GaussianTaylorSplitCore.returned_roots_canonical S B t
    ((GaussianTaylorSplitCore.returned_status S B t).eqSymm.eqTrans hs)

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
  have can : Γ ⊢[PRAAx] canonicalCoefficients R := selected_roots_canonical q J k O hs
  have hB : Γ ⊢[PRAAx] le (y+h) (unit B) := (binary_length_correct _).andE₁
  have hV : Γ ⊢[PRAAx] le one V := Common.one_le_succ _
  have hA : Γ ⊢[PRAAx] le one A := scale_factor_positive C p B H J y h V R
  have hs' := positive_product _ _ hA hS
  have hu' : Γ ⊢[PRAAx] le (A*U) ((A*S)*H) :=
    le_congr (.eqRefl _) (mul_assoc A S H).eqSymm (mul_le_mul_left A hU)
  have sides := refined_side_guards A R J S L U one E hb ht hl
  have roots := scheduled_occurrences y h B E H J S L U R z V hy hh hB hS hL hlo hU hE hV can hb ht hr hl
  have e := original_residual_of_occurrences (clock C V) z K y h q ordinal J k H S L U A one E two V
    hq ho hs' hJ hk hu' hA (le_refl one) hE hV hs sides.andE₁ sides.andE₂.andE₁ sides.andE₂.andE₂ roots
  exact distance_radius_mono _ qzero _ V one D hV hD
    (le_congr (.eqRefl _) (one_mul V).eqSymm (le_succ_self _)) e

private theorem clearance_guard_widen {P : Fm PTm (n+1)} {den gap : PTm (n+1)} {E W : PTm n}
    (h : Γ ⊢[PRAAx] Fm.all (P ⟶ le den (Syn.shift E*gap)))
    (leEW : Γ ⊢[PRAAx] le E W) :
    Γ ⊢[PRAAx] Fm.all (P ⟶ le den (Syn.shift W*gap)) := by
  refine .allI (.impI ?_)
  have grow : P :: Γ.map Fm.shift ⊢[PRAAx] le (Syn.shift E) (Syn.shift W) := by
    simpa only [Fm.shift, subst_le, Syn.shift] using leEW.shift.wk
  exact le_trans (.impE h.allOpen.wk .hyp0) (mul_le_mul_right gap grow)

theorem height_guard_widen (R S a b E W : PTm n)
    (h : Γ ⊢[PRAAx] heightGuard R S a b one E) (leEW : Γ ⊢[PRAAx] le E W) :
    Γ ⊢[PRAAx] heightGuard R S a b one W :=
  clearance_guard_widen h leEW

theorem real_guard_widen (R J x S E W : PTm n)
    (h : Γ ⊢[PRAAx] realGuard R J x S one E) (leEW : Γ ⊢[PRAAx] le E W) :
    Γ ⊢[PRAAx] realGuard R J x S one W :=
  clearance_guard_widen h leEW

private theorem crossed_clearance_from_split (q ordinal J k S L U H T E : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hJ : Γ ⊢[PRAAx] le H (J+num 8)) (hk : Γ ⊢[PRAAx] le (num 550) k)
    (hS : Γ ⊢[PRAAx] le one S) (hU : Γ ⊢[PRAAx] le U (S*H))
    (hs : let O := entry (block q) ordinal
      Γ ⊢[PRAAx] status (sndT O) q (fstT O) J k ≐ one) :
    let O := entry (block q) ordinal
    let R := roots (sndT O) q (fstT O) J k
    (Γ ⊢[PRAAx] canonicalCoefficients R) →
    (Γ ⊢[PRAAx] crossedRightClearance R J S L U T (E+commonDenominator R)) := by
  intro O R can
  refine .allI (.impI (.impI ?_))
  let s (x : PTm n) := Syn.shift x
  let i : PTm (n+1) := var 0
  let r := entry (s R) i
  let Δ := (crossingBit (s J) (s S) (s L) (s U) r ≐ one) :: lt i (length (s R)) :: Γ.map Fm.shift
  let Os := entry (block (s q)) (s ordinal)
  let Rs := roots (sndT Os) (s q) (fstT Os) (s J) (s k)
  have eR : s R = Rs := by
    simp only [s,R,O,Os,Rs,Syn.shift,NonprincipalExponentTaylorSplit.subst_roots,
      GeneratedExponentTables.subst_block,subst_fstT,subst_sndT,subst_entry]
  have hos : Δ ⊢[PRAAx] lt (s ordinal) (count (s q)) := by
    simpa only [s,Syn.shift,Fm.shift,subst_lt,GeneratedExponentTables.subst_count] using ho.shift.wk.wk
  have hJs : Δ ⊢[PRAAx] le (s H) (s J+num 8) := by
    simpa only [s,Syn.shift,Fm.shift,subst_le,PTm.subst_add,PTm.subst_num] using hJ.shift.wk.wk
  have hks : Δ ⊢[PRAAx] le (num 550) (s k) := by
    simpa only [s,Syn.shift,Fm.shift,subst_le,PTm.subst_num] using hk.shift.wk.wk
  have hUs : Δ ⊢[PRAAx] le (s U) (s S*s H) := by
    simpa only [s,Syn.shift,Fm.shift,subst_le,PTm.subst_mul] using hU.shift.wk.wk
  have hss : Δ ⊢[PRAAx] status (sndT Os) (s q) (fstT Os) (s J) (s k) ≐ one := by
    simpa only [O,Os,s,Syn.shift,Fm.shift,Fm.subst_eq,NonprincipalExponentTaylorSplit.subst_status,
      GeneratedExponentTables.subst_block,subst_fstT,subst_sndT,subst_entry,one,ConciseIPRA.PTm.subst_succ,
      ConciseIPRA.PTm.subst_zero] using hs.shift.wk.wk
  have cans : Δ ⊢[PRAAx] canonicalCoefficients (s R) :=
    by simpa [s,Δ,Fm.shift,Syn.shift] using can.shift.wk.wk
  have live : Δ ⊢[PRAAx] lt i (length (s R)) := .hyp1
  have hit : Δ ⊢[PRAAx] crossingBit (s J) (s S) (s L) (s U) r ≐ one := .hyp0
  have canr := canonical_coefficient_at (s R) i cans live
  have right := crossed_root_right_ne (s q) (s ordinal) (s J) (s k) (s S) (s L) (s U) (s H) i
    (Order.shift_one_le hq).wk.wk hos hJs hks (Order.shift_one_le hS).wk.wk hUs hss
    (by
      change Δ ⊢[PRAAx] lt i (length Rs)
      rw [← eR]
      exact live)
    (by
      change Δ ⊢[PRAAx] GaussianRationalHorner.canonical (entry Rs i)
      rw [← eR]
      exact canr)
    (by
      change Δ ⊢[PRAAx] crossingBit (s J) (s S) (s L) (s U) (entry Rs i) ≐ one
      rw [← eR]
      exact hit)
  change Δ ⊢[PRAAx] neg (realPositive (s J) (entry Rs i) ≐
    two*GaussianRationalL1.rawDen (entry Rs i)+realNegative (entry Rs i)) at right
  rw [← eR] at right
  have paid := le_trans (root_denominator_le_common (s R) i live) (le_add_left (commonDenominator (s R)) (s E))
  have gap := right_clearance_of_ne (s J) (s T) (s E+commonDenominator (s R)) r paid right
  simpa only [crossedRightClearance,Δ,s,Syn.shift,i,r,PTm.subst_add,subst_commonDenominator] using gap

/-- The original residual satisfies its tolerance on any paid common mesh
and at the chosen clocks. The retained split pays the right clearance. -/
theorem scheduled_residual_of_three_guards_at (y h q ordinal J k H S L U E D z F K t : PTm n)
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
    let W := E+commonDenominator R
    let p := kernelPrecision C y h W H V
    let A := F*commonDenominator R
    (Γ ⊢[PRAAx] le (meshFactor C p B H J y h V R) F) →
    (Γ ⊢[PRAAx] le (sampleClockAt C p B H J y h V R S F) K) →
    (Γ ⊢[PRAAx] le (clock C V) t) →
    (Γ ⊢[PRAAx] heightGuard R S zero U one E) →
    (Γ ⊢[PRAAx] heightGuard R S U zero one E) →
    (Γ ⊢[PRAAx] realGuard R J L S one E) →
    (Γ ⊢[PRAAx] distanceBounded (value (t+num 3) K y h q ordinal J k H (A*S) (A*L) (A*U)) qzero one D) := by
  intro O R B C V W p A hFpaid hK htClock hb ht hl
  have can : Γ ⊢[PRAAx] canonicalCoefficients R := selected_roots_canonical q J k O hs
  have hB : Γ ⊢[PRAAx] le (y+h) (unit B) := (binary_length_correct _).andE₁
  have hV : Γ ⊢[PRAAx] le one V := Common.one_le_succ _
  have hF : Γ ⊢[PRAAx] le one F := le_trans (refinement_positive _ _ _ _ _ _) hFpaid
  have hA : Γ ⊢[PRAAx] le one A := positive_product _ _ hF (common_denominator_positive R)
  have hs' := positive_product _ _ hA hS
  have hu' : Γ ⊢[PRAAx] le (A*U) ((A*S)*H) :=
    le_congr (.eqRefl _) (mul_assoc A S H).eqSymm (mul_le_mul_left A hU)
  have grow : Γ ⊢[PRAAx] le E W := le_add_right _ _
  have hW := le_trans hE grow
  have bw := height_guard_widen R S zero U E W hb grow
  have tw := height_guard_widen R S U zero E W ht grow
  have lw := real_guard_widen R J L S E W hl grow
  have g := refined_side_guards A R J S L U one W bw tw lw
  have rw := crossed_clearance_from_split q ordinal J k S L U H (A*S) E hq ho hJ hk hS hU hs can
  have roots := scheduled_occurrences_of_crossed_clearance_at y h B W H J S L U R z V F K t
    hy hh hB hS hL hlo hU hW hV can bw tw lw hFpaid hK htClock rw
  have e := original_residual_of_occurrences t z K y h q ordinal J k H S L U A one W two V
    hq ho hs' hJ hk hu' hA (le_refl one) hW hV hs g.andE₁ g.andE₂.andE₁ g.andE₂.andE₂ roots
  exact distance_radius_mono _ qzero _ V one D hV hD
    (le_congr (.eqRefl _) (one_mul V).eqSymm (le_succ_self _)) e

/-- Three original side clearances suffice. The right clearance of each crossed
root follows from the split, and the common denominator pays for it. -/
theorem scheduled_residual_of_three_guards (y h q ordinal J k H S L U E D z : PTm n)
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
    let W := E+commonDenominator R
    let p := kernelPrecision C y h W H V
    let A := scaleFactor C p B H J y h V R
    let K := sampleClock C p B H J y h V R S
    (Γ ⊢[PRAAx] heightGuard R S zero U one E) →
    (Γ ⊢[PRAAx] heightGuard R S U zero one E) →
    (Γ ⊢[PRAAx] realGuard R J L S one E) →
    (Γ ⊢[PRAAx] distanceBounded (value (clock C V+num 3) K y h q ordinal J k H (A*S) (A*L) (A*U)) qzero one D) := by
  intro O R B C V W p A K hb ht hl
  exact scheduled_residual_of_three_guards_at y h q ordinal J k H S L U E D z
    (meshFactor C p B H J y h V R) K (clock C V) hy hh hq ho hJ hk hS hL hlo hU hE hD hs
    (le_refl _) (le_refl _) (le_refl _) hb ht hl

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedScheduledContourResidual
