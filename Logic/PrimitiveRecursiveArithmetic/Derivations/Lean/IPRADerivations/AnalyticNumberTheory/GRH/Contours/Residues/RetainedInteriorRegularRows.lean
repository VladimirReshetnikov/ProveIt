import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedRegularSubstitution
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.RetainedVerticalContourClearance

/-! # Build the regular-column row proofs from the four cleared margins -/

set_option autoImplicit false
set_option maxHeartbeats 625000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedInteriorRegularRows

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Probability.Variance (ad)
open GaussianRationalHorner (qmul canonical)
open GaussianRationalMetric (qsub distanceBounded)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianCoefficientNameBounds (unit)
open GaussianRationalL1 (rawDen)
open RetainedInteriorRootSquare (strictInterior)
open RetainedHorizontalContourGeometry (centered point rowCount)
open RetainedHorizontalContourClearance (heightGuard height_guard_at factor_lower rootGapDenominator)
open RetainedVerticalContourClearance (realGuard real_guard_at factor_real_lower realGapNumerator)
open RetainedInteriorRegularCells (storedRegular left_cell)
open RetainedInteriorHorizontalRegularCells (horizontal_cell top_physical_corner)
open RetainedInteriorRightRegularCells (right_cell)
open RetainedContourPoleDecomposition (regular_at)
open RetainedRegularColumnTolerance (bottomRows topRows leftRows rightRows)
open RetainedInteriorWeightedPole (horizontalStep)
open RetainedRightContourRootSum (contourStep)
open RetainedRightContourPrecision (windowQueries)
open RetainedRegularContourColumns (windowWeights)
open RetainedRectangleResidueSampling (rootKernel)
open RetainedKernelNumeratorPolynomial (requiredClock)
open RetainedRightContourKernelError (phaseBudget)
open RetainedRectangleSubdivision (segment_at)
open RetainedPolynomialContourCells (horizontalF verticalF data)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The shared coordinates, reciprocal clearance, and sample clocks
used by all four interior regular arrays. -/
structure Inputs (Γ : List (Fm PTm n)) (p K B y h J S₀ L₀ U₀ H R i S L U G E : PTm n) : Prop where
  hy : Γ ⊢[PRAAx] le one y
  hh : Γ ⊢[PRAAx] le one h
  hB : Γ ⊢[PRAAx] le (y+h) (unit B)
  base_positive : Γ ⊢[PRAAx] le one S₀
  base_left : Γ ⊢[PRAAx] le S₀ (num 4*L₀)
  base_height : Γ ⊢[PRAAx] le U₀ (S₀*H)
  inside : Γ ⊢[PRAAx] strictInterior J S₀ L₀ U₀ (entry R i)
  root_canonical : Γ ⊢[PRAAx] canonical (entry R i)
  root_clock : Γ ⊢[PRAAx] le (requiredClock p B (H+two) (rawDen (entry R i))) K
  mesh_positive : Γ ⊢[PRAAx] le one S
  mesh_left : Γ ⊢[PRAAx] le S (num 4*L)
  mesh_width : Γ ⊢[PRAAx] le L (two*S)
  mesh_height : Γ ⊢[PRAAx] le U (S*H)
  mesh_clock : Γ ⊢[PRAAx] le (requiredClock p B (H+two) S) K
  numerator_positive : Γ ⊢[PRAAx] le one G
  denominator_positive : Γ ⊢[PRAAx] le one E

private theorem Inputs.shift_row (p K B y h J S₀ L₀ U₀ H R i S L U G E : PTm n)
    (g : Inputs Γ p K B y h J S₀ L₀ U₀ H R i S L U G E) (A : Fm PTm (n+1)) :
    let s := @Syn.shift PTm _ n
    Inputs (A :: Γ.map Fm.shift) (s p) (s K) (s B) (s y) (s h) (s J) (s S₀) (s L₀)
      (s U₀) (s H) (s R) (s i) (s S) (s L) (s U) (s G) (s E) := by
  exact ⟨(Order.shift_one_le g.hy).wk,(Order.shift_one_le g.hh).wk,
    by simpa [Fm.shift,Syn.shift] using g.hB.shift.wk,
    (Order.shift_one_le g.base_positive).wk,
    by simpa [Fm.shift,Syn.shift] using g.base_left.shift.wk,
    by simpa [Fm.shift,Syn.shift] using g.base_height.shift.wk,
    by simpa [Fm.shift,Syn.shift] using g.inside.shift.wk,
    by simpa [Fm.shift,Syn.shift] using g.root_canonical.shift.wk,
    by simpa [Fm.shift,Syn.shift] using g.root_clock.shift.wk,
    (Order.shift_one_le g.mesh_positive).wk,
    by simpa [Fm.shift,Syn.shift] using g.mesh_left.shift.wk,
    by simpa [Fm.shift,Syn.shift] using g.mesh_width.shift.wk,
    by simpa [Fm.shift,Syn.shift] using g.mesh_height.shift.wk,
    by simpa [Fm.shift,Syn.shift] using g.mesh_clock.shift.wk,
    (Order.shift_one_le g.numerator_positive).wk,(Order.shift_one_le g.denominator_positive).wk⟩

def cost (y h E : PTm n) : PTm n := num 166*E*phaseBudget y h
def denominator (p S G : PTm n) : PTm n := S*(G*unit p)

ipra_subst cost
ipra_subst denominator

theorem left_range (p K B y h J S₀ L₀ U₀ H R i S L U G E : PTm n)
    (g : Inputs Γ p K B y h J S₀ L₀ U₀ H R i S L U G E)
    (live : Γ ⊢[PRAAx] lt i (LeanProofs.IPRA.Foundations.SequenceComposition.length R))
    (clear : Γ ⊢[PRAAx] realGuard R J L S G E) :
    Γ ⊢[PRAAx] leftRows K y h J S L U R i (storedRegular p B H y h J (entry R i)) (cost y h E) (denominator p S G) := by
  refine .allI (.impI ?_)
  let s (x : PTm n) := Syn.shift x
  let j : PTm (n+1) := var 0
  let A := lt j (two*s U)
  let Δ := A :: Γ.map Fm.shift
  let r := entry (s R) (s i)
  let C := storedRegular (s p) (s B) (s H) (s y) (s h) (s J) r
  let V := RetainedLeftContourFold.queryRows (s J) (s S) (s L) (s U)
  let W := RetainedLeftContourFold.weightRows (s K) (s y) (s h) (s S) (s L) (s U)
  let c := qmul (contourStep (s S)) (rootKernel (s K) (s y) (s h) (s J) r)
  have u := g.shift_row p K B y h J S₀ L₀ U₀ H R i S L U G E A
  have gc : Δ ⊢[PRAAx] realGuard (s R) (s J) (s L) (s S) (s G) (s E) :=
    by simpa [s,A,Δ,Fm.shift,Syn.shift] using clear.shift.wk
  have li : Δ ⊢[PRAAx] lt (s i) (LeanProofs.IPRA.Foundations.SequenceComposition.length (s R)) :=
    by simpa [s,A,Δ,Fm.shift,Syn.shift] using live.shift.wk
  have gap := factor_real_lower (s J) (s L) (s S) j (s U) r (s G) (s E) u.mesh_positive u.denominator_positive
    (real_guard_at _ _ _ _ _ _ _ gc li)
  have row := left_cell (s p) (s K) (s B) (s y) (s h) (s J) (s S₀) (s L₀) (s U₀) (s H)
    (s R) (s i) (s S) (s L) (s U) j (s G) (s E) u.hy u.hh u.hB u.base_positive u.base_left u.base_height
    u.inside u.root_canonical u.root_clock u.mesh_positive u.mesh_left u.mesh_width u.mesh_height
    (Prf.hyp0 : Δ ⊢[PRAAx] A) u.mesh_clock u.numerator_positive u.denominator_positive gap
  have e := (segment_at (Γ := Δ) verticalF zero (s L) (data C (s S) (s U)) j).eqTrans
    (congrAp3 verticalF (zero_add j) (.eqRefl _) (.eqRefl _))
  simpa [s,j,A,Δ,r,C,V,W,c,two,cost,denominator,Syn.shift] using
    distance_congr (regular_at (s R) V W (s i) c j).eqSymm e.eqSymm (.eqRefl _) (.eqRefl _) row

theorem right_range_of_local_clearance (p K B y h J S₀ L₀ U₀ H R i S L U Hg G E : PTm n)
    (g : Inputs Γ p K B y h J S₀ L₀ U₀ H R i S L U G E)
    (window : Γ ⊢[PRAAx] le U (S*Hg))
    (clear : Γ ⊢[PRAAx] le (G*rootGapDenominator S (entry R i))
      (E*realGapNumerator J (two*S) S (entry R i))) :
    Γ ⊢[PRAAx] rightRows K y h J S L U Hg R i (storedRegular p B H y h J (entry R i)) (cost y h E) (denominator p S G) := by
  refine .allI (.impI ?_)
  let s (x : PTm n) := Syn.shift x
  let j : PTm (n+1) := var 0
  let A := lt j (two*s U)
  let Δ := A :: Γ.map Fm.shift
  let r := entry (s R) (s i)
  let C := storedRegular (s p) (s B) (s H) (s y) (s h) (s J) r
  let V := windowQueries (s J) (s S) (s Hg) (s U)
  let W := windowWeights (s K) (s y) (s h) (s S) (s Hg) (s U)
  let c := qmul (contourStep (s S)) (rootKernel (s K) (s y) (s h) (s J) r)
  have u := g.shift_row p K B y h J S₀ L₀ U₀ H R i S L U G E A
  have gc : Δ ⊢[PRAAx] le (s G*rootGapDenominator (s S) r)
      (s E*realGapNumerator (s J) (two*s S) (s S) r) :=
    by simpa [s,A,Δ,r,Fm.shift,Syn.shift] using clear.shift.wk
  have wh : Δ ⊢[PRAAx] le (s U) (s S*s Hg) :=
    by simpa [s,A,Δ,Fm.shift,Syn.shift] using window.shift.wk
  have gap := factor_real_lower (s J) (two*s S) (s S) j (s U) r (s G) (s E) u.mesh_positive u.denominator_positive
    gc
  have row := right_cell (s p) (s K) (s B) (s y) (s h) (s J) (s S₀) (s L₀) (s U₀) (s H)
    (s R) (s i) (s S) (s U) (s Hg) j (s G) (s E) u.hy u.hh u.hB u.base_positive u.base_left u.base_height
    u.inside u.root_canonical u.root_clock u.mesh_positive u.mesh_height wh
    (Prf.hyp0 : Δ ⊢[PRAAx] A) u.mesh_clock u.numerator_positive u.denominator_positive gap
  let x := s L+rowCount (s S) (s L)
  have e := (segment_at (Γ := Δ) verticalF zero x (data C (s S) (s U)) j).eqTrans
    (congrAp3 verticalF (zero_add j) (eq_add_of_le u.mesh_width).eqSymm (.eqRefl _))
  simpa [s,j,A,Δ,r,C,V,W,c,x,two,cost,denominator,horizontalStep,one,Syn.shift] using
    distance_congr (regular_at (s R) V W (s i) c j).eqSymm e.eqSymm (.eqRefl _) (.eqRefl _) row

theorem right_range (p K B y h J S₀ L₀ U₀ H R i S L U Hg G E : PTm n)
    (g : Inputs Γ p K B y h J S₀ L₀ U₀ H R i S L U G E)
    (live : Γ ⊢[PRAAx] lt i (LeanProofs.IPRA.Foundations.SequenceComposition.length R))
    (window : Γ ⊢[PRAAx] le U (S*Hg))
    (clear : Γ ⊢[PRAAx] realGuard R J (two*S) S G E) :
    Γ ⊢[PRAAx] rightRows K y h J S L U Hg R i (storedRegular p B H y h J (entry R i)) (cost y h E) (denominator p S G) :=
  right_range_of_local_clearance p K B y h J S₀ L₀ U₀ H R i S L U Hg G E g window
    (real_guard_at R J (two*S) S G E i clear live)

private def positiveHeight (top : Bool) (U : PTm n) : PTm n := if top then U else zero
private def negativeHeight (top : Bool) (U : PTm n) : PTm n := if top then zero else U
private def level (top : Bool) (U : PTm n) : PTm n := if top then zero+two*U else zero

@[simp] private theorem subst_positiveHeight {m : ℕ} (σ : Fin n → PTm m) (top : Bool) (U : PTm n) :
    Syn.subst σ (positiveHeight top U) = positiveHeight top (Syn.subst σ U) := by cases top <;> simp [positiveHeight]
@[simp] private theorem subst_negativeHeight {m : ℕ} (σ : Fin n → PTm m) (top : Bool) (U : PTm n) :
    Syn.subst σ (negativeHeight top U) = negativeHeight top (Syn.subst σ U) := by cases top <;> simp [negativeHeight]
@[simp] private theorem subst_level {m : ℕ} (σ : Fin n → PTm m) (top : Bool) (U : PTm n) :
    Syn.subst σ (level top U) = level top (Syn.subst σ U) := by cases top <;> simp [level,two]

private theorem abs_height (top : Bool) (U : PTm n) :
    Γ ⊢[PRAAx] le (ad (negativeHeight top U) (positiveHeight top U)) U := by
  cases top
  · exact LeanProofs.IPRA.Probability.MedianWeighted.ad_le_of (le_add_left U zero) (zero_le _)
  · exact LeanProofs.IPRA.Probability.MedianWeighted.ad_le_of (zero_le _) (le_add_left U zero)

private theorem point_at_level (top : Bool) (J x S U : PTm n) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] point x S (positiveHeight top U) (negativeHeight top U) ≐ point x S (level top U) U := by
  cases top
  · exact .eqRefl _
  · exact (top_physical_corner J x S U hS).eqTrans (by
      change Γ ⊢[PRAAx] point x S (two*U) U ≐ point x S (zero+two*U) U
      ipra_congr (point (var 0) (var 1) (var 2) (var 3) : PTm 4)
        with [.eqRefl x,.eqRefl S,(zero_add (two*U)).eqSymm,.eqRefl U])

private def horizontalRows (top : Bool) (K y h J S L U R i C A D : PTm n) : Fm PTm n :=
  let a := positiveHeight top U
  let b := negativeHeight top U
  let V := RetainedHorizontalContourFold.queryRows J S L a b
  let W := RetainedHorizontalContourFold.weightRows K y h S L a b
  let c := qmul (horizontalStep S) (rootKernel K y h J (entry R i))
  GaussianRationalRiemannRefinement.termsDistance RetainedContourPoleDecomposition.regularBody
    (RetainedRectangleSubdivision.segmentBody horizontalF) (rowCount S L) (RetainedContourPoleDecomposition.splitData R V W i c)
    (RetainedRectangleSubdivision.segmentData L (level top U) (data C S U)) A D

private theorem horizontal_range (top : Bool) (p K B y h J S₀ L₀ U₀ H R i S L U G E : PTm n)
    (g : Inputs Γ p K B y h J S₀ L₀ U₀ H R i S L U G E)
    (live : Γ ⊢[PRAAx] lt i (LeanProofs.IPRA.Foundations.SequenceComposition.length R))
    (clear : Γ ⊢[PRAAx] heightGuard R S (positiveHeight top U) (negativeHeight top U) G E) :
    Γ ⊢[PRAAx] horizontalRows top K y h J S L U R i (storedRegular p B H y h J (entry R i)) (cost y h E) (denominator p S G) := by
  refine .allI (.impI ?_)
  let s (x : PTm n) := Syn.shift x
  let j : PTm (n+1) := var 0
  let A := lt j (rowCount (s S) (s L))
  let Δ := A :: Γ.map Fm.shift
  let r := entry (s R) (s i)
  let C := storedRegular (s p) (s B) (s H) (s y) (s h) (s J) r
  let a := positiveHeight top (s U)
  let b := negativeHeight top (s U)
  let v := level top (s U)
  let V := RetainedHorizontalContourFold.queryRows (s J) (s S) (s L) a b
  let W := RetainedHorizontalContourFold.weightRows (s K) (s y) (s h) (s S) (s L) a b
  let c := qmul (horizontalStep (s S)) (rootKernel (s K) (s y) (s h) (s J) r)
  let x := s L+j
  have u := g.shift_row p K B y h J S₀ L₀ U₀ H R i S L U G E A
  have gc : Δ ⊢[PRAAx] heightGuard (s R) (s S) a b (s G) (s E) :=
    by simpa [s,A,Δ,a,b,Fm.shift,Syn.shift] using clear.shift.wk
  have li : Δ ⊢[PRAAx] lt (s i) (LeanProofs.IPRA.Foundations.SequenceComposition.length (s R)) :=
    by simpa [s,A,Δ,Fm.shift,Syn.shift] using live.shift.wk
  have gap := factor_lower (s J) x (s S) a b r (s G) (s E) u.mesh_positive u.denominator_positive
    (height_guard_at _ _ _ _ _ _ _ gc li)
  have height : Δ ⊢[PRAAx] le (ad b a) (s S*s H) := le_trans (abs_height top (s U)) u.mesh_height
  have row := horizontal_cell (s p) (s K) (s B) (s y) (s h) (s J) (s S₀) (s L₀) (s U₀) (s H)
    (s R) (s i) (s S) (s L) (s U) a b v j (s G) (s E) u.hy u.hh u.hB u.base_positive u.base_left u.base_height
    u.inside u.root_canonical u.root_clock u.mesh_positive u.mesh_left u.mesh_width height
    (Prf.hyp0 : Δ ⊢[PRAAx] A) u.mesh_clock u.numerator_positive u.denominator_positive gap
    (point_at_level top (s J) x (s S) (s U) u.mesh_positive)
  have e := segment_at (Γ := Δ) horizontalF (s L) v (data C (s S) (s U)) j
  simpa [s,j,A,Δ,r,C,a,b,v,V,W,c,x,two,cost,denominator,horizontalStep,one,Syn.shift] using
    distance_congr (regular_at (s R) V W (s i) c j).eqSymm e.eqSymm (.eqRefl _) (.eqRefl _) row

theorem bottom_range (p K B y h J S₀ L₀ U₀ H R i S L U G E : PTm n)
    (g : Inputs Γ p K B y h J S₀ L₀ U₀ H R i S L U G E)
    (live : Γ ⊢[PRAAx] lt i (LeanProofs.IPRA.Foundations.SequenceComposition.length R))
    (clear : Γ ⊢[PRAAx] heightGuard R S zero U G E) :
    Γ ⊢[PRAAx] bottomRows K y h J S L U R i (storedRegular p B H y h J (entry R i)) (cost y h E) (denominator p S G) :=
  horizontal_range false p K B y h J S₀ L₀ U₀ H R i S L U G E g live clear

theorem top_range (p K B y h J S₀ L₀ U₀ H R i S L U G E : PTm n)
    (g : Inputs Γ p K B y h J S₀ L₀ U₀ H R i S L U G E)
    (live : Γ ⊢[PRAAx] lt i (LeanProofs.IPRA.Foundations.SequenceComposition.length R))
    (clear : Γ ⊢[PRAAx] heightGuard R S U zero G E) :
    Γ ⊢[PRAAx] topRows K y h J S L U R i (storedRegular p B H y h J (entry R i)) (cost y h E) (denominator p S G) :=
  horizontal_range true p K B y h J S₀ L₀ U₀ H R i S L U G E g live clear


end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedInteriorRegularRows
