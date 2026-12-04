import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedExteriorWeightedCells
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedRegularSubstitution
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedRotatedPoleRectangle

/-! # Original signed tolerance of a returned exterior occurrence -/

set_option autoImplicit false
set_option maxHeartbeats 670000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedExteriorWeightedRows

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Probability.Variance (ad)
open LeanProofs.IPRA.Probability.MedianWeighted (ad_le_of)
open GaussianRationalHorner (qzero)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalL1 (rawDen)
open GaussianCoefficientNameBounds (unit)
open RetainedHorizontalContourGeometry (point centered rowCount row_index_bounds)
open RetainedPoleMeshTranslation (Rotation multiplier unitCode)
open RetainedRotatedPoleRectangle (horizontalGuard verticalGuard horizontal_guard_at vertical_guard_at)
open RetainedExteriorWeightedBuffer (buffer cost)
open RetainedWeightedColumnTolerance (horizontalRows leftRows rightRows precision mesh original_weighted_tolerance)
open RetainedExteriorWeightedCells (Inputs horizontal_cell left_cell right_cell)
open RetainedPolynomialContourCells (horizontalF verticalF data)
open RetainedRectangleSubdivision (segment_at)
open RetainedRectangleAntiderivative (upper_corner)
open RetainedInteriorHorizontalRegularCells (top_physical_corner)
open RetainedRegularContourColumns (weightedColumn)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem subst_multiplier {m : ℕ} (σ : Fin n → PTm m) (o : Rotation) :
    Syn.subst σ (multiplier o : PTm n) = multiplier o := by
  cases o <;> simp [multiplier,unitCode,ComplexLogarithmRemainder.oneCode,
    ComplexLogarithmRemainder.subst_code,ZT.subst,ZT.ofNat,one]

ipra_subst RetainedExteriorReciprocalBuffer.physicalRoot
ipra_subst RetainedExteriorReciprocalBuffer.factor [subst_multiplier]
ipra_subst RetainedExteriorReciprocalBuffer.affineChart
namespace Reciprocal
ipra_subst RetainedExteriorReciprocalBuffer.buffer
end Reciprocal
ipra_subst RetainedExteriorWeightedBuffer.reciprocalDegree
ipra_subst buffer
ipra_subst cost [two]

private theorem shift_inputs (p K B H y h t r L U : PTm n) (f : Inputs Γ p K B H y h t r L U)
    (A : Fm PTm (n+1)) :
    let s := @Syn.shift PTm _ n
    Inputs (A :: Γ.map Fm.shift) (s p) (s K) (s B) (s H) (s y) (s h) (s t) (s r) (s L) (s U) := by
  exact ⟨(Order.shift_one_le f.hy).wk,(Order.shift_one_le f.hh).wk,
    by simpa [Fm.shift,Syn.shift] using f.hB.shift.wk,
    (Order.shift_one_le f.ht).wk,
    by simpa [Fm.shift,Syn.shift] using f.hL.shift.wk,
    by simpa [Fm.shift,Syn.shift] using f.hlo.shift.wk,
    by simpa [Fm.shift,Syn.shift] using f.hU.shift.wk,
    by simpa [Fm.shift,Syn.shift] using f.clock.shift.wk⟩

theorem left_range (o : Rotation) (p K B H C Q y h J t R i L U : PTm n)
    (f : Inputs Γ p K B H y h t (entry R i) L U) (hQ : Γ ⊢[PRAAx] le one Q)
    (g : Γ ⊢[PRAAx] verticalGuard o C Q J t U (entry R i) L zero (two*U)) :
    let r := entry R i
    let S := t*rawDen r
    Γ ⊢[PRAAx] leftRows K y h J S L U R i (buffer o p B H C Q J r y h) (cost Q y h) (S*unit p) := by
  refine .allI (.impI ?_)
  let s (x : PTm n) := Syn.shift x
  let j : PTm (n+1) := var 0
  let A := lt j (two*s U)
  let Δ := A :: Γ.map Fm.shift
  let r := entry (s R) (s i)
  let S := s t*rawDen r
  let P := buffer o (s p) (s B) (s H) (s C) (s Q) (s J) r (s y) (s h)
  have f' : Inputs Δ (s p) (s K) (s B) (s H) (s y) (s h) (s t) r (s L) (s U) :=
    by simpa [s,Δ,r,Syn.shift] using shift_inputs p K B H y h t (entry R i) L U f A
  have g' : Δ ⊢[PRAAx] verticalGuard o (s C) (s Q) (s J) (s t) (s U) r (s L) zero (two*s U) :=
    by simpa [s,Δ,r,Fm.shift,Syn.shift] using g.shift.wk
  have hj : Δ ⊢[PRAAx] A := .hyp0
  have hi := vertical_guard_at _ _ _ _ _ _ _ _ _ _ j g' (zero_le _) (le_trans (le_of_lt hj) (le_add_left _ _))
  have v := left_cell o (s p) (s K) (s B) (s H) (s C) (s Q) (s y) (s h) (s J) (s t) (s R) (s i) (s L) (s U) j
    f' (Order.shift_one_le hQ).wk hj hi
  have e := (segment_at (Γ := Δ) verticalF zero (s L) (data P S (s U)) j).eqTrans
    (congrAp3 verticalF (zero_add j) (.eqRefl _) (.eqRefl _))
  simpa [s,Δ,A,j,r,S,P,two,cost,Syn.shift] using distance_congr (.eqRefl _) e.eqSymm (.eqRefl _) (.eqRefl _) v

theorem right_range (o : Rotation) (p K B H C Q y h J t R i L U Hg : PTm n)
    (f : Inputs Γ p K B H y h t (entry R i) L U) (hQ : Γ ⊢[PRAAx] le one Q)
    (window : Γ ⊢[PRAAx] le U ((t*rawDen (entry R i))*Hg))
    (g : Γ ⊢[PRAAx] verticalGuard o C Q J t U (entry R i) (two*(t*rawDen (entry R i))) zero (two*U)) :
    let r := entry R i
    let S := t*rawDen r
    Γ ⊢[PRAAx] rightRows K y h J S L U Hg R i (buffer o p B H C Q J r y h) (cost Q y h) (S*unit p) := by
  refine .allI (.impI ?_)
  let s (x : PTm n) := Syn.shift x
  let j : PTm (n+1) := var 0
  let A := lt j (two*s U)
  let Δ := A :: Γ.map Fm.shift
  let r := entry (s R) (s i)
  let S := s t*rawDen r
  let P := buffer o (s p) (s B) (s H) (s C) (s Q) (s J) r (s y) (s h)
  have f' : Inputs Δ (s p) (s K) (s B) (s H) (s y) (s h) (s t) r (s L) (s U) :=
    by simpa [s,Δ,r,Syn.shift] using shift_inputs p K B H y h t (entry R i) L U f A
  have g' : Δ ⊢[PRAAx] verticalGuard o (s C) (s Q) (s J) (s t) (s U) r (two*S) zero (two*s U) :=
    by simpa [s,Δ,r,S,Fm.shift,Syn.shift] using g.shift.wk
  have wh : Δ ⊢[PRAAx] le (s U) (S*s Hg) :=
    by simpa [s,Δ,r,S,Fm.shift,Syn.shift] using window.shift.wk
  have hj : Δ ⊢[PRAAx] A := .hyp0
  have hi := vertical_guard_at _ _ _ _ _ _ _ _ _ _ j g' (zero_le _) (le_trans (le_of_lt hj) (le_add_left _ _))
  have v := right_cell o (s p) (s K) (s B) (s H) (s C) (s Q) (s y) (s h) (s J) (s t) (s R) (s i) (s L) (s U) (s Hg) j
    f' (Order.shift_one_le hQ).wk wh hj hi
  have e := (segment_at (Γ := Δ) verticalF zero (s L+rowCount S (s L)) (data P S (s U)) j).eqTrans
    (congrAp3 verticalF (zero_add j) (eq_add_of_le f'.hL).eqSymm (.eqRefl _))
  simpa [s,Δ,A,j,r,S,P,two,cost,Syn.shift] using distance_congr (.eqRefl _) e.eqSymm (.eqRefl _) (.eqRefl _) v

private def positiveHeight (top : Bool) (U : PTm n) : PTm n := if top then U else zero
private def negativeHeight (top : Bool) (U : PTm n) : PTm n := if top then zero else U
private def ordinate (top : Bool) (U : PTm n) : PTm n := if top then two*U else zero
private def level (top : Bool) (U : PTm n) : PTm n := if top then zero+two*U else zero

@[simp] private theorem subst_positiveHeight {m : ℕ} (σ : Fin n → PTm m) (top : Bool) (U : PTm n) :
    Syn.subst σ (positiveHeight top U) = positiveHeight top (Syn.subst σ U) := by cases top <;> simp [positiveHeight]
@[simp] private theorem subst_negativeHeight {m : ℕ} (σ : Fin n → PTm m) (top : Bool) (U : PTm n) :
    Syn.subst σ (negativeHeight top U) = negativeHeight top (Syn.subst σ U) := by cases top <;> simp [negativeHeight]
@[simp] private theorem subst_ordinate {m : ℕ} (σ : Fin n → PTm m) (top : Bool) (U : PTm n) :
    Syn.subst σ (ordinate top U) = ordinate top (Syn.subst σ U) := by cases top <;> simp [ordinate,two]
@[simp] private theorem subst_level {m : ℕ} (σ : Fin n → PTm m) (top : Bool) (U : PTm n) :
    Syn.subst σ (level top U) = level top (Syn.subst σ U) := by cases top <;> simp [level,two]

private theorem abs_height (top : Bool) (U : PTm n) :
    Γ ⊢[PRAAx] le (ad (negativeHeight top U) (positiveHeight top U)) U := by
  cases top
  · exact ad_le_of (le_add_left U zero) (zero_le _)
  · exact ad_le_of (zero_le _) (le_add_left U zero)

private theorem physical_at_level (top : Bool) (J x S U : PTm n) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] point x S (positiveHeight top U) (negativeHeight top U) ≐ point x S (ordinate top U) U := by
  cases top
  · exact .eqRefl _
  · exact top_physical_corner J x S U hS

private theorem centered_at_level (top : Bool) (J x S U : PTm n) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] centered J x S (positiveHeight top U) (negativeHeight top U) ≐ centered J x S (ordinate top U) U := by
  cases top
  · exact .eqRefl _
  · exact (upper_corner J x S U hS).eqSymm

private theorem level_eq (top : Bool) (U : PTm n) : Γ ⊢[PRAAx] level top U ≐ ordinate top U := by
  cases top
  · exact .eqRefl _
  · exact zero_add _

theorem horizontal_range (top : Bool) (o : Rotation) (p K B H C Q y h J t R i L U : PTm n)
    (f : Inputs Γ p K B H y h t (entry R i) L U) (hQ : Γ ⊢[PRAAx] le one Q)
    (g : Γ ⊢[PRAAx] horizontalGuard o C Q J t U (entry R i) L (ordinate top U) (rowCount (t*rawDen (entry R i)) L)) :
    let r := entry R i
    let S := t*rawDen r
    Γ ⊢[PRAAx] horizontalRows K y h J S L U (positiveHeight top U) (negativeHeight top U) (level top U) R i
      (buffer o p B H C Q J r y h) (cost Q y h) (S*unit p) := by
  refine .allI (.impI ?_)
  let s (x : PTm n) := Syn.shift x
  let j : PTm (n+1) := var 0
  let r := entry (s R) (s i)
  let S := s t*rawDen r
  let A := lt j (rowCount S (s L))
  let Δ := A :: Γ.map Fm.shift
  let P := buffer o (s p) (s B) (s H) (s C) (s Q) (s J) r (s y) (s h)
  let a := positiveHeight top (s U)
  let b := negativeHeight top (s U)
  let v := ordinate top (s U)
  have f' : Inputs Δ (s p) (s K) (s B) (s H) (s y) (s h) (s t) r (s L) (s U) :=
    by simpa [s,Δ,r,Syn.shift] using shift_inputs p K B H y h t (entry R i) L U f A
  have g' : Δ ⊢[PRAAx] horizontalGuard o (s C) (s Q) (s J) (s t) (s U) r (s L) v (rowCount S (s L)) :=
    by simpa [s,Δ,r,S,v,Fm.shift,Syn.shift] using g.shift.wk
  have hj : Δ ⊢[PRAAx] A := .hyp0
  have hi := horizontal_guard_at _ _ _ _ _ _ _ _ _ _ _ g' (le_add_right (s L) j)
    (add_le_add_left (s L) (le_of_lt hj))
  have d := horizontal_cell o (s p) (s K) (s B) (s H) (s C) (s Q) (s y) (s h) (s J) (s t) (s R) (s i) (s L) (s U)
    a b v j f' (Order.shift_one_le hQ).wk hj (abs_height top (s U)) hi
    (physical_at_level top (s J) (s L+j) S (s U) f'.mesh_positive)
    (centered_at_level top (s J) (s L+j) S (s U) f'.mesh_positive)
  have e := (segment_at (Γ := Δ) horizontalF (s L) (level top (s U)) (data P S (s U)) j).eqTrans
    (congrAp3 horizontalF (.eqRefl _) (level_eq top (s U)) (.eqRefl _))
  simpa [s,Δ,A,j,r,S,P,a,b,two,cost,Syn.shift] using distance_congr (.eqRefl _) e.eqSymm (.eqRefl _) (.eqRefl _) d

/-- The full original weighted column of one exterior occurrence is
small whenever the four aligned sides carry their exact rotated image
bounds and the independent precision and mesh payments hold. -/
theorem exterior_original_tolerance (o : Rotation) (p K B H C Q y h J t R i L U Hg V : PTm n)
    (f : Inputs Γ p K B H y h t (entry R i) L U) (hQ : Γ ⊢[PRAAx] le one Q)
    (window : Γ ⊢[PRAAx] le U ((t*rawDen (entry R i))*Hg))
    (hV : Γ ⊢[PRAAx] le one V)
    (hp : Γ ⊢[PRAAx] le (precision Q y h H V) p)
    (hm : Γ ⊢[PRAAx] le (mesh o p B H C Q J (entry R i) y h V) (t*rawDen (entry R i))) :
    let r := entry R i
    let S := t*rawDen r
    (Γ ⊢[PRAAx] horizontalGuard o C Q J t U r L zero (rowCount S L)) →
    (Γ ⊢[PRAAx] horizontalGuard o C Q J t U r L (two*U) (rowCount S L)) →
    (Γ ⊢[PRAAx] verticalGuard o C Q J t U r L zero (two*U)) →
    (Γ ⊢[PRAAx] verticalGuard o C Q J t U r (two*S) zero (two*U)) →
    (Γ ⊢[PRAAx] distanceBounded (weightedColumn K y h J S L U Hg R i) qzero one V) := by
  intro r S hb ht hl hr
  exact original_weighted_tolerance o p K B H C Q y h J S L U Hg R i V
    f.mesh_positive f.hL f.hlo f.hU hV hp hm
    (horizontal_range false o p K B H C Q y h J t R i L U f hQ hb)
    (horizontal_range true o p K B H C Q y h J t R i L U f hQ ht)
    (right_range o p K B H C Q y h J t R i L U Hg f hQ window hr)
    (left_range o p K B H C Q y h J t R i L U f hQ hl)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedExteriorWeightedRows
