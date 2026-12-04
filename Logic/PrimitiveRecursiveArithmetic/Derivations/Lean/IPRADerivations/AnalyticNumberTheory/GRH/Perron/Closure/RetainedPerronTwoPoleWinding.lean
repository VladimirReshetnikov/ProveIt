import IPRADerivations.AnalyticNumberTheory.GRH.Perron.Closure.RetainedPerronWindingGeometry
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedInteriorRootFold

/-! Simultaneous finite winding of the two prescribed poles on the
same refined, left-closing scalar Perron rectangle. -/

set_option autoImplicit false
set_option maxHeartbeats 540000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPerronTwoPoleWinding

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qadd qmul qzero evaluate positive_product)
open GaussianRationalMetric (bounded distanceBounded qnegative)
open GaussianRationalSyntheticDivision (qone qadd_congr)
open GaussianRationalL1 (rawDen raw_den_positive)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianCoefficientNameBounds (unit)
open GaussianNameArithmetic (sum_distance)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalCoefficientScaling (qmul_add)
open RetainedRectangleSubdivision (rectangle rectangle_congr)
open RetainedHorizontalContourGeometry (rowCount)
open RetainedInteriorWeightedPole (horizontalF verticalF data)
open RetainedInteriorRootSquare (strictInterior)
open RetainedInteriorRootFold (constant_rectangle_against_turn)
open RetainedPoleStripGeometry (cap)
open RetainedRotatedPoleTolerance (minDegree minMesh)
open RetainedExteriorPoleTolerance (perimeterBound)
open RetainedPerronWindingGeometry (closingScale closingPole left_closing_pole_strict)
open CharacterMachinFullTurnName (fullTurnName)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def poleRectangle (J S L U r c : PTm n) : PTm n :=
  rectangle horizontalF verticalF L zero (data J S U r c) (rowCount S L) (two*U)

theorem rectangle_mesh_congr (J r c : PTm n) {S L U S' L' U' : PTm n}
    (hs : Γ ⊢[PRAAx] S ≐ S') (hl : Γ ⊢[PRAAx] L ≐ L') (hu : Γ ⊢[PRAAx] U ≐ U') :
    Γ ⊢[PRAAx] poleRectangle J S L U r c ≐ poleRectangle J S' L' U' r c := by
  have dat : Γ ⊢[PRAAx] data J S U r c ≐ data J S' U' r c := by
    ipra_congr (data (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
      with [.eqRefl J,hs,hu,.eqRefl r,.eqRefl c] using [data]
  exact rectangle_congr horizontalF verticalF hl (.eqRefl _) dat
    (congrMonus (congrMul (.eqRefl two) hs) hl) (congrMul (.eqRefl two) hu)

def commonPoleMesh (F r₀ r₁ : PTm n) : PTm n := F*(rawDen r₀*rawDen r₁)

def poleHeightCap (J S U r₀ r₁ : PTm n) : PTm n := cap J S U r₀+cap J S U r₁

def poleDenominatorCap (S r₀ r₁ : PTm n) : PTm n := S*(rawDen r₀*rawDen r₁)

theorem pole_denominator_caps (S r₀ r₁ : PTm n) :
    Γ ⊢[PRAAx] le (S*rawDen r₀) (poleDenominatorCap S r₀ r₁) ⋏
      le (S*rawDen r₁) (poleDenominatorCap S r₀ r₁) := by
  apply Prf.andI
  · exact le_congr (Common.mul_one_right _) (by unfold poleDenominatorCap; ipra_ring)
      (mul_le_mul_left (S*rawDen r₀) (raw_den_positive r₁))
  · exact le_congr (Common.mul_one_right _) (by unfold poleDenominatorCap; ipra_ring)
      (mul_le_mul_left (S*rawDen r₁) (raw_den_positive r₀))

/-- Each single-pole estimate uses the other pole's denominator to
reach the same refinement. Transport its three grid indices together. -/
theorem common_mesh_distance (J S L U r c F d A target E T : PTm n)
    (hF : Γ ⊢[PRAAx] le one F) (hd : Γ ⊢[PRAAx] le one d)
    (e : Γ ⊢[PRAAx] (F*d)*rawDen r ≐ A)
    (h : (Γ ⊢[PRAAx] le one (F*d)) → (Γ ⊢[PRAAx] le F (F*d)) →
      (Γ ⊢[PRAAx] distanceBounded
        (poleRectangle J ((F*d)*(S*rawDen r)) ((F*d)*(L*rawDen r)) ((F*d)*(U*rawDen r)) r c)
        target E T)) :
    Γ ⊢[PRAAx] distanceBounded (poleRectangle J (A*S) (A*L) (A*U) r c) target E T := by
  have grid (x : PTm n) : Γ ⊢[PRAAx] (F*d)*(x*rawDen r) ≐ A*x :=
    (by ipra_ring : Γ ⊢[PRAAx] (F*d)*(x*rawDen r) ≐ ((F*d)*rawDen r)*x).eqTrans
      (congrMul e (.eqRefl x))
  have grow : Γ ⊢[PRAAx] le F (F*d) :=
    le_congr (Common.mul_one_right F) (.eqRefl _) (mul_le_mul_left F hd)
  exact distance_congr (rectangle_mesh_congr J r c (grid S) (grid L) (grid U)) (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (h (positive_product _ _ hF hd) grow)

/-- The common input denominator used to refine both pole coordinates. -/
def closingCommonMesh (J M U F : PTm n) : PTm n :=
  F*(rawDen (closingPole J M U true)*rawDen (closingPole J M U false))

def closingHeightCap (J M U : PTm n) : PTm n :=
  let S := closingScale M
  cap J S U (closingPole J M U true)+cap J S U (closingPole J M U false)

def closingDenominatorCap (J M U : PTm n) : PTm n :=
  closingScale M*(rawDen (closingPole J M U true)*rawDen (closingPole J M U false))

/-- Two strict interior poles contribute their residues on one common mesh. -/
theorem interior_two_poles_wind (C J S L U Rheight r₀ r₁ F B D P t z T : PTm n)
    (hs : Γ ⊢[PRAAx] le one S) (hbox : Γ ⊢[PRAAx] le U (S*Rheight)) (hF : Γ ⊢[PRAAx] le one F)
    (hx₀ : Γ ⊢[PRAAx] strictInterior J S L U r₀) (hx₁ : Γ ⊢[PRAAx] strictInterior J S L U r₁)
    (hD : Γ ⊢[PRAAx] le one D) (hT : Γ ⊢[PRAAx] le one T)
    (ca : Γ ⊢[PRAAx] bounded (evaluate C qzero) B D)
    (cb : Γ ⊢[PRAAx] bounded (qnegative (evaluate C (qnegative qone))) B D)
    (hP : Γ ⊢[PRAAx] le (minDegree (poleHeightCap J S U r₀ r₁) (poleDenominatorCap S r₀ r₁)
      (perimeterBound Rheight) B T) P)
    (hf : Γ ⊢[PRAAx] le (minMesh P (perimeterBound Rheight) B T) F)
    (hf' : Γ ⊢[PRAAx] le (num 36*B*T) F)
    (ht : Γ ⊢[PRAAx] le (num 30*B*T) (unit t)) :
    let A := commonPoleMesh F r₀ r₁
    let a := evaluate C qzero
    let b := qnegative (evaluate C (qnegative qone))
    Γ ⊢[PRAAx] distanceBounded
      (qadd (poleRectangle J (A*S) (A*L) (A*U) r₀ a)
        (poleRectangle J (A*S) (A*L) (A*U) r₁ b))
      (qmul (qadd a b) (ap2 fullTurnName t z)) (num 10) T := by
  let A := commonPoleMesh F r₀ r₁
  let H := poleHeightCap J S U r₀ r₁
  let Q := poleDenominatorCap S r₀ r₁
  let a := evaluate C qzero
  let b := qnegative (evaluate C (qnegative qone))
  have hD0 := raw_den_positive (Γ := Γ) r₀
  have hD1 := raw_den_positive (Γ := Γ) r₁
  have each (r c d : PTm n) (hd : Γ ⊢[PRAAx] le one d)
      (hx : Γ ⊢[PRAAx] strictInterior J S L U r) (hc : Γ ⊢[PRAAx] bounded c B D)
      (hH : Γ ⊢[PRAAx] le (cap J S U r) H) (hQ : Γ ⊢[PRAAx] le (S*rawDen r) Q)
      (e : Γ ⊢[PRAAx] (F*d)*rawDen r ≐ A) :
      Γ ⊢[PRAAx] distanceBounded (poleRectangle J (A*S) (A*L) (A*U) r c)
        (qmul c (ap2 fullTurnName t z)) (num 5) T := by
    apply common_mesh_distance J S L U r c F d A _ _ T hF hd e
    intro hK grow
    exact constant_rectangle_against_turn J S L U Rheight r c (F*d) H Q P B D t z T
      hs hK hbox hx hH hQ hD hc hT hP (le_trans hf grow) (le_trans hf' grow) ht
  have caps := pole_denominator_caps (Γ := Γ) S r₀ r₁
  have w0 := each r₀ a (rawDen r₁) hD1 hx₀ ca
    (le_add_right (cap J S U r₀) (cap J S U r₁)) caps.andE₁ (by dsimp only [A,commonPoleMesh]; ipra_ring)
  have w1 := each r₁ b (rawDen r₀) hD0 hx₁ cb
    (le_add_left (cap J S U r₁) (cap J S U r₀)) caps.andE₂ (by dsimp only [A,commonPoleMesh]; ipra_ring)
  let turn := ap2 fullTurnName t z
  have combine : Γ ⊢[PRAAx] qadd (qmul a turn) (qmul b turn) ≐ qmul (qadd a b) turn :=
    (qadd_congr (qmul_commutative a turn) (qmul_commutative b turn)).eqTrans
      ((qmul_add turn a b).eqSymm.eqTrans (qmul_commutative turn _))
  exact distance_congr (.eqRefl _) combine (by ipra_ring) (.eqRefl _)
    (sum_distance _ _ _ _ _ _ _ hT w0 w1)

/-- Both prescribed simple poles of the Perron rational expression
contribute their actual residues on one common rectangular mesh. -/
theorem left_closing_two_poles_wind (C J M U Rheight F B D P t z T : PTm n)
    (hM : Γ ⊢[PRAAx] le two M) (hU : Γ ⊢[PRAAx] le one U)
    (hbox : Γ ⊢[PRAAx] le U (closingScale M*Rheight)) (hF : Γ ⊢[PRAAx] le one F)
    (hD : Γ ⊢[PRAAx] le one D) (hT : Γ ⊢[PRAAx] le one T)
    (ca : Γ ⊢[PRAAx] bounded (evaluate C qzero) B D)
    (cb : Γ ⊢[PRAAx] bounded (qnegative (evaluate C (qnegative qone))) B D)
    (hP : Γ ⊢[PRAAx] le (minDegree (closingHeightCap J M U) (closingDenominatorCap J M U)
      (perimeterBound Rheight) B T) P)
    (hf : Γ ⊢[PRAAx] le (minMesh P (perimeterBound Rheight) B T) F)
    (hf' : Γ ⊢[PRAAx] le (num 36*B*T) F)
    (ht : Γ ⊢[PRAAx] le (num 30*B*T) (unit t)) :
    let S := closingScale M
    let A := closingCommonMesh J M U F
    let a := evaluate C qzero
    let b := qnegative (evaluate C (qnegative qone))
    Γ ⊢[PRAAx] distanceBounded
      (qadd (poleRectangle J (A*S) (A*S) (A*U) (closingPole J M U true) a)
        (poleRectangle J (A*S) (A*S) (A*U) (closingPole J M U false) b))
      (qmul (qadd a b) (ap2 fullTurnName t z)) (num 10) T :=
  interior_two_poles_wind C J (closingScale M) (closingScale M) U Rheight
    (closingPole J M U true) (closingPole J M U false) F B D P t z T
    (le_trans (le_trans Common.one_le_two hM) (le_add_right M two)) hbox hF
    (left_closing_pole_strict J M U true hM hU) (left_closing_pole_strict J M U false hM hU)
    hD hT ca cb hP hf hf' ht

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPerronTwoPoleWinding
