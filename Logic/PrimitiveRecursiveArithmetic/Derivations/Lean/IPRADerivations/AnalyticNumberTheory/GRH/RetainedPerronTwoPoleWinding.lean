import IPRADerivations.AnalyticNumberTheory.GRH.RetainedPerronWindingGeometry
import IPRADerivations.AnalyticNumberTheory.GRH.RetainedInteriorRootFold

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

/-- The common input denominator used to refine both pole coordinates. -/
def closingCommonMesh (J M U F : PTm n) : PTm n :=
  F*(rawDen (closingPole J M U true)*rawDen (closingPole J M U false))

def closingHeightCap (J M U : PTm n) : PTm n :=
  let S := closingScale M
  cap J S U (closingPole J M U true)+cap J S U (closingPole J M U false)

def closingDenominatorCap (J M U : PTm n) : PTm n :=
  closingScale M*(rawDen (closingPole J M U true)*rawDen (closingPole J M U false))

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
      (qmul (qadd a b) (ap2 fullTurnName t z)) (num 10) T := by
  let S := closingScale M
  let A := closingCommonMesh J M U F
  let r₀ := closingPole J M U true
  let r₁ := closingPole J M U false
  let H := closingHeightCap J M U
  let Q := closingDenominatorCap J M U
  let a := evaluate C qzero
  let b := qnegative (evaluate C (qnegative qone))
  have hs : Γ ⊢[PRAAx] le one S := le_trans (le_trans Common.one_le_two hM) (le_add_right M two)
  have hD0 := raw_den_positive (Γ := Γ) r₀
  have hD1 := raw_den_positive (Γ := Γ) r₁
  have each (r c d : PTm n) (hd : Γ ⊢[PRAAx] le one d)
      (hx : Γ ⊢[PRAAx] strictInterior J S S U r) (hc : Γ ⊢[PRAAx] bounded c B D)
      (hH : Γ ⊢[PRAAx] le (cap J S U r) H) (hQ : Γ ⊢[PRAAx] le (S*rawDen r) Q)
      (e : Γ ⊢[PRAAx] (F*d)*rawDen r ≐ A) :
      Γ ⊢[PRAAx] distanceBounded (poleRectangle J (A*S) (A*S) (A*U) r c)
        (qmul c (ap2 fullTurnName t z)) (num 5) T := by
    let K := F*d
    have hK : Γ ⊢[PRAAx] le one K := positive_product _ _ hF hd
    have grow : Γ ⊢[PRAAx] le F K := le_congr (Common.mul_one_right F) (.eqRefl _) (mul_le_mul_left F hd)
    have winding := constant_rectangle_against_turn J S S U Rheight r c K H Q P B D t z T
      hs hK hbox hx hH hQ hD hc hT hP (le_trans hf grow) (le_trans hf' grow) ht
    have eS : Γ ⊢[PRAAx] K*(S*rawDen r) ≐ A*S :=
      (by dsimp only [K]; ipra_ring : Γ ⊢[PRAAx] K*(S*rawDen r) ≐ ((F*d)*rawDen r)*S).eqTrans
        (congrMul e (.eqRefl _))
    have eU : Γ ⊢[PRAAx] K*(U*rawDen r) ≐ A*U :=
      (by dsimp only [K]; ipra_ring : Γ ⊢[PRAAx] K*(U*rawDen r) ≐ ((F*d)*rawDen r)*U).eqTrans
        (congrMul e (.eqRefl _))
    exact distance_congr (rectangle_mesh_congr J r c eS eS eU) (.eqRefl _) (.eqRefl _) (.eqRefl _) winding
  have q0 : Γ ⊢[PRAAx] le (S*rawDen r₀) Q :=
    le_congr (Common.mul_one_right _ ) (by dsimp only [Q,closingDenominatorCap,S,r₀,r₁]; ipra_ring)
      (mul_le_mul_left (S*rawDen r₀) hD1)
  have q1 : Γ ⊢[PRAAx] le (S*rawDen r₁) Q :=
    le_congr (Common.mul_one_right _ ) (by dsimp only [Q,closingDenominatorCap,S,r₀,r₁]; ipra_ring)
      (mul_le_mul_left (S*rawDen r₁) hD0)
  have w0 := each r₀ a (rawDen r₁) hD1 (left_closing_pole_strict J M U true hM hU) ca
    (le_add_right (cap J S U r₀) (cap J S U r₁)) q0 (by dsimp only [A,closingCommonMesh,r₀,r₁]; ipra_ring)
  have w1 := each r₁ b (rawDen r₀) hD0 (left_closing_pole_strict J M U false hM hU) cb
    (le_add_left (cap J S U r₁) (cap J S U r₀)) q1 (by dsimp only [A,closingCommonMesh,r₀,r₁]; ipra_ring)
  let turn := ap2 fullTurnName t z
  have combine : Γ ⊢[PRAAx] qadd (qmul a turn) (qmul b turn) ≐ qmul (qadd a b) turn :=
    (qadd_congr (qmul_commutative a turn) (qmul_commutative b turn)).eqTrans
      ((qmul_add turn a b).eqSymm.eqTrans (qmul_commutative turn _))
  exact distance_congr (.eqRefl _) combine (by ipra_ring) (.eqRefl _)
    (sum_distance _ _ _ _ _ _ _ hT w0 w1)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPerronTwoPoleWinding
