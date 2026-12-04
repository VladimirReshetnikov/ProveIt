import IPRADerivations.AnalyticNumberTheory.GRH.RetainedPerronTwoPoleWinding

/-! The two prescribed poles are exterior to the right-closing finite
Perron rectangle, on one common refined mesh. -/

set_option autoImplicit false
set_option maxHeartbeats 540000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPerronExteriorWinding

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qadd qzero evaluate positive_product)
open GaussianRationalMetric (bounded distanceBounded qnegative)
open GaussianRationalSyntheticDivision (qone)
open GaussianRationalL1 (rawDen raw_den_positive)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianNameArithmetic (sum_distance)
open RetainedRectangleRootSelection (crossingBit)
open RetainedExteriorRootFold (exterior_box_tolerance)
open RetainedPoleStripGeometry (cap)
open RetainedRotatedPoleTolerance (minDegree minMesh)
open RetainedExteriorPoleTolerance (perimeterBound)
open RetainedPerronWindingGeometry (rightClosingPole right_closing_width right_closing_pole_excluded)
open RetainedPerronTwoPoleWinding (poleRectangle rectangle_mesh_congr commonPoleMesh poleHeightCap poleDenominatorCap)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def rightCommonMesh (J M U F : PTm n) : PTm n :=
  F*(rawDen (rightClosingPole J M U true)*rawDen (rightClosingPole J M U false))

def rightHeightCap (J M U : PTm n) : PTm n :=
  cap J M U (rightClosingPole J M U true)+cap J M U (rightClosingPole J M U false)

def rightDenominatorCap (J M U : PTm n) : PTm n :=
  M*(rawDen (rightClosingPole J M U true)*rawDen (rightClosingPole J M U false))

/-- Two exterior poles on the same refined rational rectangle. -/
theorem exterior_two_poles_wind (C J S L U Rheight r₀ r₁ F B D P T : PTm n)
    (hs : Γ ⊢[PRAAx] le one S) (hL : Γ ⊢[PRAAx] le L (two*S))
    (hbox : Γ ⊢[PRAAx] le U (S*Rheight))
    (miss₀ : Γ ⊢[PRAAx] crossingBit J S L U r₀ ≐ zero)
    (miss₁ : Γ ⊢[PRAAx] crossingBit J S L U r₁ ≐ zero)
    (hF : Γ ⊢[PRAAx] le one F) (hD : Γ ⊢[PRAAx] le one D) (hT : Γ ⊢[PRAAx] le one T)
    (ca : Γ ⊢[PRAAx] bounded (evaluate C qzero) B D)
    (cb : Γ ⊢[PRAAx] bounded (qnegative (evaluate C (qnegative qone))) B D)
    (hP : Γ ⊢[PRAAx] le (minDegree (poleHeightCap J S U r₀ r₁) (poleDenominatorCap S r₀ r₁)
      (perimeterBound Rheight) B T) P)
    (hf : Γ ⊢[PRAAx] le (minMesh P (perimeterBound Rheight) B T) F) :
    let A := commonPoleMesh F r₀ r₁
    let a := evaluate C qzero
    let b := qnegative (evaluate C (qnegative qone))
    Γ ⊢[PRAAx] distanceBounded
      (qadd (poleRectangle J (A*S) (A*L) (A*U) r₀ a)
        (poleRectangle J (A*S) (A*L) (A*U) r₁ b))
      qzero two T := by
  let A := commonPoleMesh F r₀ r₁
  let H := poleHeightCap J S U r₀ r₁
  let Q := poleDenominatorCap S r₀ r₁
  let a := evaluate C qzero
  let b := qnegative (evaluate C (qnegative qone))
  have d0 := raw_den_positive (Γ := Γ) r₀
  have d1 := raw_den_positive (Γ := Γ) r₁
  have each (r c d : PTm n) (hd : Γ ⊢[PRAAx] le one d)
      (miss : Γ ⊢[PRAAx] crossingBit J S L U r ≐ zero)
      (hc : Γ ⊢[PRAAx] bounded c B D)
      (hH : Γ ⊢[PRAAx] le (cap J S U r) H) (hQ : Γ ⊢[PRAAx] le (S*rawDen r) Q)
      (e : Γ ⊢[PRAAx] (F*d)*rawDen r ≐ A) :
      Γ ⊢[PRAAx] distanceBounded (poleRectangle J (A*S) (A*L) (A*U) r c) qzero one T := by
    let K := F*d
    have hk : Γ ⊢[PRAAx] le one K := positive_product _ _ hF hd
    have grow : Γ ⊢[PRAAx] le F K := le_congr (Common.mul_one_right F) (.eqRefl _) (mul_le_mul_left F hd)
    have winding := exterior_box_tolerance H Q P J S L U Rheight r K c B D T
      hs hk hL hbox hH hQ hD hc hT hP (le_trans hf grow) miss
    have grid (x : PTm n) : Γ ⊢[PRAAx] K*(x*rawDen r) ≐ A*x :=
      (by dsimp only [K]; ipra_ring : Γ ⊢[PRAAx] K*(x*rawDen r) ≐ ((F*d)*rawDen r)*x).eqTrans
        (congrMul e (.eqRefl _))
    exact distance_congr (rectangle_mesh_congr J r c (grid S) (grid L) (grid U))
      (.eqRefl _) (.eqRefl _) (.eqRefl _) winding
  have q0 : Γ ⊢[PRAAx] le (S*rawDen r₀) Q :=
    le_congr (Common.mul_one_right _) (by dsimp only [Q,poleDenominatorCap]; ipra_ring)
      (mul_le_mul_left (S*rawDen r₀) d1)
  have q1 : Γ ⊢[PRAAx] le (S*rawDen r₁) Q :=
    le_congr (Common.mul_one_right _) (by dsimp only [Q,poleDenominatorCap]; ipra_ring)
      (mul_le_mul_left (S*rawDen r₁) d0)
  have w0 := each r₀ a (rawDen r₁) d1 miss₀ ca
    (le_add_right (cap J S U r₀) (cap J S U r₁)) q0 (by dsimp only [A,commonPoleMesh]; ipra_ring)
  have w1 := each r₁ b (rawDen r₀) d0 miss₁ cb
    (le_add_left (cap J S U r₁) (cap J S U r₀)) q1 (by dsimp only [A,commonPoleMesh]; ipra_ring)
  exact distance_congr (.eqRefl _) (GaussianRationalSyntheticDivision.qzero_add qzero
      GaussianRationalSyntheticDivision.qzero_canonical) (by ipra_ring) (.eqRefl _)
    (sum_distance _ _ _ _ _ _ _ hT w0 w1)

/-- Neither of the two specified residues contributes a full turn on the
actual right-closing chart. The bound applies to their original finite folds. -/
theorem right_closing_two_poles_no_wind (C J M U Rheight F B D P T : PTm n)
    (hM : Γ ⊢[PRAAx] le two M) (hbox : Γ ⊢[PRAAx] le U (M*Rheight))
    (hF : Γ ⊢[PRAAx] le one F) (hD : Γ ⊢[PRAAx] le one D) (hT : Γ ⊢[PRAAx] le one T)
    (ca : Γ ⊢[PRAAx] bounded (evaluate C qzero) B D)
    (cb : Γ ⊢[PRAAx] bounded (qnegative (evaluate C (qnegative qone))) B D)
    (hP : Γ ⊢[PRAAx] le (minDegree (rightHeightCap J M U) (rightDenominatorCap J M U)
      (perimeterBound Rheight) B T) P)
    (hf : Γ ⊢[PRAAx] le (minMesh P (perimeterBound Rheight) B T) F) :
    let A := rightCommonMesh J M U F
    let a := evaluate C qzero
    let b := qnegative (evaluate C (qnegative qone))
    Γ ⊢[PRAAx] distanceBounded
      (qadd (poleRectangle J (A*M) (A*(M+two)) (A*U) (rightClosingPole J M U true) a)
        (poleRectangle J (A*M) (A*(M+two)) (A*U) (rightClosingPole J M U false) b))
      qzero two T :=
  exterior_two_poles_wind C J M (M+two) U Rheight (rightClosingPole J M U true) (rightClosingPole J M U false)
    F B D P T (le_trans Common.one_le_two hM) (right_closing_width M hM) hbox
    (right_closing_pole_excluded J M U true hM) (right_closing_pole_excluded J M U false hM)
    hF hD hT ca cb hP hf

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPerronExteriorWinding
