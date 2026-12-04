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
open RetainedPerronTwoPoleWinding (poleRectangle rectangle_mesh_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def rightCommonMesh (J M U F : PTm n) : PTm n :=
  F*(rawDen (rightClosingPole J M U true)*rawDen (rightClosingPole J M U false))

def rightHeightCap (J M U : PTm n) : PTm n :=
  cap J M U (rightClosingPole J M U true)+cap J M U (rightClosingPole J M U false)

def rightDenominatorCap (J M U : PTm n) : PTm n :=
  M*(rawDen (rightClosingPole J M U true)*rawDen (rightClosingPole J M U false))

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
      qzero two T := by
  let A := rightCommonMesh J M U F
  let r₀ := rightClosingPole J M U true
  let r₁ := rightClosingPole J M U false
  let H := rightHeightCap J M U
  let Q := rightDenominatorCap J M U
  let a := evaluate C qzero
  let b := qnegative (evaluate C (qnegative qone))
  have hs := le_trans Common.one_le_two hM
  have d0 := raw_den_positive (Γ := Γ) r₀
  have d1 := raw_den_positive (Γ := Γ) r₁
  have each (r c d : PTm n) (hd : Γ ⊢[PRAAx] le one d)
      (miss : Γ ⊢[PRAAx] crossingBit J M (M+two) U r ≐ zero)
      (hc : Γ ⊢[PRAAx] bounded c B D)
      (hH : Γ ⊢[PRAAx] le (cap J M U r) H) (hQ : Γ ⊢[PRAAx] le (M*rawDen r) Q)
      (e : Γ ⊢[PRAAx] (F*d)*rawDen r ≐ A) :
      Γ ⊢[PRAAx] distanceBounded (poleRectangle J (A*M) (A*(M+two)) (A*U) r c) qzero one T := by
    let K := F*d
    have hk : Γ ⊢[PRAAx] le one K := positive_product _ _ hF hd
    have grow : Γ ⊢[PRAAx] le F K := le_congr (Common.mul_one_right F) (.eqRefl _) (mul_le_mul_left F hd)
    have winding := exterior_box_tolerance H Q P J M (M+two) U Rheight r K c B D T
      hs hk (right_closing_width M hM) hbox hH hQ hD hc hT hP (le_trans hf grow) miss
    have grid (x : PTm n) : Γ ⊢[PRAAx] K*(x*rawDen r) ≐ A*x :=
      (by dsimp only [K]; ipra_ring : Γ ⊢[PRAAx] K*(x*rawDen r) ≐ ((F*d)*rawDen r)*x).eqTrans
        (congrMul e (.eqRefl _))
    exact distance_congr (rectangle_mesh_congr J r c (grid M) (grid (M+two)) (grid U))
      (.eqRefl _) (.eqRefl _) (.eqRefl _) winding
  have q0 : Γ ⊢[PRAAx] le (M*rawDen r₀) Q :=
    le_congr (Common.mul_one_right _) (by dsimp only [Q,rightDenominatorCap,r₀,r₁]; ipra_ring)
      (mul_le_mul_left (M*rawDen r₀) d1)
  have q1 : Γ ⊢[PRAAx] le (M*rawDen r₁) Q :=
    le_congr (Common.mul_one_right _) (by dsimp only [Q,rightDenominatorCap,r₀,r₁]; ipra_ring)
      (mul_le_mul_left (M*rawDen r₁) d0)
  have w0 := each r₀ a (rawDen r₁) d1 (right_closing_pole_excluded J M U true hM) ca
    (le_add_right (cap J M U r₀) (cap J M U r₁)) q0 (by dsimp only [A,rightCommonMesh,r₀,r₁]; ipra_ring)
  have w1 := each r₁ b (rawDen r₀) d0 (right_closing_pole_excluded J M U false hM) cb
    (le_add_left (cap J M U r₁) (cap J M U r₀)) q1 (by dsimp only [A,rightCommonMesh,r₀,r₁]; ipra_ring)
  exact distance_congr (.eqRefl _) (GaussianRationalSyntheticDivision.qzero_add qzero
      GaussianRationalSyntheticDivision.qzero_canonical) (by ipra_ring) (.eqRefl _)
    (sum_distance _ _ _ _ _ _ _ hT w0 w1)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPerronExteriorWinding
