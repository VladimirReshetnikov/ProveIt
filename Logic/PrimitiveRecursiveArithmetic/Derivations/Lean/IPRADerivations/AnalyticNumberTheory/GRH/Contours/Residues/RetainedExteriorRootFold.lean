import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedPoleBox
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedInteriorCommonMesh
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedExteriorPoleTolerance

/-! # Zero phase for an exterior occurrence of the original split -/

set_option autoImplicit false
set_option maxHeartbeats 350000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedExteriorRootFold

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (eq_of_dvd')
open GaussianRationalHorner (qzero positive_product)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalL1 (rawDen raw_den_positive)
open RetainedHorizontalContourGeometry (rowCount)
open RetainedPoleMeshTranslation (Rotation)
open RetainedPoleStripGeometry (cap exteriorSide exterior_of_mask exterior_left_gap exterior_right_gap
  exterior_bottom_gap exterior_top_gap)
open RetainedPoleBox (cornerGap box_tolerance)
open RetainedRotatedPoleTolerance (minDegree minMesh)
open RetainedInteriorWeightedPole (originalPole original_constant_pole horizontalF verticalF data)
open RetainedInteriorCommonMesh (commonDenominator localFactor common_denominator_positive root_denominator_divides
  local_factor_correct)
open RetainedRectangleRootSelection (crossingBit)
open RetainedRectangleResidueSampling (rootKernel)
open RetainedRectangleSubdivision (rectangle rectangle_congr)
open RetainedExteriorPoleTolerance (perimeterBound)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem scale_data (J S U r K c : PTm n) :
    Γ ⊢[PRAAx] data J ((K*S)*rawDen r) (K*(U*rawDen r)) r c ≐
      data J (K*(S*rawDen r)) (K*(U*rawDen r)) r c := by
  unfold data
  ipra_congr (pairT (pairT (var 0) (var 1)) (var 2) : PTm 3)
    with [.eqRefl J,mul_assoc K S (rawDen r),.eqRefl _]

/-- All boxes inside the selected rectangle share this perimeter cap
when the selected signed height is at most the report height. -/
theorem perimeter_payment (S U H r K x y W V : PTm n)
    (hU : Γ ⊢[PRAAx] le U (S*H))
    (hW : Γ ⊢[PRAAx] le (x+W) (two*(K*(S*rawDen r))))
    (hV : Γ ⊢[PRAAx] le (y+V) (two*(K*(U*rawDen r)))) :
    Γ ⊢[PRAAx] le (two*(W+V)) (perimeterBound H*((K*S)*rawDen r)) := by
  let d := rawDen r
  have a := le_trans (le_add_left W x) hW
  have b : Γ ⊢[PRAAx] le V (two*(K*(S*d))*H) :=
    le_trans (le_trans (le_add_left V y) hV)
      (le_congr (.eqRefl _) (by ipra_ring) (mul_le_mul_left two (mul_le_mul_left K (mul_le_mul_right d hU))))
  exact le_congr (.eqRefl _) (by unfold perimeterBound; ipra_ring) (mul_le_mul_left two (add_le_add₂ a b))

/-- On the original selected rectangle any excluded occurrence has an
absolute signed weighted-pole fold of at most the chosen tolerance. -/
theorem exterior_box_tolerance (H Q N J S L U Rheight r K c B D T : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hK : Γ ⊢[PRAAx] le one K)
    (hL : Γ ⊢[PRAAx] le L (two*S)) (hU : Γ ⊢[PRAAx] le U (S*Rheight))
    (hH : Γ ⊢[PRAAx] le (cap J S U r) H) (hQ : Γ ⊢[PRAAx] le (S*rawDen r) Q)
    (hD : Γ ⊢[PRAAx] le one D) (hc : Γ ⊢[PRAAx] bounded c B D) (hT : Γ ⊢[PRAAx] le one T)
    (hN : Γ ⊢[PRAAx] le (minDegree H Q (perimeterBound Rheight) B T) N)
    (hM : Γ ⊢[PRAAx] le (minMesh N (perimeterBound Rheight) B T) K)
    (hbit : Γ ⊢[PRAAx] crossingBit J S L U r ≐ zero) :
    let d := rawDen r
    let s := K*(S*d)
    let l := K*(L*d)
    let u := K*(U*d)
    Γ ⊢[PRAAx] distanceBounded (rectangle horizontalF verticalF l zero (data J s u r c) (rowCount s l) (two*u))
      qzero one T := by
  let d := rawDen r
  let s := K*(S*d)
  let l := K*(L*d)
  let u := K*(U*d)
  let W := rowCount s l
  let V := two*u
  let result := distanceBounded (rectangle horizontalF verticalF l zero (data J s u r c) W V) qzero one T
  have hl : Γ ⊢[PRAAx] le l (two*s) :=
    le_congr (.eqRefl _) (by dsimp [s]; ipra_ring) (mul_le_mul_left K (mul_le_mul_right d hL))
  have xCap : Γ ⊢[PRAAx] l+W ≐ two*s := (eq_add_of_le hl).eqSymm
  have hw : Γ ⊢[PRAAx] le (l+W) (two*s) := le_congr xCap.eqSymm (.eqRefl _) (le_refl _)
  have hv : Γ ⊢[PRAAx] le (zero+V) (two*u) := le_congr (zero_add V).eqSymm (.eqRefl _) (le_refl _)
  have atCorner {Δ : List (Fm PTm n)} (embed : ∀ {A : Fm PTm n}, (Γ ⊢[PRAAx] A) → (Δ ⊢[PRAAx] A))
      (o : Rotation) (here : Δ ⊢[PRAAx] cornerGap o J S U r K l zero W V) :
      Δ ⊢[PRAAx] result := by
    have e := rectangle_congr (Γ := Δ) horizontalF verticalF (.eqRefl l) (.eqRefl zero)
      (scale_data J S U r K c) (.eqRefl W) (.eqRefl V)
    exact distance_congr e (.eqRefl _) (.eqRefl _) (.eqRefl _)
      (box_tolerance o H Q N J S U r K c B D l zero W V (perimeterBound Rheight) T
        (embed hS) (embed hK) (embed hH) (embed hQ) (embed hD) (embed hc) (embed hT)
        (embed (perimeter_payment S U Rheight r K l zero W V hU hw hv)) (embed hN) (embed hM) (embed hw) (embed hv) here)
  refine .orE (exterior_of_mask J S L U r hbit) ?_ ?_
  · exact atCorner (fun a => a.wk) .identity (exterior_left_gap J S L U r K l zero Prf.hyp0 (le_refl l))
  refine .orE Prf.hyp0 ?_ ?_
  · exact atCorner (fun a => a.wk.wk) .halfTurn
      (exterior_right_gap J S U r K (l+W) zero hS.wk.wk Prf.hyp0 hw.wk.wk)
  refine .orE Prf.hyp0 ?_ ?_
  · exact atCorner (fun a => a.wk.wk.wk) .clockwise (exterior_bottom_gap J S U r K l zero Prf.hyp0)
  · exact atCorner (fun a => a.wk.wk.wk) .counterclockwise
      (exterior_top_gap J S U r K l (zero+V) Prf.hyp0 hv.wk.wk.wk)

/-- The per-occurrence factor inherits every lower bound on the common
user refinement, even with repeated or nonreduced returned denominators. -/
theorem factor_ge (F R i : PTm n) (live : Γ ⊢[PRAAx] lt i (length R)) :
    Γ ⊢[PRAAx] le F (localFactor F R i) := by
  let d := rawDen (entry R i)
  let C := commonDenominator R
  let q := quo C d
  have hC := common_denominator_positive (Γ := Γ) R
  have e : Γ ⊢[PRAAx] C ≐ d*q :=
    eq_of_dvd' (Common.pos_of_one_le (raw_den_positive (entry R i))) (root_denominator_divides R i live)
  have hq : Γ ⊢[PRAAx] le one q := by
    refine .orE (zero_or_succ q) ?_ (Order.zero_lt_of_eq_succ Prf.hyp0)
    have z : (q ≐ zero) :: Γ ⊢[PRAAx] C ≐ zero :=
      e.wk.eqTrans ((congrMul (.eqRefl d) Prf.hyp0).eqTrans (mul_zero d))
    exact succ_ne_zero' _ (((Common.pos_of_one_le hC).wk).eqSymm.eqTrans z)
  exact le_congr (Common.mul_one_right F) (.eqRefl _) (mul_le_mul_left F hq)

/-- The exterior estimate on the actual report query arrays with the
same denominator refinement used for every interior square. -/
theorem common_mesh_exterior (p y h J S L U Rheight R i F H Q N B D T : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hL : Γ ⊢[PRAAx] le L (two*S))
    (hU : Γ ⊢[PRAAx] le U (S*Rheight)) (hF : Γ ⊢[PRAAx] le one F)
    (live : Γ ⊢[PRAAx] lt i (length R))
    (hH : Γ ⊢[PRAAx] le (cap J S U (entry R i)) H)
    (hQ : Γ ⊢[PRAAx] le (S*rawDen (entry R i)) Q)
    (hD : Γ ⊢[PRAAx] le one D)
    (hc : Γ ⊢[PRAAx] bounded (rootKernel p y h J (entry R i)) B D)
    (hT : Γ ⊢[PRAAx] le one T)
    (hN : Γ ⊢[PRAAx] le (minDegree H Q (perimeterBound Rheight) B T) N)
    (hM : Γ ⊢[PRAAx] le (minMesh N (perimeterBound Rheight) B T) F)
    (miss : Γ ⊢[PRAAx] crossingBit J S L U (entry R i) ≐ zero) :
    let A := F*commonDenominator R
    Γ ⊢[PRAAx] distanceBounded (originalPole p y h J (A*S) (A*L) (A*U) Rheight R i) qzero one T := by
  let A := F*commonDenominator R
  let K := localFactor F R i
  let r := entry R i
  let d := rawDen r
  let c := rootKernel p y h J r
  have hA := positive_product _ _ hF (common_denominator_positive R)
  have hAS := positive_product _ _ hA hS
  have hAL : Γ ⊢[PRAAx] le (A*L) (two*(A*S)) :=
    le_congr (.eqRefl _) (by ipra_ring) (mul_le_mul_left A hL)
  have hAU : Γ ⊢[PRAAx] le (A*U) ((A*S)*Rheight) :=
    le_congr (.eqRefl _) (by ipra_ring) (mul_le_mul_left A hU)
  have a := local_factor_correct F R i hF live
  have scale (z : PTm n) : Γ ⊢[PRAAx] A*z ≐ K*(z*d) :=
    (congrMul a.andE₂ (.eqRefl z)).eqTrans (by ipra_ring)
  have e_data : Γ ⊢[PRAAx] data J (A*S) (A*U) r c ≐ data J (K*(S*d)) (K*(U*d)) r c := by
    unfold data
    ipra_congr (pairT (pairT (var 0) (var 1)) (pairT (var 2) (var 3)) : PTm 4)
      with [.eqRefl J,scale S,scale U,.eqRefl _]
  have rows : Γ ⊢[PRAAx] rowCount (A*S) (A*L) ≐ rowCount (K*(S*d)) (K*(L*d)) :=
    congrMonus (congrMul (.eqRefl two) (scale S)) (scale L)
  have e := rectangle_congr horizontalF verticalF (scale L) (.eqRefl zero) e_data rows
    (congrMul (.eqRefl two) (scale U))
  have actual := original_constant_pole p y h J (A*S) (A*L) (A*U) Rheight R i hAS hAL hAU
  exact distance_congr (e.eqSymm.eqTrans actual) (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (exterior_box_tolerance H Q N J S L U Rheight r K c B D T hS a.andE₁ hL hU hH hQ hD hc hT hN
      (le_trans hM (factor_ge F R i live)) miss)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedExteriorRootFold
