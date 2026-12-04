import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedExteriorRootFold
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.RetainedAtOneMachinTurn

/-! # The full-turn phase of a strictly interior root on the common mesh -/

set_option autoImplicit false
set_option maxHeartbeats 450000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedInteriorRootFold

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalHorner (qadd qmul qzero canonical qmul_canonical)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianRationalLinearProduct (qadd_zero_right)
open GaussianReciprocalHorner (qadd_commutative)
open GaussianNameArithmetic (sum_distance)
open GaussianRationalL1 (rawDen)
open GaussianCoefficientNameBounds (unit)
open RetainedPoleMeshTranslation (Rotation)
open RetainedPoleStripGeometry (cap left_strip_gap right_strip_gap bottom_strip_gap top_strip_gap)
open RetainedPoleBox (cornerGap box_tolerance)
open RetainedExteriorRootFold (scale_data perimeter_payment factor_ge)
open RetainedExteriorPoleTolerance (perimeterBound)
open RetainedRotatedPoleTolerance (minDegree minMesh)
open RetainedInteriorRootSquare (strictInterior centerX centerY center_bounds)
open RetainedInteriorRootTrim (squareLower squareUpper before after axis_fill trim_selected)
open RetainedInteriorWeightedPole (originalPole trimmedPole trimmedConstantPole horizontalF verticalF data)
open RetainedInteriorSquareReduction (centralSquare)
open RetainedInteriorCommonMesh (commonDenominator localFactor local_factor_correct common_mesh_pole_trim)
open CharacterMachinFullTurnName (fullTurnName)
open RetainedAtOneMachinTurn (square_against_machin_paid)
open RetainedRectangleResidueSampling (rootKernel)
open RetainedRectangleSubdivision (rectangle rectangle_congr)
open RetainedHorizontalContourGeometry (rowCount)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem right_zero (a : PTm n) (h : Γ ⊢[PRAAx] canonical a) :
    Γ ⊢[PRAAx] qadd qzero a ≐ a :=
  (qadd_commutative qzero a).eqTrans (qadd_zero_right a h)

/-- The four specific strips cut out of the report rectangle contribute
at most four copies of the shared tolerance. The literal center makes
up the fifth contribution. -/
theorem trimmed_constant_against_turn (J S L U Rheight r c K H Q N B D t z T : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hK : Γ ⊢[PRAAx] le one K)
    (hU : Γ ⊢[PRAAx] le U (S*Rheight))
    (hi : Γ ⊢[PRAAx] strictInterior J S L U r)
    (hH : Γ ⊢[PRAAx] le (cap J S U r) H)
    (hQ : Γ ⊢[PRAAx] le (S*rawDen r) Q)
    (hD : Γ ⊢[PRAAx] le one D)
    (hc : Γ ⊢[PRAAx] bounded (c) B D)
    (hT : Γ ⊢[PRAAx] le one T)
    (hN : Γ ⊢[PRAAx] le (minDegree H Q (perimeterBound Rheight) B T) N)
    (hM : Γ ⊢[PRAAx] le (minMesh N (perimeterBound Rheight) B T) K)
    (hm : Γ ⊢[PRAAx] le (num 36*B*T) K)
    (hp : Γ ⊢[PRAAx] le (num 30*B*T) (unit t)) :
    Γ ⊢[PRAAx] distanceBounded (trimmedConstantPole J S L U r c K)
      (qmul (c) (ap2 fullTurnName t z)) (num 5) T := by
  let d := rawDen r
  let s := K*(S*d)
  let u := K*(U*d)
  let f := K*(L*d)
  let X := centerX J S r
  let Y := centerY S U r
  let A := squareLower K X
  let x := squareUpper K X
  let b := squareUpper K Y
  let w := two*K
  let a₀ := before K (L*d) X
  let a₁ := after K X (two*(S*d))
  let b₀ := before K zero Y
  let b₁ := after K Y (two*(U*d))
  let box := rectangle (n := n) horizontalF verticalF
  let dat := data J s u r c
  let turn := qmul c (ap2 fullTurnName t z)
  have loc := center_bounds J S L U r hS hi
  have hx := axis_fill K (L*d) X (two*(S*d)) loc.andE₁ loc.andE₂.andE₁
  have hy := axis_fill K zero Y (two*(U*d)) loc.andE₂.andE₂.andE₁ loc.andE₂.andE₂.andE₂
  have left : Γ ⊢[PRAAx] f+a₀ ≐ A := hx.andE₁
  have right : Γ ⊢[PRAAx] x+a₁ ≐ two*s := hx.andE₂.andE₂.andE₁.eqTrans (by dsimp [s]; ipra_ring)
  have top : Γ ⊢[PRAAx] b+b₁ ≐ two*u := hy.andE₂.andE₂.andE₁.eqTrans (by dsimp [u]; ipra_ring)
  have bottom : Γ ⊢[PRAAx] zero+b₀ ≐ squareLower K Y :=
    (congrAdd (mul_zero K) (.eqRefl b₀)).eqSymm.eqTrans hy.andE₁
  have ax : Γ ⊢[PRAAx] le (A+w) (two*s) :=
    le_trans (le_congr hx.andE₂.andE₁.eqSymm (.eqRefl _) (le_refl x))
      (le_congr (.eqRefl _) right (le_add_right x a₁))
  have byy : Γ ⊢[PRAAx] le (squareLower K Y) b :=
    le_congr (.eqRefl _) hy.andE₂.andE₁ (le_add_right _ w)
  have bych : Γ ⊢[PRAAx] le (zero+b₀) (two*u) :=
    le_trans (le_congr bottom.eqSymm (.eqRefl _) byy)
      (le_congr (.eqRefl _) top (le_add_right b b₁))
  have horizon : Γ ⊢[PRAAx] le (zero+two*u) (two*u) :=
    le_congr (zero_add _).eqSymm (.eqRefl _) (le_refl _)
  have each (o : Rotation) (a e W V : PTm n)
      (hw : Γ ⊢[PRAAx] le (a+W) (two*s)) (hv : Γ ⊢[PRAAx] le (e+V) (two*u))
      (g : Γ ⊢[PRAAx] cornerGap o J S U r K a e W V) :
      Γ ⊢[PRAAx] distanceBounded (box a e dat W V) qzero one T := by
    have eq := rectangle_congr (Γ := Γ) horizontalF verticalF (.eqRefl a) (.eqRefl e)
      (scale_data J S U r K c) (.eqRefl W) (.eqRefl V)
    exact distance_congr eq (.eqRefl _) (.eqRefl _) (.eqRefl _)
      (box_tolerance o H Q N J S U r K c B D a e W V (perimeterBound Rheight) T
        hS hK hH hQ hD hc hT (perimeter_payment S U Rheight r K a e W V hU hw hv) hN hM hw hv g)
  have E₀ := each .halfTurn f zero a₀ (two*u)
    (le_trans (le_congr left.eqSymm (.eqRefl _) (le_refl A)) (le_trans (le_add_right A w) ax)) horizon
    (left_strip_gap J S L U r K (f+a₀) zero hS hi (le_congr left.eqSymm (.eqRefl _) (le_refl A)))
  have E₁ := each .counterclockwise A zero w b₀ ax bych
    (bottom_strip_gap J S L U r K A (zero+b₀) hS hi
      (le_congr bottom.eqSymm (.eqRefl _) (le_refl (squareLower K Y))))
  have E₂ := square_against_machin_paid J S L U r K c B D t z T hS hK hi hD hc hT hm hp
  have E₃ := each .clockwise A b w b₁ ax (le_congr top.eqSymm (.eqRefl _) (le_refl _))
    (top_strip_gap J S L U r K A b hi (le_refl _))
  have E₄ := each .identity x zero a₁ (two*u) (le_congr right.eqSymm (.eqRefl _) (le_refl _)) horizon
    (right_strip_gap J S L U r K x zero hi (le_refl _))
  have canon := qmul_canonical (Γ := Γ) c (ap2 fullTurnName t z)
  have zeroR := qadd_zero_right turn canon
  have zeroL := right_zero turn canon
  have clean := (GaussianRationalSyntheticDivision.qadd_congr (.eqRefl qzero)
    ((GaussianRationalSyntheticDivision.qadd_congr
      ((GaussianRationalSyntheticDivision.qadd_congr (.eqRefl qzero) zeroR).eqTrans zeroL)
      (.eqRefl qzero)).eqTrans zeroR)).eqTrans zeroL
  have s₂ := sum_distance _ _ _ _ _ _ _ hT E₂ E₃
  have s₁ := sum_distance _ _ _ _ _ _ _ hT E₁ s₂
  have s₄ := sum_distance _ _ _ _ _ _ _ hT s₁ E₄
  have s₀ := sum_distance _ _ _ _ _ _ _ hT E₀ s₄
  exact distance_congr (.eqRefl _) clean (by ipra_ring) (.eqRefl _) s₀

/-- On a prescribed rational rectangle, a strictly interior pole with
any fixed residue contributes that residue times the named full turn. -/
theorem constant_rectangle_against_turn (J S L U Rheight r c K H Q N B D t z T : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hK : Γ ⊢[PRAAx] le one K)
    (hU : Γ ⊢[PRAAx] le U (S*Rheight))
    (hi : Γ ⊢[PRAAx] strictInterior J S L U r)
    (hH : Γ ⊢[PRAAx] le (cap J S U r) H)
    (hQ : Γ ⊢[PRAAx] le (S*rawDen r) Q)
    (hD : Γ ⊢[PRAAx] le one D) (hc : Γ ⊢[PRAAx] bounded c B D)
    (hT : Γ ⊢[PRAAx] le one T)
    (hN : Γ ⊢[PRAAx] le (minDegree H Q (perimeterBound Rheight) B T) N)
    (hM : Γ ⊢[PRAAx] le (minMesh N (perimeterBound Rheight) B T) K)
    (hm : Γ ⊢[PRAAx] le (num 36*B*T) K)
    (hp : Γ ⊢[PRAAx] le (num 30*B*T) (unit t)) :
    let d := rawDen r
    let s := K*(S*d)
    let l := K*(L*d)
    let u := K*(U*d)
    Γ ⊢[PRAAx] distanceBounded
      (rectangle horizontalF verticalF l zero (data J s u r c) (rowCount s l) (two*u))
      (qmul c (ap2 fullTurnName t z)) (num 5) T :=
  distance_congr (trim_selected horizontalF verticalF
    (data J (K*(S*rawDen r)) (K*(U*rawDen r)) r c) J S L U r K hS hi).eqSymm
    (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (trimmed_constant_against_turn J S L U Rheight r c K H Q N B D t z T
      hS hK hU hi hH hQ hD hc hT hN hM hm hp)

/-- The retained root-kernel coefficient is a special case of constant-pole winding. -/
theorem trimmed_against_turn (p y h J S L U Rheight R i K H Q N B D t z T : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hK : Γ ⊢[PRAAx] le one K)
    (hU : Γ ⊢[PRAAx] le U (S*Rheight))
    (hi : Γ ⊢[PRAAx] strictInterior J S L U (entry R i))
    (hH : Γ ⊢[PRAAx] le (cap J S U (entry R i)) H)
    (hQ : Γ ⊢[PRAAx] le (S*rawDen (entry R i)) Q)
    (hD : Γ ⊢[PRAAx] le one D)
    (hc : Γ ⊢[PRAAx] bounded (rootKernel p y h J (entry R i)) B D)
    (hT : Γ ⊢[PRAAx] le one T)
    (hN : Γ ⊢[PRAAx] le (minDegree H Q (perimeterBound Rheight) B T) N)
    (hM : Γ ⊢[PRAAx] le (minMesh N (perimeterBound Rheight) B T) K)
    (hm : Γ ⊢[PRAAx] le (num 36*B*T) K)
    (hp : Γ ⊢[PRAAx] le (num 30*B*T) (unit t)) :
    Γ ⊢[PRAAx] distanceBounded (trimmedPole p y h J S L U R i K)
      (qmul (rootKernel p y h J (entry R i)) (ap2 fullTurnName t z)) (num 5) T :=
  trimmed_constant_against_turn J S L U Rheight (entry R i) (rootKernel p y h J (entry R i)) K H Q N B D t z T
    hS hK hU hi hH hQ hD hc hT hN hM hm hp

/-- The actual selected query arrays and original root-kernel coefficient
carry the full-turn contribution on the one mesh shared by all roots. -/
theorem common_mesh_interior (p y h J S L U Rheight R i F H Q N B D t z T : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hL : Γ ⊢[PRAAx] le L (two*S))
    (hU : Γ ⊢[PRAAx] le U (S*Rheight)) (hF : Γ ⊢[PRAAx] le one F)
    (live : Γ ⊢[PRAAx] lt i (length R))
    (hi : Γ ⊢[PRAAx] strictInterior J S L U (entry R i))
    (hH : Γ ⊢[PRAAx] le (cap J S U (entry R i)) H)
    (hQ : Γ ⊢[PRAAx] le (S*rawDen (entry R i)) Q)
    (hD : Γ ⊢[PRAAx] le one D)
    (hc : Γ ⊢[PRAAx] bounded (rootKernel p y h J (entry R i)) B D)
    (hT : Γ ⊢[PRAAx] le one T)
    (hN : Γ ⊢[PRAAx] le (minDegree H Q (perimeterBound Rheight) B T) N)
    (hM : Γ ⊢[PRAAx] le (minMesh N (perimeterBound Rheight) B T) F)
    (hm : Γ ⊢[PRAAx] le (num 36*B*T) F)
    (hp : Γ ⊢[PRAAx] le (num 30*B*T) (unit t)) :
    let A := F*commonDenominator R
    Γ ⊢[PRAAx] distanceBounded (originalPole p y h J (A*S) (A*L) (A*U) Rheight R i)
      (qmul (rootKernel p y h J (entry R i)) (ap2 fullTurnName t z)) (num 5) T := by
  let K := localFactor F R i
  have ge := factor_ge F R i live
  have k := local_factor_correct F R i hF live
  exact distance_congr (common_mesh_pole_trim p y h J S L U Rheight R i F hS hL hU hF live hi).eqSymm
    (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (trimmed_against_turn p y h J S L U Rheight R i K H Q N B D t z T
      hS k.andE₁ hU hi hH hQ hD hc hT hN (le_trans hM ge) (le_trans hm ge) hp)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedInteriorRootFold
