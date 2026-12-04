import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedInteriorRootFold
import IPRADerivations.Analysis.Polynomials.RootFinding.Adequacy.GaussianRootSchedule

/-! # One concrete contour mesh and phase clock for the exact residue mask -/

set_option autoImplicit false
set_option maxHeartbeats 320000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRootPhaseSchedule

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalHorner (qmul qzero positive_product)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_left)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianRationalL1 (rawDen)
open GaussianCoefficientNameBounds (unit)
open GaussianRootSchedule (binaryLength binary_length_correct)
open RetainedInteriorRootSquare (strictInterior)
open RetainedInteriorCommonMesh (commonDenominator)
open RetainedInteriorWeightedPole (originalPole)
open RetainedPoleStripGeometry (cap)
open RetainedExteriorRootFold (common_mesh_exterior)
open RetainedInteriorRootFold (common_mesh_interior)
open RetainedExteriorPoleTolerance (perimeterBound)
open RetainedRotatedPoleTolerance (minDegree minMesh)
open RetainedRectangleRootSelection (crossingBit crossing_bit_cases)
open RetainedRectangleResidueSampling (rootKernel residueRow residue_row_selected residue_row_rejected)
open CharacterMachinFullTurnName (fullTurnName)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

def phaseBudget (V : PTm n) : PTm n := num 5*V

def degree (H Q Rheight B V : PTm n) : PTm n :=
  minDegree H Q (perimeterBound Rheight) B (phaseBudget V)

/-- The independent reserve lets another contour estimate increase the
same mesh while keeping the root branch and residue mask fixed. -/
def refinement (H Q Rheight B V reserve : PTm n) : PTm n :=
  succ ((minMesh (degree H Q Rheight B V) (perimeterBound Rheight) B (phaseBudget V)
    + num 36*B*phaseBudget V)+reserve)

def clock (B V : PTm n) : PTm n := binaryLength (num 30*B*phaseBudget V)

theorem refinement_positive (H Q Rheight B V reserve : PTm n) :
    Γ ⊢[PRAAx] le one (refinement H Q Rheight B V reserve) :=
  Common.one_le_succ _

theorem reserve_paid (H Q Rheight B V reserve : PTm n) :
    Γ ⊢[PRAAx] le reserve (refinement H Q Rheight B V reserve) :=
  le_trans (le_add_left _ _) (le_succ_self _)

theorem mesh_paid (H Q Rheight B V reserve : PTm n) :
    Γ ⊢[PRAAx] le (minMesh (degree H Q Rheight B V) (perimeterBound Rheight) B (phaseBudget V))
      (refinement H Q Rheight B V reserve) :=
  le_trans (le_trans (le_add_right _ _) (le_add_right _ _)) (le_succ_self _)

theorem square_paid (H Q Rheight B V reserve : PTm n) :
    Γ ⊢[PRAAx] le (num 36*B*phaseBudget V) (refinement H Q Rheight B V reserve) :=
  le_trans (le_trans (le_add_left _ _) (le_add_right _ _)) (le_succ_self _)

theorem phase_paid (B V : PTm n) :
    Γ ⊢[PRAAx] le (num 30*B*phaseBudget V) (unit (clock B V)) :=
  (binary_length_correct _).andE₁

/-- A live returned occurrence contributes exactly the scheduled
residue row times the Machin full turn within the shared mesh allowance.
The mask is the same literal closed test as in the original residue fold. -/
theorem common_mesh_phase (p y h J S L U Rheight R i F H Q N B D t z V : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hL : Γ ⊢[PRAAx] le L (two*S))
    (hU : Γ ⊢[PRAAx] le U (S*Rheight)) (hF : Γ ⊢[PRAAx] le one F)
    (live : Γ ⊢[PRAAx] lt i (length R))
    (hH : Γ ⊢[PRAAx] le (cap J S U (entry R i)) H)
    (hQ : Γ ⊢[PRAAx] le (S*rawDen (entry R i)) Q)
    (hD : Γ ⊢[PRAAx] le one D)
    (hc : Γ ⊢[PRAAx] bounded (rootKernel p y h J (entry R i)) B D)
    (hV : Γ ⊢[PRAAx] le one V)
    (hN : Γ ⊢[PRAAx] le (degree H Q Rheight B V) N)
    (hM : Γ ⊢[PRAAx] le (minMesh N (perimeterBound Rheight) B (phaseBudget V)) F)
    (hm : Γ ⊢[PRAAx] le (num 36*B*phaseBudget V) F)
    (hp : Γ ⊢[PRAAx] le (num 30*B*phaseBudget V) (unit t))
    (strict : Γ ⊢[PRAAx] (crossingBit J S L U (entry R i) ≐ one) ⟶ strictInterior J S L U (entry R i)) :
    let A := F*commonDenominator R
    Γ ⊢[PRAAx] distanceBounded (originalPole p y h J (A*S) (A*L) (A*U) Rheight R i)
      (qmul (residueRow p y h J S L U (entry R i)) (ap2 fullTurnName t z)) one V := by
  let A := F*commonDenominator R
  let r := entry R i
  let target := qmul (residueRow p y h J S L U r) (ap2 fullTurnName t z)
  let actual := originalPole p y h J (A*S) (A*L) (A*U) Rheight R i
  let T := phaseBudget V
  have five : Γ ⊢[PRAAx] le one (num 5) := Common.one_le_succ (num 4)
  have hT : Γ ⊢[PRAAx] le one T := positive_product _ _ five hV
  have allow : Γ ⊢[PRAAx] le (one*V) (one*T) :=
    le_congr (one_mul V).eqSymm (one_mul T).eqSymm (le_congr (one_mul V) (.eqRefl _) (mul_le_mul_right V five))
  have allow' : Γ ⊢[PRAAx] le (num 5*V) (one*T) :=
    le_congr (.eqRefl _) (one_mul T).eqSymm (le_refl _)
  refine .orE (crossing_bit_cases J S L U r) ?_ ?_
  · have miss : (crossingBit J S L U r ≐ zero) :: Γ ⊢[PRAAx] crossingBit J S L U r ≐ zero := .hyp0
    have e : _ ⊢[PRAAx] target ≐ qzero :=
      (qmul_congr (residue_row_rejected p y h J S L U r miss) (.eqRefl _)).eqTrans (qmul_zero_left _)
    have d := common_mesh_exterior p y h J S L U Rheight R i F H Q N B D T
      hS.wk hL.wk hU.wk hF.wk live.wk hH.wk hQ.wk hD.wk hc.wk hT.wk hN.wk hM.wk miss
    exact distance_congr (.eqRefl _) e.eqSymm (.eqRefl _) (.eqRefl _)
      (distance_radius_mono actual qzero one T one V hT.wk hV.wk allow.wk d)
  · have hit : (crossingBit J S L U r ≐ one) :: Γ ⊢[PRAAx] crossingBit J S L U r ≐ one := .hyp0
    have e : _ ⊢[PRAAx] target ≐ qmul (rootKernel p y h J r) (ap2 fullTurnName t z) :=
      qmul_congr (residue_row_selected p y h J S L U r hit) (.eqRefl _)
    have d := common_mesh_interior p y h J S L U Rheight R i F H Q N B D t z T
      hS.wk hL.wk hU.wk hF.wk live.wk (.impE strict.wk hit) hH.wk hQ.wk hD.wk hc.wk hT.wk hN.wk hM.wk hm.wk hp.wk
    exact distance_congr (.eqRefl _) e.eqSymm (.eqRefl _) (.eqRefl _)
      (distance_radius_mono actual _ (num 5) T one V hT.wk hV.wk allow'.wk d)

/-- The same primitive-recursive refinement and phase clock are usable
for every live returned occurrence with the shared caps. -/
theorem scheduled_common_mesh_phase (p y h J S L U Rheight R i H Q B D z V reserve : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hL : Γ ⊢[PRAAx] le L (two*S))
    (hU : Γ ⊢[PRAAx] le U (S*Rheight))
    (live : Γ ⊢[PRAAx] lt i (length R))
    (hH : Γ ⊢[PRAAx] le (cap J S U (entry R i)) H)
    (hQ : Γ ⊢[PRAAx] le (S*rawDen (entry R i)) Q)
    (hD : Γ ⊢[PRAAx] le one D)
    (hc : Γ ⊢[PRAAx] bounded (rootKernel p y h J (entry R i)) B D)
    (hV : Γ ⊢[PRAAx] le one V)
    (strict : Γ ⊢[PRAAx] (crossingBit J S L U (entry R i) ≐ one) ⟶ strictInterior J S L U (entry R i)) :
    let A := refinement H Q Rheight B V reserve*commonDenominator R
    Γ ⊢[PRAAx] distanceBounded (originalPole p y h J (A*S) (A*L) (A*U) Rheight R i)
      (qmul (residueRow p y h J S L U (entry R i)) (ap2 fullTurnName (clock B V) z)) one V :=
  common_mesh_phase p y h J S L U Rheight R i (refinement H Q Rheight B V reserve)
    H Q (degree H Q Rheight B V) B D (clock B V) z V hS hL hU (refinement_positive H Q Rheight B V reserve)
    live hH hQ hD hc hV (le_refl _) (mesh_paid H Q Rheight B V reserve) (square_paid H Q Rheight B V reserve)
    (phase_paid B V) strict

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRootPhaseSchedule
