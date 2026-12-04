import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedInteriorRegularRows
import IPRADerivations.Analysis.Polynomials.RootFinding.Adequacy.GaussianRootSchedule

/-! # Signed tolerance for the original regular column of a strict interior root -/

set_option autoImplicit false
set_option maxHeartbeats 450000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedInteriorRegularTolerance

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalHorner (qzero positive_product)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalSyntheticDivision (quotient_length quotient_canonical)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRootSchedule (binaryLength binary_length_correct)
open RetainedHalfPlanePoleDisk (contraction_num_positive)
open RetainedInteriorRegularCells (storedRegular rootPoint)
open RetainedHorizontalContourClearance (heightGuard rootGapDenominator)
open RetainedVerticalContourClearance (realGuard real_guard_at realGapNumerator)
open RetainedKernelPolynomialComparison (reciprocalDepth)
open RetainedKernelPolynomialBuffer (degree)
open RetainedPolynomialContourFold (meshFloor)
open RetainedRegularColumnTolerance (actual_regular_tolerance)
open RetainedRegularContourColumns (regularColumn)
open RetainedInteriorRegularRows (Inputs cost bottom_range top_range right_range_of_local_clearance left_range)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

def regularDegree (p B H : PTm n) : PTm n := pred (degree p B (H+two) (H+num 3))

def regularPrecision (y h E H V : PTm n) : PTm n :=
  binaryLength ((num 4*(H+one))*cost y h E*(two*V))

def regularMeshFloor (p B H y h J r V : PTm n) : PTm n :=
  meshFloor (storedRegular p B H y h J r) (regularDegree p B H) H (two*V)

theorem stored_length (p B H y h J r : PTm n) :
    Γ ⊢[PRAAx] length (storedRegular p B H y h J r) ≐ succ (regularDegree p B H) := by
  let cap := H+num 3
  let N := degree p B (H+two) cap
  have hC := contraction_num_positive (Γ := Γ) cap (num 4) (Common.one_le_succ (num 3))
  have hR : Γ ⊢[PRAAx] le one (reciprocalDepth p cap) :=
    positive_product _ _ (positive_product _ _ (Common.one_le_succ (num 7)) hC) (unit_positive p)
  have hN : Γ ⊢[PRAAx] le one N := le_trans hR (le_add_left _ _)
  exact (quotient_length _ (rootPoint J r) N).eqTrans (Common.pos_of_one_le hN)

/-- The payment depends on fixed kernel parameters and the original
returned clearance, so the precision can be chosen before refining the mesh. -/
theorem precision_paid (p y h E H V G : PTm n)
    (hG : Γ ⊢[PRAAx] le one G)
    (hp : Γ ⊢[PRAAx] le (regularPrecision y h E H V) p) :
    Γ ⊢[PRAAx] le ((num 4*(H+one))*cost y h E*(two*V)) (G*unit p) := by
  let N := (num 4*(H+one))*cost y h E*(two*V)
  exact le_trans (binary_length_correct N).andE₁
    (le_trans (GaussianExponentialReference.unit_monotone hp)
      (le_congr (one_mul (unit p)) (.eqRefl _) (mul_le_mul_right (unit p) hG)))

/-- The four original arrays satisfy the signed tolerance on the same
selected rectangle at the explicit kernel precision and mesh floor. -/
theorem original_interior_regular_tolerance_of_local_clearance
    (p K B y h J S₀ L₀ U₀ H R i S L U Hg G E V : PTm n)
    (g : Inputs Γ p K B y h J S₀ L₀ U₀ H R i S L U G E)
    (live : Γ ⊢[PRAAx] lt i (length R))
    (window : Γ ⊢[PRAAx] le U (S*Hg))
    (cb : Γ ⊢[PRAAx] heightGuard R S zero U G E)
    (ct : Γ ⊢[PRAAx] heightGuard R S U zero G E)
    (cr : Γ ⊢[PRAAx] le (G*rootGapDenominator S (entry R i))
      (E*realGapNumerator J (two*S) S (entry R i)))
    (cl : Γ ⊢[PRAAx] realGuard R J L S G E)
    (hV : Γ ⊢[PRAAx] le one V)
    (hp : Γ ⊢[PRAAx] le (regularPrecision y h E H V) p)
    (hm : Γ ⊢[PRAAx] le (regularMeshFloor p B H y h J (entry R i) V) S) :
    Γ ⊢[PRAAx] distanceBounded (regularColumn K y h J S L U Hg R i) qzero one V := by
  let C := storedRegular p B H y h J (entry R i)
  let N := regularDegree p B H
  exact actual_regular_tolerance K y h J S L U Hg H R i C N (cost y h E) (G*unit p) V
    (stored_length p B H y h J (entry R i)) (quotient_canonical _ _ _)
    g.mesh_positive g.mesh_width g.mesh_left g.mesh_height
    (positive_product _ _ g.numerator_positive (unit_positive p)) hV
    (precision_paid p y h E H V G g.numerator_positive hp) hm
    (bottom_range p K B y h J S₀ L₀ U₀ H R i S L U G E g live cb)
    (top_range p K B y h J S₀ L₀ U₀ H R i S L U G E g live ct)
    (right_range_of_local_clearance p K B y h J S₀ L₀ U₀ H R i S L U Hg G E g window cr)
    (left_range p K B y h J S₀ L₀ U₀ H R i S L U G E g live cl)

theorem original_interior_regular_tolerance
    (p K B y h J S₀ L₀ U₀ H R i S L U Hg G E V : PTm n)
    (g : Inputs Γ p K B y h J S₀ L₀ U₀ H R i S L U G E)
    (live : Γ ⊢[PRAAx] lt i (length R))
    (window : Γ ⊢[PRAAx] le U (S*Hg))
    (cb : Γ ⊢[PRAAx] heightGuard R S zero U G E)
    (ct : Γ ⊢[PRAAx] heightGuard R S U zero G E)
    (cr : Γ ⊢[PRAAx] realGuard R J (two*S) S G E)
    (cl : Γ ⊢[PRAAx] realGuard R J L S G E)
    (hV : Γ ⊢[PRAAx] le one V)
    (hp : Γ ⊢[PRAAx] le (regularPrecision y h E H V) p)
    (hm : Γ ⊢[PRAAx] le (regularMeshFloor p B H y h J (entry R i) V) S) :
    Γ ⊢[PRAAx] distanceBounded (regularColumn K y h J S L U Hg R i) qzero one V :=
  original_interior_regular_tolerance_of_local_clearance p K B y h J S₀ L₀ U₀ H R i S L U Hg G E V
    g live window cb ct (real_guard_at R J (two*S) S G E i cr live) cl hV hp hm

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedInteriorRegularTolerance
