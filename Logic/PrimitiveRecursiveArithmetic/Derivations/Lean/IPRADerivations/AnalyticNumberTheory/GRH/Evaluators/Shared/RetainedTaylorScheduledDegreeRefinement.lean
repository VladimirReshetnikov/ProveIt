import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.RetainedTaylorDegreeRefinement
import IPRADerivations.AnalyticNumberTheory.GRH.Certificates.Reports.RightGridVertexTranslation
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.OneSidedReportScaleTerms
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.RightLine.PrincipalRightGridFormula

/-!
# Compare two complete original Taylor schedules at a report vertex

Both the coefficient clock and the degree can grow. A cap on the scaled
coefficients at one common later clock supplies the only analytic input
to the comparison. The query and the two endpoint tables stay literal.
-/

set_option autoImplicit false
set_option maxHeartbeats 300000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedTaylorScheduledDegreeRefinement

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GeneratedExponentTables (block count)
open QuarticTaylorCoefficientProgram (anchor)
open QuarticTaylorBudgets (coefficientPrecisionFor termCountFor anchor_positive)
open RetainedTaylorDegreeBudget (magnitude innerNumerator outerNumerator blockSize radius_numerators)
open RetainedTaylorHornerRefinement (tableAt scheduled_evaluation_refinement)
open RetainedTaylorDegreeRefinement (common_clock_degree_refinement)
open NonprincipalTaylorCoefficientCauchy (cauchyBudget)
open NonprincipalExponentTaylorTable (scheduledTable)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open GaussianRationalHorner (canonical evaluate)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalDistanceOrder
  (distance_symmetric distance_triangle_same distance_radius_mono_den)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianEuclideanResidualRadius (coefficientBounds)
open GaussianRationalPolynomialDilation (dilated)
open GaussianRationalTravelScaling (radius)
open OneSidedReportScaleTerms (reportHT reportJT reportLT)
open PrincipalRightGridFormula (denominatorT firstT)
open QuadraticRightBoxGrid (centeredVertex)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- One coefficient clock above each literal scheduled clock. -/
def commonClock (q J k l : PTm n) : PTm n :=
  coefficientPrecisionFor q J k+coefficientPrecisionFor q J l

/-- The required bound at the outer disk, on the longer literal table
evaluated at the common later coefficient clock. -/
def outerBound (q b J k l : PTm n) : Fm PTm n :=
  coefficientBounds
    (dilated (tableAt q b J l (commonClock q J k l))
      (pred (termCountFor q J l)) (radius (outerNumerator J) (num 128)))
    (magnitude q J)

def comparisonBudget : PTm n := cauchyBudget+(one+cauchyBudget)

private theorem inner_gives_horner_radius (J z : PTm n)
    (hz : Γ ⊢[PRAAx] bounded z (innerNumerator J) (num 128)) :
    Γ ⊢[PRAAx] bounded z (succ (anchor J)) one := by
  have hp : Γ ⊢[PRAAx] le (innerNumerator J) (blockSize J) :=
    le_trans (le_succ_self _) (radius_numerators J).andE₂.andE₁
  have e : Γ ⊢[PRAAx] blockSize J ≐ num 128*anchor J :=
    congrMul (pw_numeral 2 7) (.eqRefl _)
  have g : Γ ⊢[PRAAx] le (innerNumerator J) ((succ (anchor J))*num 128) :=
    le_trans hp (le_congr (mul_comm _ _ |>.eqTrans e.eqSymm) (.eqRefl _)
      (mul_le_mul_right (num 128) (le_succ_self (anchor J))))
  exact bounded_radius_mono _ _ _ _ _ (Common.one_le_succ (num 127)) (le_refl one)
    (le_congr (Common.mul_one_right _).eqSymm (.eqRefl _) g) hz

/-- Changing the actual degree and coefficient schedules preserves the
original evaluation up to one uniform dyadic budget. -/
theorem scheduled_degree_refinement (q b J k l v z : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hb : Γ ⊢[PRAAx] lt b (count q))
    (hk : Γ ⊢[PRAAx] le (phasePrecisionFloor v) k) (hkl : Γ ⊢[PRAAx] le k l)
    (hCanon : Γ ⊢[PRAAx] canonical z) (hInner : Γ ⊢[PRAAx] bounded z (innerNumerator J) (num 128))
    (hOuter : Γ ⊢[PRAAx] outerBound q b J k l) :
    let T := entry (block q) b
    Γ ⊢[PRAAx] distanceBounded
      (evaluate (scheduledTable (sndT T) q (fstT T) J l) z)
      (evaluate (scheduledTable (sndT T) q (fstT T) J k) z) comparisonBudget (unit v) := by
  let s := commonClock q J k l
  let a := coefficientPrecisionFor q J k
  let b' := coefficientPrecisionFor q J l
  let D := unit v
  have hD : Γ ⊢[PRAAx] le one D := unit_positive v
  have hvs : Γ ⊢[PRAAx] le v (succ k) :=
    le_trans (le_add_right v (num 526)) (le_trans hk (le_succ_self k))
  have hz := inner_gives_horner_radius J z hInner
  have low := scheduled_evaluation_refinement q b J k s v z hq hb hk (le_add_right a b') hz
  have high := scheduled_evaluation_refinement q b J l s v z hq hb
    (le_trans hk hkl) (le_add_left b' a) hz
  have hd := common_clock_degree_refinement q b J k l s z hkl hCanon hInner hOuter
  have sameDen := distance_radius_mono_den hD (pw_le_pw_exp (le_succ_self one) hvs) hd
  exact distance_triangle_same _ _ _ cauchyBudget (one+cauchyBudget) D hD
    (distance_symmetric _ _ _ _ hD high)
    (distance_triangle_same _ _ _ one cauchyBudget D hD sameDen low)

private theorem inner_rescale (J : PTm n) :
    Γ ⊢[PRAAx] two*monus (num 64*anchor J) one ≐ innerNumerator J := by
  let A := anchor J
  let B := num 64*A
  let b := monus B one
  have hb : Γ ⊢[PRAAx] le one B :=
    Common.one_le_mul _ _ (Common.one_le_succ (num 63)) (anchor_positive J)
  have e : Γ ⊢[PRAAx] blockSize J ≐ two*b+two :=
    (congrMul (pw_numeral 2 7) (.eqRefl A)).eqTrans
      ((by dsimp only [B]; ipra_ring : Γ ⊢[PRAAx] num 128*A ≐ two*B).eqTrans
        ((congrMul (.eqRefl two) (eq_add_of_le hb)).eqTrans (by dsimp only [b]; ipra_ring)))
  exact ((congrMonus e (.eqRefl two)).eqTrans (add_monus _ _)).eqSymm

private theorem mesh_left (B L : PTm n) :
    Γ ⊢[PRAAx] le (B*(num 16*L)) (num 32*(B*(num 8*L+one))) := by
  have h : Γ ⊢[PRAAx] le (num 16*L) (num 32*(num 8*L+one)) :=
    le_of_eq_add (d := num 240*L+num 32) (by ipra_ring)
  exact le_congr (.eqRefl _) (by ipra_ring) (mul_le_mul_left B h)

/-- The scheduled degree comparison at the actual report mesh, with its
original active-index guards and the single scaled-coefficient premise. -/
theorem report_vertex_degree_refinement (q b x y D k l v i j : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hb : Γ ⊢[PRAAx] lt b (count q))
    (hk : Γ ⊢[PRAAx] le (phasePrecisionFloor v) k) (hkl : Γ ⊢[PRAAx] le k l)
    (hS : Γ ⊢[PRAAx] le one (denominatorT q (reportLT x) (reportHT y) D))
    (hl : Γ ⊢[PRAAx] le (firstT q (reportLT x) (reportHT y) D) i)
    (hi : Γ ⊢[PRAAx] le i (num 4*denominatorT q (reportLT x) (reportHT y) D))
    (hj : Γ ⊢[PRAAx] le j (two*(reportHT y*denominatorT q (reportLT x) (reportHT y) D)))
    (hOuter : Γ ⊢[PRAAx] outerBound q b (reportJT q y) k l) :
    let T := entry (block q) b
    let J := reportJT q y
    let S := denominatorT q (reportLT x) (reportHT y) D
    let z := centeredVertex J S (reportHT y) i j
    Γ ⊢[PRAAx] distanceBounded
      (evaluate (scheduledTable (sndT T) q (fstT T) J l) z)
      (evaluate (scheduledTable (sndT T) q (fstT T) J k) z) comparisonBudget (unit v) := by
  let L := reportLT x
  let H := reportHT y
  let J := reportJT q y
  let S := denominatorT q L H D
  let z := centeredVertex J S H i j
  have hleft : Γ ⊢[PRAAx] le S (num 32*i) :=
    le_trans (mesh_left _ L) (mul_le_mul_left (num 32) hl)
  have hHJ : Γ ⊢[PRAAx] le H J := le_trans (le_add_right H (num 10)) (le_add_right _ _)
  have hsz := RightGridVertexTranslation.centered_vertex_inner_disk J S H i j hS hleft hi hj
    (le_trans hHJ (le_add_right J (num 8)))
  have hCanon : Γ ⊢[PRAAx] canonical z :=
    GaussianRationalHorner.canonical_pair _ _
      (RationalNormalForm.normalize_well_formed _ _ hS) (RationalNormalForm.normalize_well_formed _ _ hS)
  let p := monus (num 64*anchor J) one
  have e : Γ ⊢[PRAAx] p*num 128 ≐ innerNumerator J*num 64 :=
    (by ipra_ring : Γ ⊢[PRAAx] p*num 128 ≐ (two*p)*num 64).eqTrans
      (congrMul (inner_rescale J) (.eqRefl _))
  have hInner : Γ ⊢[PRAAx] bounded z (innerNumerator J) (num 128) :=
    bounded_radius_mono _ _ _ _ _ (Common.one_le_succ (num 63)) (Common.one_le_succ (num 127))
      (le_congr e.eqSymm (.eqRefl _) (le_refl _)) hsz
  exact scheduled_degree_refinement q b J k l v z hq hb hk hkl hCanon hInner hOuter

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedTaylorScheduledDegreeRefinement
