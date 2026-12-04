import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Principal.CountedDiskPrincipalClearanceGrid
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianRationalLowerWithError

/-! The literal report's precision pays its signed certificate mesh
and leaves clearance at every node selected by the certificate. -/

set_option autoImplicit false
set_option maxHeartbeats 160000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskPrincipalMeshBudget

open_ipra
open LeanProofs.IPRA.Analysis
open CountedDiskPrincipalBoundaryGeometry (chart_query_radius)
open CountedDiskPrincipalClearanceGrid (mesh lip)
open CountedDiskPrincipalReportMargin (separationPrecision)
open CountedDiskPrincipalRootSeparation (separation_budget)
open CountedDiskPrincipalSourceClearance (clearanceDenominator)
open CountedDiskPrincipalSplitChart (reportSplitStage)
open CountedDiskPrincipalTaylorChart (vertexCenter vertexQuery vertex_query_readback)
open CountedDiskRetainedTaylorChart (chartPoint circleRadius)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radius_bounded)
open GaussianExponentialReference (unit_monotone)
open GaussianNameArithmetic (sum_distance)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianRationalHorner (positive_product)
open GaussianRationalLowerBounds (lower lower_congr)
open GaussianRationalMetric (bounded distanceBounded squaredTolerance comparison_of_cleared
  squared_tolerance_represents)
open GaussianRationalPowerDifference (distance_refl_zero)
open GaussianRationalRoundedPower (distance_mul_left)
open GaussianRootSchedule (binaryLength binary_length_correct)
open PrincipalTaylorPrescribedBudget (prescribedStage majorantBits majorant_caps prescribed_stage_eq)
open QuadraticRightBoxGrid (centeredVertex)
open QuarticTaylorCoefficientProgram (anchor)

variable {n : ℕ} {Γ : List (Fm PTm n)}

local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

def meshExponent (q J L : PTm n) : PTm n :=
  majorantBits q J*(num 13+num 11*(binaryLength (num 128*L)+num 5))

theorem report_stage (q J L : PTm n) :
    Γ ⊢[PRAAx] succ (reportSplitStage q J L) ≐
      majorantBits q J*(num 13+num 11*binaryLength (num 128*L))+num 4 := by
  have h : Γ ⊢[PRAAx] le one (prescribedStage q J L) :=
    le_trans Common.one_le_two (le_add_right two _)
  exact (Common.pos_of_one_le h).eqSymm.eqTrans (prescribed_stage_eq q J L)

/-- The left-neighborhood loss at a signed grid node costs five extra
separation bits. The original doubled stage still pays eight spare bits. -/
theorem exponent_reserve (q J L : PTm n) (hL : Γ ⊢[PRAAx] le one L) :
    Γ ⊢[PRAAx] le (meshExponent q J L+num 8) (two*succ (reportSplitStage q J L)) := by
  let g := binaryLength (num 128*L)
  let b := majorantBits q J
  have base : Γ ⊢[PRAAx] le (unit (num 7)) (unit g) := by
    have mul : Γ ⊢[PRAAx] le (num 128) (num 128*L) :=
      le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left (num 128) hL)
    exact le_trans (le_congr (pw_numeral 2 7).eqSymm (.eqRefl _) mul)
      (binary_length_correct _).andE₁
  have g7 : Γ ⊢[PRAAx] le (num 7) g :=
    Geometry.HypercubeSplit.exp_le_of_pw_le base
  have fit : Γ ⊢[PRAAx] le (num 13+num 11*(g+num 5)) (two*(num 13+num 11*g)) := by
    ipra_le 11*sl g7+35
  have both := add_le_add_right (num 8) (mul_le_mul_left b fit)
  refine le_congr (.eqRefl _) ?_ both
  exact (by ipra_ring : Γ ⊢[PRAAx] b*(two*(num 13+num 11*g))+num 8 ≐
    two*(b*(num 13+num 11*g)+num 4)).eqTrans (congrMul (.eqRefl two) (report_stage q J L).eqSymm)

/-- The actual mesh clock already dominates 2048 times the report
length. This does not increase the Taylor stage or the mesh. -/
theorem mesh_length_guard (q J L : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    let K := succ (reportSplitStage q J L)
    Γ ⊢[PRAAx] le (num 2048*L) (mesh q J K (clearanceDenominator q J L)) := by
  intro K
  let g := binaryLength (num 128*L)
  let b := majorantBits q J
  let D := clearanceDenominator q J L
  have hb : Γ ⊢[PRAAx] le one b :=
    le_trans (Common.one_le_succ (num 17)) (majorant_caps q J hq).andE₁
  have fit : Γ ⊢[PRAAx] le g (num 13+num 11*g) := by ipra_le 10*sl (zero_le g)+13
  have gK : Γ ⊢[PRAAx] le g K :=
    le_trans fit (le_congr (one_mul _) (report_stage q J L).eqSymm
      (le_trans (mul_le_mul_right (num 13+num 11*g) hb) (le_add_right _ _)))
  have g2K := le_trans gK (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right K Common.one_le_two))
  have use : Γ ⊢[PRAAx] le (num 128*L) D :=
    le_trans (binary_length_correct (num 128*L)).andE₁ (unit_monotone g2K)
  have paid := mul_le_mul_left (num 16) use
  have grow : Γ ⊢[PRAAx] le (num 16*D) (mesh q J K D) :=
    le_congr (congrMul (.eqRefl _) (Common.mul_one_right D)) (.eqRefl _)
      (mul_le_mul_left (num 16) (mul_le_mul_left D (Common.one_le_succ (lip q J K))))
  exact le_trans (le_congr (by ipra_ring) (.eqRefl _) paid) grow

/-- Nodes actually tested by the signed certificate lie at physical
distance at most 31/(1024 L) from the original active left vertex. -/
theorem eligible_query (q J L S H i j u : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le one L)
    (hS : Γ ⊢[PRAAx] le one S) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hj : Γ ⊢[PRAAx] le j (two*(H*S))) (hu : Γ ⊢[PRAAx] bounded u one one) :
    let M := mesh q J (succ (reportSplitStage q J L)) (clearanceDenominator q J L)
    let B := unit (separationPrecision L)
    let c := vertexCenter J S H j
    (Γ ⊢[PRAAx] distanceBounded (vertexQuery S i) u (M+B) (B*M)) →
    (Γ ⊢[PRAAx] bounded (chartPoint c u) (monus (num 16*anchor J) one) (num 16) ⋏
      distanceBounded (centeredVertex J S H i j) (chartPoint c u) (num 31) (num 1024*L)) := by
  intro M B c hn
  let w := vertexQuery S i
  let P := B*M
  let D := num 8*P
  have h8 := Common.one_le_succ (Γ := Γ) (num 7)
  have hB : Γ ⊢[PRAAx] le one B := unit_positive _
  have hM : Γ ⊢[PRAAx] le one M := le_trans (Common.one_le_succ (num 14))
    (CountedDiskPrincipalClearanceGrid.mesh_paid q J (succ (reportSplitStage q J L))
      (clearanceDenominator q J L) (unit_positive _)).andE₁
  have hP : Γ ⊢[PRAAx] le one P := positive_product _ _ hB hM
  have hD : Γ ⊢[PRAAx] le one D := positive_product _ _ h8 hP
  have h1024 : Γ ⊢[PRAAx] le one (num 1024*L) :=
    positive_product _ _ (Common.one_le_succ (num 1023)) hL
  have scale := distance_mul_left h8 hP (radius_bounded (num 15) (num 8) h8) hn
  have both : Γ ⊢[PRAAx] distanceBounded (chartPoint c w) (chartPoint c u) (num 15*(M+B)) D :=
    distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
      (sum_distance c c _ _ zero _ D hD (distance_refl_zero c D hD) scale)
  have big := mesh_length_guard q J L hq
  have short : Γ ⊢[PRAAx] le (num 1920*L) M := by
    have f : Γ ⊢[PRAAx] le (num 1920*L) (num 2048*L) := by ipra_le 128*sl (zero_le L)
    exact le_trans f big
  have cost : Γ ⊢[PRAAx] le ((num 15*(M+B))*(num 1024*L)) (num 31*D) := by
    have cap := separation_budget L hL
    dsimp only [D,P]
    ipra_le 240*𝔞 M*sl cap+8*𝔞 B*sl short
  have out := distance_radius_mono _ _ _ _ _ _ hD h1024 cost both
  exact .andI (chart_query_radius J S H j u hS hH hj hu)
    (distance_congr (vertex_query_readback J S H i j hS) (.eqRefl _) (.eqRefl _) (.eqRefl _) out)

/-- A rational observation within `1/D` of the literal scheduled source
pays the exact node test once it supplies the wider-box dyadic floor. -/
theorem node_lower_of_observation (q J L v P : PTm n) (hL : Γ ⊢[PRAAx] le one L)
    (hfloor : Γ ⊢[PRAAx] lower v one (unit (meshExponent q J L)))
    (herr : Γ ⊢[PRAAx] distanceBounded v P one (clearanceDenominator q J L)) :
    Γ ⊢[PRAAx] lower P (num 3) (clearanceDenominator q J L) := by
  let E := meshExponent q J L
  let B := unit E
  let D := clearanceDenominator q J L
  have hB : Γ ⊢[PRAAx] le one B := unit_positive E
  have hD : Γ ⊢[PRAAx] le one D := unit_positive _
  have bit : Γ ⊢[PRAAx] le (E+two) (E+num 8) := by ipra_le 6
  have pay : Γ ⊢[PRAAx] le (num 4*B) D := by
    have mul : Γ ⊢[PRAAx] (num 4*B) ≐ unit (E+two) :=
      (congrMul (pw_numeral 2 2).eqSymm (.eqRefl B)).eqTrans
        ((mul_comm (unit two) B).eqTrans (pw_add two E two).eqSymm)
    exact le_congr mul.eqSymm (.eqRefl _) (unit_monotone (le_trans bit (exponent_reserve q J L hL)))
  have small : Γ ⊢[PRAAx] RationalArgmin.rationalLE (squaredTolerance (num 4) D) (squaredTolerance one B) := by
    apply comparison_of_cleared _ _ _ _ (D*D) (B*B)
      (positive_product _ _ hD hD) (positive_product _ _ hB hB)
      (squared_tolerance_represents (num 4) D hD) (squared_tolerance_represents one B hB)
    exact le_congr (by ipra_ring) (by ipra_ring) (PhiLower.le_mul_mono pay pay)
  exact GaussianRationalLowerWithError.lower_after_error v P (num 3) one D (le_refl _) hD
    (lower_congr (.eqRefl _) (by ipra_ring) (.eqRefl _) (RationalArgmin.transitive small hfloor)) herr

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskPrincipalMeshBudget
