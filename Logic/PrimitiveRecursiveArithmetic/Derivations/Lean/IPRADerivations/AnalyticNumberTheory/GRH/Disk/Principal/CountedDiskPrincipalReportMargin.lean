import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Principal.CountedDiskPrincipalTaylorChart
import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Certificates.CountedDiskMarginArithmetic
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Taylor.PrincipalTaylorActiveAcceptance

/-! The counted root and remainder estimates for a certified
reference give the original principal raw margin on the left part
of the report. -/

set_option autoImplicit false
set_option maxHeartbeats 240000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskPrincipalReportMargin

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open CountedDiskBlaschkeCount (rootRadii)
open CountedDiskBlaschkeFactorization (linearProduct)
open CountedDiskBlaschkeRemainderPolynomial (remainderBuffer)
open CountedDiskMarginArithmetic (original_polynomial_margin)
open CountedDiskPrincipalTaylorChart (chartTable vertexCenter vertexQuery vertex_query_bound vertex_value)
open CountedDiskRationalBlaschkeProduct (rootGuard)
open CountedGridResolutionTerm (precisionExponentT resolutionT)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric)
open GaussianRationalHorner (evaluate qmul positive_product)
open GaussianRationalLowerBounds (lower lower_congr)
open GaussianRationalLowerWithError (lower_after_error)
open GaussianRationalMetric (comparison_of_cleared distanceBounded squaredTolerance squared_tolerance_represents)
open GaussianRootSchedule (binaryLength binary_length_correct)
open GeneratedVertexNormSamples (principalValue)
open PrincipalRightGridFormula (denominatorT denominator_positive firstT denominator_le_of_active)
open PrincipalTaylorActiveAgreement (sample scorer_vertex)
open PrincipalTaylorPrescribedBudget (majorantBits prescribedStage)
open QuadraticRightBoxGrid (centeredVertex)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def separationPrecision (L : PTm n) : PTm n := pred (binaryLength (num 128*L))

/-- The finite hypotheses are on one exactly factored reference
polynomial, including its selected root list and quotient. -/
structure CountedMargin (Γ : List (Fm PTm n)) (P z β δ C R d N : PTm n) : Prop where
  quotientLength : Γ ⊢[PRAAx] length C ≐ succ d
  rootRadii : Γ ⊢[PRAAx] rootRadii R N
  rootSeparation : Γ ⊢[PRAAx] rootGuard R N z (unit δ)
  rootCount : Γ ⊢[PRAAx] le N (num 11*β)
  remainderLower : Γ ⊢[PRAAx] lower (evaluate (remainderBuffer C R d N) z) one (unit (num 13*β))
  factorization : Γ ⊢[PRAAx] evaluate P z ≐ qmul (evaluate C z) (linearProduct R N z)

private theorem separation_succ (L : PTm n) (hL : Γ ⊢[PRAAx] le one L) :
    Γ ⊢[PRAAx] succ (separationPrecision L) ≐ binaryLength (num 128*L) := by
  have t128 : Γ ⊢[PRAAx] le two (num 128) := le_of_eq_add (d := num 126) (by ipra_ring)
  have tL : Γ ⊢[PRAAx] le two (num 128*L) :=
    le_trans t128 (le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left (num 128) hL))
  have paid : Γ ⊢[PRAAx] le (unit one) (unit (binaryLength (num 128*L))) :=
    le_trans (le_congr (Common.pw_one two).eqSymm (.eqRefl _) tL) (binary_length_correct _).andE₁
  exact (Common.pos_of_one_le (Geometry.HypercubeSplit.exp_le_of_pw_le paid)).eqSymm

/-- The exponent in the generic counted-root theorem is exactly the
original resolution exponent at the predecessor of the report's
separation precision. -/
theorem counted_exponent (q J L : PTm n) (hL : Γ ⊢[PRAAx] le one L) :
    Γ ⊢[PRAAx] majorantBits q J*(num 13+num 11*succ (separationPrecision L)) ≐
      precisionExponentT q L (J+num 8) :=
  congrMul (.eqRefl _) (congrAdd (.eqRefl _) (congrMul (.eqRefl _) (separation_succ L hL)))

private theorem pay_reference (v q J L : PTm n)
    (h : Γ ⊢[PRAAx] lower v one (unit (precisionExponentT q L (J+num 8)))) :
    Γ ⊢[PRAAx] lower v (num 23+num 7+two) (num 16*resolutionT q L (J+num 8)) := by
  let E := precisionExponentT q L (J+num 8)
  let B := unit E
  let D := resolutionT q L (J+num 8)
  let T := num 16*D
  have bPos := unit_positive (Γ := Γ) E
  have tPos : Γ ⊢[PRAAx] le one T :=
    positive_product _ _ (Common.one_le_succ (num 15)) (unit_positive (succ E))
  have d : Γ ⊢[PRAAx] D ≐ B*two := pw_succ two E
  have enough : Γ ⊢[PRAAx] le ((num 23+num 7+two)*B) (one*T) := by
    have cap : Γ ⊢[PRAAx] le (num 23+num 7+two) (num 32) := le_of_eq_add (d := zero) (by ipra_ring)
    have eq : Γ ⊢[PRAAx] num 32*B ≐ one*T :=
      (by ipra_ring : Γ ⊢[PRAAx] num 32*B ≐ one*(num 16*(B*two))).eqTrans
        (congrMul (.eqRefl one) (congrMul (.eqRefl (num 16)) d.eqSymm))
    exact le_congr (.eqRefl _) eq (mul_le_mul_right B cap)
  have cmp : Γ ⊢[PRAAx] RationalArgmin.rationalLE (squaredTolerance (num 23+num 7+two) T) (squaredTolerance one B) :=
    comparison_of_cleared _ _ _ _ _ _ (positive_product _ _ tPos tPos) (positive_product _ _ bPos bPos)
      (squared_tolerance_represents (num 23+num 7+two) T tPos) (squared_tolerance_represents one B bPos)
      (le_congr (by ipra_ring) (by ipra_ring) (AnalyticNumberTheory.PhiLower.le_mul_mono enough enough))
  exact RationalArgmin.transitive cmp h

/-- Compare the exactly factored counted reference to the literal
principal scorer chart at an active left vertex. -/
theorem stored_margin (q J L S i j P C R d N : PTm n)
    (hL : Γ ⊢[PRAAx] le one L) (hS : Γ ⊢[PRAAx] le one S)
    (hl : Γ ⊢[PRAAx] le S (two*i)) (hr : Γ ⊢[PRAAx] le i (two*S))
    (h : CountedMargin Γ P (vertexQuery S i) (majorantBits q J) (separationPrecision L) C R d N)
    (hgap :
      let H := J+num 8
      let D := resolutionT q L H
      let w := vertexQuery S i
      let T := chartTable q J (prescribedStage q J L) (vertexCenter J S H j)
      Γ ⊢[PRAAx] distanceBounded (evaluate P w) (evaluate T w) two (num 16*D)) :
    let H := J+num 8
    let D := resolutionT q L H
    let v := principalValue q J (prescribedStage q J L) (centeredVertex J S H i j)
    Γ ⊢[PRAAx] lower v (num 23+num 7) (num 16*D) := by
  let H := J+num 8
  let D := resolutionT q L H
  let k := prescribedStage q J L
  let w := vertexQuery S i
  let β := majorantBits q J
  let δ := separationPrecision L
  have cut := original_polynomial_margin P C R d N w β δ
    h.quotientLength (vertex_query_bound S i hS hl hr) h.rootRadii h.rootSeparation h.rootCount h.remainderLower h.factorization
  have hReference := pay_reference (evaluate P w) q J L
    (lower_congr (.eqRefl _) (.eqRefl _) (congrAp2 powF (counted_exponent q J L hL) (.eqRefl two)) cut)
  have read := vertex_value q J k S H i j hS
  have error := distance_congr (.eqRefl _) read (.eqRefl _) (.eqRefl _) hgap
  have hT : Γ ⊢[PRAAx] le one (num 16*D) := positive_product _ _ (Common.one_le_succ (num 15)) (unit_positive _)
  exact lower_after_error _ _ (num 23+num 7) two (num 16*D) Common.one_le_two hT hReference error

/-- At a left active vertex, a counted margin on the literal principal
scorer chart gives the exact raw margin consumed by the report. -/
theorem raw_margin (q J L i j P C R d N : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L) :
    let H := J+num 8
    let D := resolutionT q L H
    let S := denominatorT q L H D
    (Γ ⊢[PRAAx] le (firstT q L H D) i) →
    (Γ ⊢[PRAAx] le i (two*S)) →
    (Γ ⊢[PRAAx] le j (two*H*S)) →
    CountedMargin Γ P (vertexQuery S i) (majorantBits q J) (separationPrecision L) C R d N →
    (Γ ⊢[PRAAx] distanceBounded (evaluate P (vertexQuery S i))
      (evaluate (chartTable q J (prescribedStage q J L) (vertexCenter J S H j)) (vertexQuery S i))
      two (num 16*D)) →
    let z := centeredVertex J S H i j
    Γ ⊢[PRAAx] lower (sample q J L i S j (S*H) S z) (num 23) (num 16*D) := by
  intro H D S hactive hleft hj h hgap z
  let raw := sample q J L i S j (S*H) S z
  let stored := principalValue q J (prescribedStage q J L) z
  have hL1 : Γ ⊢[PRAAx] le one L := le_trans (Common.one_le_succ (num 7)) hL
  have hD : Γ ⊢[PRAAx] le one D := unit_positive _
  have hS := denominator_positive q L H D hq hL1 hD
  have hT : Γ ⊢[PRAAx] le one (num 16*D) := positive_product _ _ (Common.one_le_succ (num 15)) hD
  have inRight : Γ ⊢[PRAAx] le i (num 4*S) :=
    le_trans hleft (le_of_eq_add (d := two*S) (by ipra_ring))
  have hstored := stored_margin q J L S i j P C R d N hL1 hS (denominator_le_of_active q L H D i hactive) hleft h hgap
  have error := scorer_vertex q J L i j hq hL hactive inRight hj
  exact lower_after_error stored raw (num 23) (num 7) (num 16*D) (Common.one_le_succ (num 6)) hT hstored
    (distance_symmetric raw stored (num 7) (num 16*D) hT error)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskPrincipalReportMargin
