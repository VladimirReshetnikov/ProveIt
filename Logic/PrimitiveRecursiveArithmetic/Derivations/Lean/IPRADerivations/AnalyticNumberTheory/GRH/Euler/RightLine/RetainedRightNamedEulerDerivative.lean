import IPRADerivations.AnalyticNumberTheory.GRH.Euler.RightLine.RetainedRightTaylorDerivativeName
import IPRADerivations.AnalyticNumberTheory.GRH.Euler.RightLine.RetainedRightEulerNameAlignment
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Right.RetainedRightDirichletNameAlignment

/-! The canonical scheduled derivative equals the signed product of the original Euler and raw Dirichlet names. -/

set_option autoImplicit false
set_option maxHeartbeats 730000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRightNamedEulerDerivative

open_ipra
open LeanProofs.IPRA.Analysis
open ChangedLevelPrimeFactor (sampleCost)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianEuclideanDistanceName (pointCN)
open GaussianExponentialReference (unit_monotone)
open GaussianFastValueCut (exponent)
open GaussianInverseBinomialRows (negative_congr)
open GaussianNameArithmetic (multiplyF multiplyData multiply_fast product_distance recode_congr subst_multiplyData)
open GaussianNameBounds (U sample_bound subst_U)
open GaussianNameEquivalence (crossEquivalent)
open GaussianNameRingLaws (negativeF negativeData negative_at negative_fast subst_negativeData)
open GaussianNamedDiagonalRate (cross_of_diagonal_rate diagonalRate)
open GaussianNamedDifference (negative_distance)
open GaussianNamedSmallPerturbationTransport (product_at productClock recode_fixed)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono_den distance_symmetric
  distance_triangle_same norm_from_distance_same)
open GaussianRationalHorner (qmul qzero)
open GaussianRationalMetric (distanceBounded qnegative qnegative_canonical qsub)
open GaussianReciprocalHorner (qadd_commutative qadd_zero_right)
open GaussianRootSchedule (binaryLength binary_length_correct)
open RawCharacterPrunedSampling (inputPrecision stridedComparisonCost)
open RetainedEulerCutoffClock (cutoffClock)
open RetainedEulerRectangularComparison (dirichletHead originalProduct)
open RetainedFullReportEvaluatorAgreement (comparisonCost rawData subst_rawData)
open RetainedPrimePowerEulerLine (prefixSample)
open RetainedRightDirichletNameAlignment (scheduled_dirichlet_prefix_against_name)
open RetainedRightEulerNameAlignment (scheduled_euler_prefix_against_name)
open RetainedRightScheduledEulerCofinality (reserve scheduled_derivative_at_cofinal_clock)
open RetainedRightStridedPrefixDifference (right_vertex_source)
open RetainedRightStridedSchedule (characterPrecision cutoff mesh precision refinement stage)
open RetainedRightTaylorDerivativeName (source subst_source)
open RetainedTaylorDegreeBudget (magnitude outerNumerator)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def eulerVertex (q o S H j : PTm n) : PTm n :=
  RetainedPrimePowerEulerName.data q o j (S*H) S

def dirichletVertex (q o S H j : PTm n) : PTm n :=
  rawData q o (two*S) S j (S*H) S H

/-- The signed Euler-times-Dirichlet name built from the original
two canonical factors at the fixed right vertex. -/
def signedProductF : PR 2 := negativeF (multiplyF RetainedPrimePowerEulerName.nameF RawCharacterStridedName.nameF)

def signedProductData (q o S H j : PTm n) : PTm n :=
  negativeData (multiplyData RetainedPrimePowerEulerName.nameF RawCharacterStridedName.nameF
    (eulerVertex q o S H j) (dirichletVertex q o S H j))

ipra_subst eulerVertex [RetainedPrimePowerEulerName.subst_data]
ipra_subst dirichletVertex [subst_rawData,two,PTm.subst_succ,PTm.subst_zero]
ipra_subst signedProductData

private theorem signed_observation (f g : PR 2) (x y s : PTm n) :
    let p := productClock f g x y (exponent (one+one) s)
    Γ ⊢[PRAAx] ap2 (negativeF (multiplyF f g)) s (negativeData (multiplyData f g x y)) ≐
      qnegative (qmul (ap2 f p x) (ap2 g p y)) := by
  intro p
  let d := multiplyData f g x y
  let k := exponent (one+one) s
  let a := ap2 (multiplyF f g) k d
  have subzero : Γ ⊢[PRAAx] qsub qzero a ≐ qnegative a :=
    (qadd_commutative qzero (qnegative a)).eqTrans (qadd_zero_right _ (qnegative_canonical _))
  have negRead := (negative_at (multiplyF f g) d s).eqTrans
    ((recode_congr subzero).eqTrans (recode_fixed _ (qnegative_canonical a)))
  exact negRead.eqTrans (negative_congr (product_at f g x y k))

private theorem diagonal_at (s q o J S H j : PTm n) (h : Γ ⊢[PRAAx] source q o J S H j) :
    let E := RetainedPrimePowerEulerName.nameF
    let R := RawCharacterStridedName.nameF
    let x := eulerVertex q o S H j
    let y := dirichletVertex q o S H j
    Γ ⊢[PRAAx] distanceBounded
      (ap2 RetainedRightTaylorDerivativeName.nameF s (RetainedRightTaylorDerivativeName.data q o J S H j))
      (ap2 signedProductF s (signedProductData q o S H j))
      (U R y+num 4+two*U E x) (unit s) := by
  intro E R x y
  let k := exponent (one+one) s
  let p := productClock E R x y k
  let L := reserve p q J S H
  let u := stage L
  let v := precision L
  let c := characterPrecision L
  let T := mesh S L
  let i := j*refinement L
  let M := cutoff q L
  let X := succ (pred M)
  let K := cutoffClock X (inputPrecision u M) v i (T*H) T
  let eulerHead := prefixSample X q o c v K v i (T*H) T
  let rawHead := dirichletHead q o c K v i (T*H) T X
  have hq := h.andE₁.andE₁
  have ho := h.andE₁.andE₂
  have hS := h.andE₂.andE₁
  have hj := h.andE₂.andE₂.andE₁
  have hH := h.andE₂.andE₂.andE₂
  have hsP : Γ ⊢[PRAAx] le s p :=
    le_trans (show Γ ⊢[PRAAx] le s k from le_add_right _ _) (le_add_right _ _)
  have hsU := unit_positive (Γ := Γ) s
  have hpU := unit_positive (Γ := Γ) p
  have hu := unit_monotone hsP
  let C := comparisonCost q J H+stridedComparisonCost q H (num 16)
  let G := binaryLength q+(binaryLength H+binaryLength S)
  let D := binaryLength C+(binaryLength (magnitude q J*outerNumerator J*outerNumerator J*outerNumerator J)+
    binaryLength sampleCost)
  have start : Γ ⊢[PRAAx] le (p+num 32) L := le_add_right _ (G+D)
  have costL : Γ ⊢[PRAAx] le (binaryLength C) L :=
    le_trans (le_add_right _ _) (le_trans (le_add_left D G) (le_add_left (G+D) (p+num 32)))
  have geom : Γ ⊢[PRAAx] le G L :=
    le_trans (le_add_right G D) (le_add_left (G+D) (p+num 32))
  have qL : Γ ⊢[PRAAx] le (binaryLength q) L := le_trans (le_add_right _ _) geom
  have HL : Γ ⊢[PRAAx] le (binaryLength H) L :=
    le_trans (le_add_right _ _) (le_trans (le_add_left _ _) geom)
  have rawCost : Γ ⊢[PRAAx] le (stridedComparisonCost q H (num 16)) (unit L) :=
    le_trans (le_add_left _ _) (le_trans (binary_length_correct C).andE₁ (unit_monotone costL))
  have eSource : Γ ⊢[PRAAx] RetainedPrimePowerEulerName.source q o S := .andI hq (.andI ho hS)
  have eRegular := RetainedPrimePowerEulerName.name_pointCN q o j (S*H) S eSource
  have rRegular := RawCharacterStridedName.name_pointCN q o (two*S) S j (S*H) S H (num 16)
    (right_vertex_source q o S H j hq ho hS (le_of_lt hj))
  have ne : Γ ⊢[PRAAx] distanceBounded eulerHead (ap2 E p x) one (unit p) :=
    scheduled_euler_prefix_against_name p q o S H j L eSource start
  have nr : Γ ⊢[PRAAx] distanceBounded rawHead (ap2 R p y) two (unit p) :=
    scheduled_dirichlet_prefix_against_name p q o S H j L hq ho hS (le_of_lt hj) qL HL rawCost start
  have finiteRawCap := norm_from_distance_same (le_refl one)
    (distance_radius_mono_den (le_refl one) hpU nr)
    (sample_bound R y p rRegular)
  have nearProduct := product_distance _ _ _ _ _ _ _ _ _ hpU ne nr finiteRawCap (sample_bound E x p eRegular)
  have signed := negative_distance _ _ _ _ hpU nearProduct
  have endRead := (signed_observation (Γ := Γ) E R x y s).eqSymm
  have whole : Γ ⊢[PRAAx] distanceBounded
      (qnegative (originalProduct q o c v K v i (T*H) T X))
      (ap2 signedProductF s (signedProductData q o S H j))
      (one*(two+U R y)+U E x*two) (unit p) :=
    distance_congr (.eqRefl _) endRead (.eqRefl _) (.eqRefl _) signed
  have finite := scheduled_derivative_at_cofinal_clock p q o J S H j hq ho hS hj hH
  have endToEnd := distance_triangle_same _ _ _ _ _ _ hpU finite whole
  have late := distance_symmetric _ _ _ _ hsU (RetainedRightTaylorDerivativeName.sample_later s p q o J S H j h hsP)
  exact distance_congr (RetainedRightTaylorDerivativeName.sample_at s q o J S H j).eqSymm (.eqRefl _)
    (by ipra_ring) (.eqRefl _)
    (distance_triangle_same _ _ _ _ _ _ hsU late (distance_radius_mono_den hsU hu endToEnd))

/-- The original scheduled derivative name equals the negative product
of the canonical prime-power Euler sum and raw Dirichlet name inside iPRA. -/
theorem derivative_euler_cross (q o J S H j : PTm n) (h : Γ ⊢[PRAAx] source q o J S H j) :
    Γ ⊢[PRAAx] crossEquivalent RetainedRightTaylorDerivativeName.nameF signedProductF
      (RetainedRightTaylorDerivativeName.data q o J S H j) (signedProductData q o S H j) := by
  let E := RetainedPrimePowerEulerName.nameF
  let R := RawCharacterStridedName.nameF
  let x := eulerVertex q o S H j
  let y := dirichletVertex q o S H j
  let D := RetainedRightTaylorDerivativeName.nameF
  let d := RetainedRightTaylorDerivativeName.data q o J S H j
  let A := U R y+num 4+two*U E x
  have hq := h.andE₁.andE₁
  have ho := h.andE₁.andE₂
  have hS := h.andE₂.andE₁
  have hj := h.andE₂.andE₂.andE₁
  have eRegular := RetainedPrimePowerEulerName.name_pointCN q o j (S*H) S (.andI hq (.andI ho hS))
  have rRegular := RawCharacterStridedName.name_pointCN q o (two*S) S j (S*H) S H (num 16)
    (right_vertex_source q o S H j hq ho hS (le_of_lt hj))
  have dRegular := RetainedRightTaylorDerivativeName.name_pointCN q o J S H j h
  have productRegular := negative_fast (multiplyF E R) (multiplyData E R x y)
    (multiply_fast E R x y eRegular rRegular)
  have diagonal : Γ ⊢[PRAAx] diagonalRate D signedProductF d (signedProductData q o S H j) A := by
    refine .allI ?_
    let sh (z : PTm n) := Syn.shift z
    let Δ := Γ.map Fm.shift
    have shifted : Δ ⊢[PRAAx] source (sh q) (sh o) (sh J) (sh S) (sh H) (sh j) := by
      simpa only [Δ,sh,Fm.shift,Syn.shift,subst_source] using h.shift
    simpa only [diagonalRate,A,D,d,x,y,sh,Δ,Syn.shift,subst_signedProductData,
      RetainedRightTaylorDerivativeName.subst_data,subst_eulerVertex,subst_dirichletVertex,
      subst_U,PTm.subst_add,PTm.subst_mul,PTm.subst_num,two,PTm.subst_succ,PTm.subst_zero] using
      diagonal_at (var 0) (sh q) (sh o) (sh J) (sh S) (sh H) (sh j) shifted
  exact cross_of_diagonal_rate D signedProductF d (signedProductData q o S H j) A dRegular productRegular diagonal

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRightNamedEulerDerivative
