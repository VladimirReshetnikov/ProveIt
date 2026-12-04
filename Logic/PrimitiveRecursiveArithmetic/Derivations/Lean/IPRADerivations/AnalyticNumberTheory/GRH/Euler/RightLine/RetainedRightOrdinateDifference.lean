import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Kernel.RetainedFullReportEvaluatorAgreement
import IPRADerivations.Analysis.Names.Rates.DifferenceQuotients.EndpointRates.GaussianNamedDifferenceQuotientProperness

/-! The two original right-edge evaluators give the same forward difference quotient. -/

set_option autoImplicit false
set_option maxHeartbeats 480000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRightOrdinateDifference

open_ipra
open LeanProofs.IPRA.Analysis
open GeneratedExponentTables (count)
open GaussianEuclideanDistanceName (pointCN)
open GaussianGammaAdjacentCutoff (multiply_cross)
open GaussianGammaCanonicalExponent (constantF constant_regular)
open GaussianNameArithmetic (multiplyF multiplyData)
open GaussianNameEquivalence (crossEquivalent cross_refl)
open GaussianNamedDifferenceQuotientProperness (difference_proper)
open GaussianRationalHorner (canonical_pair ofGaussian ofGaussian_represents canonical_unique represents_congr
  qadd qadd_canonical qadd_represents qmul qmul_canonical qmul_represents)
open GaussianRationalMetric (bounded bounded_of_same_denominator)
open GaussianRationalReciprocal (qone_represents_scaled)
open GaussianRationalSyntheticDivision (qone qone_canonical)
open ComplexLogarithmRemainder (add mul scale eval_re_code eval_im_code oneCode)
open GaussianRootAlgebra (equal_of_values re_add im_add re_mul im_mul re_scale im_scale re_one im_one)
open QuadraticRightBoxGrid (centeredVertex)
open RationalNormalForm (normalize_well_formed)
open RetainedFullReportEvaluatorAgreement (rawData cross_agreement_at_vertex)
open RetainedReportVertexAgreement (equivalent_inner_radius)
open RetainedTaylorDegreeBudget (innerNumerator)
open RetainedWideVertexAgreement (vertex_ordinate_bound)
open RightGridVertexTranslation (centered_vertex_inner_disk centered_vertex_represents vertexNumerator)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem right_column_bounds (S : PTm n) :
    Γ ⊢[PRAAx] le S (num 32*(two*S)) ⋏ le (two*S) (num 4*S) :=
  .andI (le_of_eq_add (d := num 63*S) (by ipra_ring))
    (le_of_eq_add (d := two*S) (by ipra_ring))

/-- The fixed right-edge column of the report grid gives a canonical query in the Taylor disk. -/
theorem right_vertex_admitted (J S H j : PTm n) (hS : Γ ⊢[PRAAx] le one S)
    (hj : Γ ⊢[PRAAx] le j (two*(S*H))) (hH : Γ ⊢[PRAAx] le H (J+num 8)) :
    let z := centeredVertex J S H (two*S) j
    Γ ⊢[PRAAx] GaussianRationalHorner.canonical z ⋏ bounded z (innerNumerator J) (num 128) := by
  intro z
  have column := right_column_bounds (Γ := Γ) S
  have height : Γ ⊢[PRAAx] le j (two*(H*S)) :=
    le_congr (.eqRefl _) (congrMul (.eqRefl _) (mul_comm S H)) hj
  exact .andI (canonical_pair _ _ (normalize_well_formed _ _ hS) (normalize_well_formed _ _ hS))
    (equivalent_inner_radius J z
      (centered_vertex_inner_disk J S H (two*S) j hS column.andE₁ column.andE₂ height hH))

private theorem right_names (q o J S H j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q)) (hS : Γ ⊢[PRAAx] le one S)
    (hj : Γ ⊢[PRAAx] le j (two*(S*H))) (hH : Γ ⊢[PRAAx] le H (J+num 8)) :
    let i := two*S
    let T := RetainedTaylorEvaluationName.nameF
    let R := RawCharacterStridedName.nameF
    let x := RetainedTaylorEvaluationName.data q o J (centeredVertex J S H i j)
    let y := rawData q o i S j (S*H) S H
    Γ ⊢[PRAAx] pointCN T x ⋏ pointCN R y ⋏ crossEquivalent T R x y := by
  intro i T R x y
  let z := centeredVertex J S H i j
  have column := right_column_bounds (Γ := Γ) S
  have query := right_vertex_admitted J S H j hS hj hH
  have hT : Γ ⊢[PRAAx] pointCN T x :=
    RetainedTaylorEvaluationName.name_pointCN q o J z
      (.andI (Common.pos_of_one_le hq) (.andI ho query))
  have hLeft : Γ ⊢[PRAAx] le S ((two*num 16)*i) :=
    le_congr (.eqRefl _) (by dsimp only [i]; ipra_ring) column.andE₁
  have source : Γ ⊢[PRAAx] RawCharacterStridedName.source q o i S j (S*H) S H (num 16) :=
    .andI hq (.andI ho (.andI hS (.andI hLeft (.andI hS
      (.andI (vertex_ordinate_bound S H j hS hj) (Common.one_le_succ (num 15)))))))
  have hR : Γ ⊢[PRAAx] pointCN R y :=
    RawCharacterStridedName.name_pointCN q o i S j (S*H) S H (num 16) source
  exact .andI hT (.andI hR
    (cross_agreement_at_vertex q o J S H i j hq ho hS column.andE₁ column.andE₂ hj hH))

/-- The exact reciprocal of the forward imaginary mesh step. -/
def inverseOrdinateStep (S : PTm n) : PTm n :=
  ofGaussian (ComplexPhase.numerator zero S) one

/-- The exact reciprocal mesh step has Euclidean norm at most the mesh denominator. -/
theorem inverse_ordinate_step_bound (D : PTm n) : Γ ⊢[PRAAx] bounded (inverseOrdinateStep D) D one := by
  have size : Γ ⊢[PRAAx] ComplexLogarithmRemainder.normSq (ComplexPhase.numerator zero D) ≐ D*D := by
    apply deriveNat
    rw [ComplexPhase.numerator,ComplexLogarithmRemainder.normSq_code (Γ := Γ)]
    simp [ZT.toZ,ZT.ofNat,Q.mk_mul,pow_two]
  exact bounded_of_same_denominator (le_refl one) (ofGaussian_represents _ _ (le_refl one))
    (le_congr size.eqSymm (.eqRefl _) (le_refl _))

/-- One forward ordinate on the original common mesh, in centered coordinates. -/
def ordinateStep (S : PTm n) : PTm n :=
  ofGaussian (ComplexPhase.numerator one zero) S

theorem centered_vertex_succ (J S H i j : PTm n) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] qadd (centeredVertex J S H i j) (ordinateStep S) ≐ centeredVertex J S H i (succ j) := by
  have sum := qadd_represents _ _ _ _ S hS (centered_vertex_represents J S H i j hS)
    (ofGaussian_represents (Γ := Γ) (ComplexPhase.numerator one zero) S hS)
  have diff : Γ ⊢[PRAAx] GaussianRootAlgebra.equal
      (ComplexLogarithmRemainder.add (vertexNumerator J S H i j) (ComplexPhase.numerator one zero))
      (vertexNumerator J S H i (succ j)) := by
    apply equal_of_values
    · simp only [re_add,vertexNumerator,ComplexPhase.numerator,eval_re_code,ZT.toZ_ofNat]
      simp [Q.mk_zero]
    · rw [GaussianRootAlgebra.im_add (Γ := Γ)]
      simp only [vertexNumerator,ComplexPhase.numerator,eval_im_code]
      simp [ZT.toZ]; ring
  exact canonical_unique _ _ _ S (qadd_canonical _ _)
    (canonical_pair _ _ (normalize_well_formed _ _ hS) (normalize_well_formed _ _ hS)) hS
    (represents_congr (.eqRefl _) diff (.eqRefl _) sum) (centered_vertex_represents J S H i (succ j) hS)

theorem ordinate_step_inverse (S : PTm n) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] qmul (inverseOrdinateStep S) (ordinateStep S) ≐ qone := by
  let u := ComplexPhase.numerator zero S
  let v : PTm n := ComplexPhase.numerator one zero
  let B := one*S
  have hB : Γ ⊢[PRAAx] le one B := le_congr (.eqRefl _) (by dsimp only [B]; ipra_ring) hS
  have mulRep := qmul_represents _ _ _ _ one S (le_refl one) hS
    (ofGaussian_represents (Γ := Γ) u one (le_refl one)) (ofGaussian_represents v S hS)
  have eq : Γ ⊢[PRAAx] GaussianRootAlgebra.equal (mul u v) (scale B oneCode) := by
    apply equal_of_values
    · rw [GaussianRootAlgebra.re_mul (Γ := Γ), GaussianRootAlgebra.re_scale (Γ := Γ), GaussianRootAlgebra.re_one]
      simp only [u,v,B,ComplexPhase.numerator,eval_re_code,eval_im_code]
      simp [ZT.toZ,ZT.ofNat,Q.mk_mul]
    · rw [GaussianRootAlgebra.im_mul (Γ := Γ), GaussianRootAlgebra.im_scale (Γ := Γ), GaussianRootAlgebra.im_one]
      simp only [u,v,ComplexPhase.numerator,eval_re_code,eval_im_code]
      simp [ZT.toZ,ZT.ofNat]
  exact canonical_unique _ _ _ B (qmul_canonical _ _) qone_canonical hB
    (represents_congr (.eqRefl _) eq (.eqRefl _) mulRep) (qone_represents_scaled B)

/-- The same finite difference quotient is obtained using either the
retained scheduled Taylor name or the literal raw character name. -/
theorem right_ordinate_quotient (q o J S H j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q)) (hS : Γ ⊢[PRAAx] le one S)
    (hj : Γ ⊢[PRAAx] lt j (two*(S*H))) (hH : Γ ⊢[PRAAx] le H (J+num 8)) :
    let i := two*S
    let c := inverseOrdinateStep S
    let T := RetainedTaylorEvaluationName.nameF
    let R := RawCharacterStridedName.nameF
    let TF := GaussianNamedDifference.nameF T T
    let RF := GaussianNamedDifference.nameF R R
    let x (k : PTm n) := RetainedTaylorEvaluationName.data q o J (centeredVertex J S H i k)
    let y (k : PTm n) := rawData q o i S k (S*H) S H
    let dt := GaussianNamedDifference.data (x (succ j)) (x j)
    let dr := GaussianNamedDifference.data (y (succ j)) (y j)
    Γ ⊢[PRAAx] crossEquivalent (multiplyF constantF TF) (multiplyF constantF RF)
      (multiplyData constantF TF c dt) (multiplyData constantF RF c dr) := by
  intro i c T R TF RF x y dt dr
  have here := right_names q o J S H j hq ho hS (le_trans (le_succ_self j) hj) hH
  have next := right_names q o J S H (succ j) hq ho hS hj hH
  have eq := difference_proper T R T R (x (succ j)) (y (succ j)) (x j) (y j)
    next.andE₁ next.andE₂.andE₁ here.andE₁ here.andE₂.andE₁ next.andE₂.andE₂ here.andE₂.andE₂
  have ht : Γ ⊢[PRAAx] pointCN TF dt :=
    GaussianNamedDifference.name_regular T T _ _ next.andE₁ here.andE₁
  have hr : Γ ⊢[PRAAx] pointCN RF dr :=
    GaussianNamedDifference.name_regular R R _ _ next.andE₂.andE₁ here.andE₂.andE₁
  have hc := constant_regular (Γ := Γ) c
  exact multiply_cross constantF constantF TF RF c c dt dr hc hc ht hr (cross_refl _ _ hc) eq

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRightOrdinateDifference
