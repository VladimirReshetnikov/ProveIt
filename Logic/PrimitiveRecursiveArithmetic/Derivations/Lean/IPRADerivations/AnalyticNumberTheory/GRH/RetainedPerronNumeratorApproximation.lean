import IPRADerivations.AnalyticNumberTheory.GRH.RetainedPerronCommonPhase
import IPRADerivations.AnalyticNumberTheory.GRH.RetainedPerronNumeratorPolynomial
import IPRADerivations.AnalyticNumberTheory.GRH.RetainedRightPerronPhaseWindow

/-! The original sampled phase product at the right vertex and its common numerator polynomial. -/

set_option autoImplicit false
set_option maxHeartbeats 590000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPerronNumeratorApproximation

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (code scale oneCode eval_re_code eval_im_code)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianDominantPairAlgebra (radiusPoint radius_congr radius_represents radius_bounded radius_one)
open GaussianDeterminantSignTransport (negative_involution)
open GaussianFactorBudget (power_positive)
open GaussianNameArithmetic (product_distance)
open GaussianNamedNaturalScale (natural_point_bound)
open GaussianRationalExponentialTail (scalarPrefix)
open GaussianRationalFiniteSum (sum_canonical)
open GaussianInverseBinomialRows (negative_congr)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric norm_from_distance_same)
open GaussianRationalHorner (canonical_unique evaluate ofGaussian_canonical ofGaussian_represents
  qadd qadd_canonical qadd_represents qmul positive_product represents_congr represents_rescale zero_represents)
open GaussianRationalMetric (bounded distanceBounded qnegative qnegative_canonical qsub)
open GaussianRationalNaturalScale (natScale natScale_as_product naturalPoint natural_point_represents natural_point_zero)
open GaussianRationalPowerDifference (bounded_sum_same)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalReciprocal (bound_congr bounded_negative bounded_product_one_left)
open GaussianRationalRoundedPower (distance_mul_left)
open GaussianRationalSyntheticDivision (qadd_congr qadd_sub_cancel qmul_congr qsub_congr qzero_add qzero_canonical)
open GaussianRationalReconstruction (qsub_zero_right)
open GaussianRootAlgebra (equal_of_values re_add im_add re_scale im_scale)
open GaussianReciprocalHorner (qmul_associative qmul_one_right)
open GaussianRationalHorner (qzero)
open RawCharacterCommonTaylorRow (commonRow)
open RawCharacterNamedRationalPower (weightCoordinate)
open RawCharacterWeightedPhaseAgreement (displacement coordinate ordinate)
open RetainedHorizontalContourGeometry (point)
open RetainedKernelNumeratorPolynomial (mesh degreeCount)
open RetainedPerronCommonPhase (phase_against_common_anchor)
open RetainedPerronNumeratorPolynomial (numeratorBuffer numerator_at)
open RetainedKernelNumeratorExponential (affine_displacement)
open RetainedRightContourRootSum (rightPoint)
open RetainedWideVertexAgreement (vertex_ordinate_bound)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem zero_coordinate (S : PTm n) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] weightCoordinate zero S ≐ qzero :=
  canonical_unique _ _ _ S (ofGaussian_canonical _ _ hS) qzero_canonical hS
    (radius_represents zero S hS) (zero_represents _)

private theorem add_real_coordinate (S a b : PTm n) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] qadd (ordinate a b S) (naturalPoint two) ≐ point (two*S) S a b := by
  let O := ComplexPhase.numerator a b
  let R := scale S (scale two oneCode)
  let Z := code (ZT.ofNat (two*S)) (⟨a,b⟩ : ZT n)
  have n : Γ ⊢[PRAAx] GaussianRationalHorner.represents (naturalPoint two) R S :=
    represents_congr (.eqRefl _) (GaussianRootAlgebra.equal_refl _) (one_mul S)
    (represents_rescale (naturalPoint two) (scale two oneCode) one S (natural_point_represents two))
  have eq : Γ ⊢[PRAAx] GaussianRootAlgebra.equal (ComplexLogarithmRemainder.add O R) Z := by
    apply equal_of_values
    · simp only [O,R,Z,ComplexPhase.numerator,oneCode,re_add,re_scale,eval_re_code,ZT.toZ_ofNat]
      ipra_simps
      ring
    · simp only [O,R,Z,ComplexPhase.numerator,oneCode,im_add,im_scale,eval_im_code,ZT.toZ_ofNat]
      ipra_simps
      ring
  exact canonical_unique _ _ Z S (qadd_canonical _ _) (ofGaussian_canonical _ _ hS) hS
    (represents_congr (.eqRefl _) eq (.eqRefl _) (qadd_represents _ _ O R S hS (ofGaussian_represents _ _ hS) n))
    (ofGaussian_represents _ _ hS)

private theorem euler_displacement (S a b : PTm n) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] displacement zero zero one a b S ≐ ordinate a b S := by
  let w := ordinate a b S
  have cw : Γ ⊢[PRAAx] GaussianRationalHorner.canonical w :=
    ofGaussian_canonical (ComplexPhase.numerator a b) S hS
  have realZero : Γ ⊢[PRAAx] weightCoordinate zero one ≐ qzero :=
    zero_coordinate one (le_refl one)
  have coordinateEq : Γ ⊢[PRAAx] coordinate zero one a b S ≐ w :=
    (qadd_congr realZero (.eqRefl w)).eqTrans (qzero_add w cw)
  have anchorEq : Γ ⊢[PRAAx] naturalPoint zero ≐ qzero := natural_point_zero
  exact (qsub_congr coordinateEq anchorEq).eqTrans (qsub_zero_right w cw)

private theorem right_sub_anchor (S H j : PTm n) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] qsub (rightPoint S H j) (naturalPoint two) ≐ ordinate j (S*H) S := by
  let w := ordinate j (S*H) S
  let t := naturalPoint (n := n) two
  have cw : Γ ⊢[PRAAx] GaussianRationalHorner.canonical w :=
    ofGaussian_canonical (ComplexPhase.numerator j (S*H)) S hS
  have read : Γ ⊢[PRAAx] rightPoint S H j ≐ qadd t w :=
    (add_real_coordinate S j (S*H) hS).eqSymm.eqTrans (GaussianReciprocalHorner.qadd_commutative w t)
  have replace : Γ ⊢[PRAAx] qsub (rightPoint S H j) t ≐ qsub (qadd t w) t :=
    qsub_congr read (.eqRefl t)
  exact replace.eqTrans (qadd_sub_cancel t w cw)

/-- Read both signed phase arguments at the exact original right vertex. -/
theorem phase_displacements (S H j : PTm n) (hS : Γ ⊢[PRAAx] le one S) :
    let z := rightPoint S H j
    Γ ⊢[PRAAx] (displacement two zero one (S*H) j S ≐ qnegative z) ⋏
      (displacement zero zero one j (S*H) S ≐ qsub z (naturalPoint two)) := by
  intro z
  have realEq : Γ ⊢[PRAAx] weightCoordinate zero one ≐ weightCoordinate (monus (two*S) (two*S)) S :=
    (zero_coordinate one (le_refl one)).eqTrans
      ((radius_congr (monus_self (two*S)) (.eqRefl S)).eqTrans (zero_coordinate S hS)).eqSymm
  have cutEq : Γ ⊢[PRAAx] displacement two zero one (S*H) j S ≐
      displacement two (monus (two*S) (two*S)) S (S*H) j S :=
    qsub_congr (qadd_congr realEq (.eqRefl (ordinate (S*H) j S))) (.eqRefl (naturalPoint two))
  exact .andI (cutEq.eqTrans (affine_displacement (two*S) S j (S*H) hS (le_refl (two*S))))
    ((euler_displacement S j (S*H) hS).eqTrans (right_sub_anchor S H j hS).eqSymm)

private theorem phase_displacement_bounds (S H j : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hj : Γ ⊢[PRAAx] le j (two*(S*H))) :
    Γ ⊢[PRAAx] bounded (displacement two zero one (S*H) j S) (H+two) one ⋏
      bounded (displacement zero zero one j (S*H) S) (H+two) one := by
  let w := ordinate j (S*H) S
  let z := rightPoint S H j
  have cw : Γ ⊢[PRAAx] GaussianRationalHorner.canonical w :=
    ofGaussian_canonical (ComplexPhase.numerator j (S*H)) S hS
  have backwards : Γ ⊢[PRAAx] bounded (qnegative w) H one := vertex_ordinate_bound S H j hS hj
  have forwards : Γ ⊢[PRAAx] bounded (qnegative (qnegative w)) H one :=
    bounded_negative (qnegative w) H one (le_refl one) backwards
  have lim : Γ ⊢[PRAAx] bounded w H one :=
    bound_congr (negative_involution w cw) (.eqRefl H) (.eqRefl one) forwards
  have summed : Γ ⊢[PRAAx] bounded (qadd w (naturalPoint two)) (H+two) one :=
    bounded_sum_same w (naturalPoint two) H two one (le_refl one) lim (natural_point_bound two)
  have total : Γ ⊢[PRAAx] bounded z (H+two) one :=
    bound_congr (add_real_coordinate S j (S*H) hS) (.eqRefl (H+two)) (.eqRefl one) summed
  have cutBound : Γ ⊢[PRAAx] bounded (qnegative z) (H+two) one :=
    bounded_negative z (H+two) one (le_refl one) total
  have eulerBound : Γ ⊢[PRAAx] bounded w (H+two) one :=
    bounded_radius_mono _ _ _ _ _ (le_refl one) (le_refl one)
      (le_congr (Common.mul_one_right _).eqSymm (Common.mul_one_right _).eqSymm (le_add_right H two)) lim
  exact .andI
    (bound_congr (phase_displacements S H j hS).andE₁.eqSymm (.eqRefl (H+two)) (.eqRefl one) cutBound)
    (bound_congr (euler_displacement S j (S*H) hS).eqSymm (.eqRefl (H+two)) (.eqRefl one) eulerBound)

private theorem regroup (a b c d : PTm n) :
    Γ ⊢[PRAAx] qmul (qmul a b) (qmul c d) ≐ qmul (qmul a c) (qmul b d) :=
  (qmul_associative (qmul a b) c d).eqSymm.eqTrans
    ((qmul_congr ((qmul_associative a b c).eqTrans ((qmul_congr (.eqRefl _) (qmul_commutative b c)).eqTrans
      (qmul_associative a c b).eqSymm)) (.eqRefl d)).eqTrans (qmul_associative (qmul a c) b d))

private theorem inverse_factor (j M N z : PTm n) :
    Γ ⊢[PRAAx] commonRow j M N two z ≐ qmul (RawCharacterIntegralAnchor.inversePower two N) (commonRow j M N zero z) := by
  let f := scalarPrefix (RawCharacterTaylorMeshRetiming.rowInput j N z) M
  have i : Γ ⊢[PRAAx] RawCharacterNamedAnchorExponential.inversePower zero N ≐
      GaussianRationalSyntheticDivision.qone :=
    (radius_congr (.eqRefl one) (pw_zero N)).eqTrans radius_one
  have can : Γ ⊢[PRAAx] GaussianRationalHorner.canonical f := sum_canonical _ _ _
  exact qmul_congr (.eqRefl _) ((qmul_congr i (.eqRefl f)).eqTrans
    ((qmul_commutative _ _).eqTrans (qmul_one_right f can))).eqSymm

/-- The exactly weighted original two-phase product at a right-edge
vertex agrees with the single physical numerator buffer at a common
precision. The Euler-index reciprocal square remains in the error. -/
theorem right_numerator_approximation_at_radius (p kB kN B N S H j G V : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hN : Γ ⊢[PRAAx] le one N) (hS : Γ ⊢[PRAAx] le one S)
    (hj : Γ ⊢[PRAAx] le j (two*(S*H))) (hBG : Γ ⊢[PRAAx] le B (unit G))
    (hNG : Γ ⊢[PRAAx] le N (unit G))
    (hpB : Γ ⊢[PRAAx] le p kB) (hpN : Γ ⊢[PRAAx] le p kN)
    (hV : Γ ⊢[PRAAx] le (H+two) V) :
    let r := RetainedKernelNumeratorPolynomial.mesh p G V
    let M := RetainedKernelNumeratorPolynomial.degreeCount p G V
    let z := rightPoint S H j
    Γ ⊢[PRAAx] distanceBounded
      (qmul (natScale (pw B (num 3)) (ComplexPhase.sample kB B (S*H) j S))
        (qmul (RawCharacterIntegralAnchor.inversePower two N) (ComplexPhase.sample kN N j (S*H) S)))
      (evaluate (RetainedPerronNumeratorPolynomial.numeratorBuffer r M B N) z)
      (num 352*pw B (num 3)) (pw N two*unit p) := by
  intro r M z
  let a := ComplexPhase.sample kB B (S*H) j S
  let u := ComplexPhase.sample kN N j (S*H) S
  let b := commonRow r M B two (qnegative z)
  let v := commonRow r M N zero (qsub z (naturalPoint two))
  let C := pw B (num 3)
  let I := RawCharacterIntegralAnchor.inversePower two N
  let W := qmul (naturalPoint C) I
  let P := pw N two
  have hP : Γ ⊢[PRAAx] le one P := power_positive N two hN
  have hp := unit_positive (Γ := Γ) p
  have hM : Γ ⊢[PRAAx] le one M :=
    le_trans (Common.one_le_succ p) (le_add_right _ _)
  have shifts := phase_displacements S H j hS
  have disk := phase_displacement_bounds S H j hS hj
  have enlarge {x : PTm n} (h : Γ ⊢[PRAAx] bounded x (H+two) one) :
      Γ ⊢[PRAAx] bounded x V one :=
    bounded_radius_mono _ _ _ _ _ (le_refl one) (le_refl one)
      (le_congr (Common.mul_one_right _).eqSymm (Common.mul_one_right _).eqSymm hV) h
  have clockB := phase_against_common_anchor p kB B two (S*H) j S G V hB hS hBG hpB (enlarge disk.andE₁)
  have clockN := phase_against_common_anchor p kN N zero j (S*H) S G V hN hS hNG hpN (enlarge disk.andE₂)
  have reindex (N A : PTm n) {x y : PTm n} (eq : Γ ⊢[PRAAx] x ≐ y) :
      Γ ⊢[PRAAx] commonRow r M N A x ≐ commonRow r M N A y := by
    exact qmul_congr (.eqRefl _) (GaussianRationalFiniteSum.sum_index_congr
      GaussianRationalPolynomialExponential.scalarBody (.eqRefl M) (qmul_congr (.eqRefl _) eq))
  have da : Γ ⊢[PRAAx] distanceBounded a b (num 16) (unit p) :=
    distance_congr (.eqRefl _) (reindex B two shifts.andE₁) (.eqRefl _) (.eqRefl _) clockB
  have du : Γ ⊢[PRAAx] distanceBounded u v (num 16) (unit p) :=
    distance_congr (.eqRefl _) (reindex N zero shifts.andE₂) (.eqRefl _) (.eqRefl _) clockN
  have aBound := ComplexPhaseMagnitude.sample_bound_three kB B (S*H) j S (.andI hB hS)
  have uBound := ComplexPhaseMagnitude.sample_bound_three kN N j (S*H) S (.andI hN hS)
  have lifted : Γ ⊢[PRAAx] bounded a (num 3*unit p) (unit p) :=
    bounded_radius_mono _ _ _ _ _ (le_refl one) hp
      (le_congr (.eqRefl _) (Common.mul_one_right _).eqSymm (le_refl _)) aBound
  have bBound : Γ ⊢[PRAAx] bounded b (num 19) one :=
    bounded_radius_mono _ _ _ _ _ hp (le_refl one) (by
      have e := le_congr (Common.mul_one_right (num 16)) (.eqRefl _) (mul_le_mul_left (num 16) hp)
      exact le_congr (Common.mul_one_right _).eqSymm (by ipra_ring)
        (Common.add_le_add e (le_refl (num 3*unit p))))
      (norm_from_distance_same hp (distance_symmetric _ _ _ _ hp da) lifted)
  have factor : Γ ⊢[PRAAx] bounded W C P := bound_congr (.eqRefl _) (Common.mul_one_right C) (.eqRefl _)
    (bounded_product_one_left hP (natural_point_bound C) (radius_bounded one P hP))
  have err := distance_mul_left hP hp factor
    (product_distance a b u v (num 16) (num 16) (unit p) (num 3) (num 19) hp da du uBound bBound)
  have fromRaw : Γ ⊢[PRAAx] qmul (natScale C a) (qmul I u) ≐ qmul W (qmul a u) :=
    (qmul_congr (natScale_as_product C a) (.eqRefl _)).eqTrans (regroup (naturalPoint C) a I u)
  have fromBuffer := (numerator_at r M B N z hM).eqTrans
    ((qmul_congr (natScale_as_product C b) (inverse_factor r M N (qsub z (naturalPoint two)))).eqTrans
      (regroup (naturalPoint C) b I v))
  have cost : Γ ⊢[PRAAx] C*(num 16*num 3+num 19*num 16) ≐ num 352*C := by ipra_ring
  exact distance_congr fromRaw.eqSymm fromBuffer.eqSymm cost (.eqRefl _) err

/-- The numerator comparison with the original right-mesh height as the radius budget. -/
theorem right_numerator_approximation (p kB kN B N S H j G : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hN : Γ ⊢[PRAAx] le one N) (hS : Γ ⊢[PRAAx] le one S)
    (hj : Γ ⊢[PRAAx] le j (two*(S*H))) (hBG : Γ ⊢[PRAAx] le B (unit G))
    (hNG : Γ ⊢[PRAAx] le N (unit G))
    (hpB : Γ ⊢[PRAAx] le p kB) (hpN : Γ ⊢[PRAAx] le p kN) :
    let V := H+two
    let r := RetainedKernelNumeratorPolynomial.mesh p G V
    let M := RetainedKernelNumeratorPolynomial.degreeCount p G V
    let z := rightPoint S H j
    Γ ⊢[PRAAx] distanceBounded
      (qmul (natScale (pw B (num 3)) (ComplexPhase.sample kB B (S*H) j S))
        (qmul (RawCharacterIntegralAnchor.inversePower two N) (ComplexPhase.sample kN N j (S*H) S)))
      (evaluate (RetainedPerronNumeratorPolynomial.numeratorBuffer r M B N) z)
      (num 352*pw B (num 3)) (pw N two*unit p) :=
  right_numerator_approximation_at_radius p kB kN B N S H j G (H+two)
    hB hN hS hj hBG hNG hpB hpN (le_refl (H+two))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPerronNumeratorApproximation
