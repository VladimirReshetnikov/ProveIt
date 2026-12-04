import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Taylor.PrincipalTaylorIncrementRadius
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Nonprincipal.Outer.NonprincipalOuterGainDyadicRate
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Nonprincipal.Outer.NonprincipalOuterLogIncrement
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Nonprincipal.Taylor.NonprincipalTaylorWideWeight
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Nonprincipal.Outer.NonprincipalOuterTaylorVariation

/-! Read the exact quadratic decomposition at consecutive literal
harmonic logarithm observations of the retained Taylor program. -/

set_option autoImplicit false
set_option maxHeartbeats 110000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalTaylorHarmonicIncrement

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (canonical canonical_unique ofGaussian_canonical positive_product qadd qmul qmul_canonical)
open GaussianRationalMetric (bounded)
open GaussianRationalCoefficientScaling (qmul_add)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr)
open GaussianReciprocalHorner (qadd_commutative qmul_associative)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalReciprocal (bound_congr bounded_product bounded_product_one_left)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded radius_represents)
open GammaEulerConstantName (mesh mesh_positive)
open NonprincipalOuterLogIncrement
  (increment increment_properties log_succ commonDenominator commonBase commonJump common_denominator_positive
    scaled_log_succ scaled_log_common_representations scaled_log_jump_representation)
open NonprincipalOuterExponentialStep (outerScaleAt)
open NonprincipalOuterMeshExponential (scaledLogAt)
open NonprincipalOuterGainDrop
  (numerator denominator denominator_positive cross_decreases drop_payment dropNumerator dropDenominator drop_den_positive)
open NonprincipalTaylorWideWeight (radiusNumerator radiusNumeratorAt rescale_point_at)
open NonprincipalOuterGainDyadicRate (blockWidth)
open RationalGaussianEmbedding (native)
open GaussianPositiveRealArithmetic (positive)
open GaussianPositiveAxisBound (bounded_iff_scalar_le)
open GaussianPositiveExponentialProduct (positive_coefficient)
open GaussianPositiveExponentialTermBound (original_term_le)
open NonprincipalTaylorWeightBounds (negative_unit_bounded)
open QuarticTaylorCoefficientProgram (negativeLog)
open GaussianScalarExponentialDiagonal (coefficient coefficient_congr coefficient_canonical)
open PrincipalTaylorIncrementDiagonal (highPart increment_split)

variable {n : ℕ} {Γ : List (Fm PTm n)}

abbrev signPoint : PTm n := GaussianRationalHorner.ofGaussian
  (ComplexLogarithmRemainder.code ⟨zero,one⟩ (ZT.ofNat zero)) one

def input (p z N : PTm n) : PTm n := qmul (negativeLog p N) z

def jump (p z N : PTm n) : PTm n := qmul (qmul signPoint (increment N (mesh p))) z

theorem harmonic_input_succ (p z N : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] input p z (succ N) ≐ qadd (jump p z N) (input p z N) := by
  let d := increment N (mesh p)
  let l := ComplexPhase.logSample p N
  have e : Γ ⊢[PRAAx] ComplexPhase.logSample p (succ N) ≐ qadd l d := log_succ N (mesh p) hN
  have split : Γ ⊢[PRAAx] negativeLog p (succ N) ≐ qadd (negativeLog p N) (qmul signPoint d) :=
    (qmul_congr (.eqRefl _) e).eqTrans (qmul_add _ _ _)
  exact (qmul_congr split (.eqRefl _)).eqTrans
    ((qmul_commutative _ _).eqTrans ((qmul_add _ _ _).eqTrans
      ((qadd_congr (qmul_commutative _ _) (qmul_commutative _ _)).eqTrans (qadd_commutative _ _))))

theorem jump_bound (p z N V F : PTm n) (hN : Γ ⊢[PRAAx] le one N)
    (hF : Γ ⊢[PRAAx] le one F) (hz : Γ ⊢[PRAAx] bounded z V F) :
    Γ ⊢[PRAAx] bounded (jump p z N) V (F*N) := by
  let d := increment N (mesh p)
  have hseed : Γ ⊢[PRAAx] bounded (qmul signPoint d) one N :=
    bound_congr (.eqRefl _) (one_mul _) (.eqRefl _)
      (bounded_product_one_left hN negative_unit_bounded (increment_properties N (mesh p) hN (mesh_positive p)).andE₂)
  exact bound_congr (qmul_commutative _ _) (Common.mul_one_right _) (.eqRefl _)
    (GaussianRationalReciprocal.bounded_product _ _ _ _ _ _ hF hN hz hseed)

/-- The Taylor coefficient at the next harmonic row is exactly its
previous value, its linear harmonic correction, and the positive-degree
tail controlled by the quadratic radius estimate. -/
theorem literal_increment_split (p z N j : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] coefficient (input p z (succ N)) (succ j) ≐
      qadd (qadd (coefficient (input p z N) (succ j))
          (qmul (jump p z N) (coefficient (input p z N) j)))
        (highPart (jump p z N) (input p z N) j) :=
  (coefficient_congr (harmonic_input_succ p z N hN) (.eqRefl _)).eqTrans
    (increment_split _ _ _ (qmul_canonical _ _))

private theorem norm_scaled_row (u A D : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (hu : Γ ⊢[PRAAx] bounded u one one) :
    Γ ⊢[PRAAx] bounded (qmul u (radiusPoint A D)) A D :=
  bound_congr (.eqRefl _) (one_mul _) (.eqRefl _)
    (bounded_product_one_left hD hu (radius_bounded A D hD))

private theorem r_read (q A D : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (hc : Γ ⊢[PRAAx] canonical q)
    (h : Γ ⊢[PRAAx] GaussianRationalHorner.represents q (native (ZT.ofNat A)) D) :
    Γ ⊢[PRAAx] q ≐ radiusPoint A D :=
  canonical_unique _ _ _ _ hc (ofGaussian_canonical _ _ hD) hD h (radius_represents A D hD)

open NonprincipalOuterGainDrop (numeratorAt denominatorAt denominator_positive_at cross_decreases_at drop_payment_at dropNumeratorAt dropDenominatorAt drop_den_positive_at)
open NonprincipalOuterLogIncrement (commonDenominatorAt commonBaseAt commonJumpAt common_denominator_positive_at scaled_log_common_representations_at scaled_log_jump_representation_at scaled_log_succ_at)

private theorem scaled_log_coeff_bound_at (f : ℕ) (N Q a j : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hQ : Γ ⊢[PRAAx] le one Q) :
    Γ ⊢[PRAAx] bounded (coefficient (scaledLogAt f N Q a) j) (pw N (succ a)*numeratorAt f Q N) (denominatorAt f Q N) := by
  let l := scaledLogAt f N Q a
  have hp : Γ ⊢[PRAAx] positive l := NonprincipalOuterMeshExponential.scaled_log_positive_at f N Q a hN
  exact (bounded_iff_scalar_le _ _ _ (coefficient_canonical _ _) (positive_coefficient _ _ hp)
    (denominator_positive_at f Q N)).iffMpr (RationalArgmin.transitive (original_term_le l j j hp (le_refl j))
      (NonprincipalOuterMeshExponential.scaled_mesh_scalar_sum_order_at f N Q a j hN hQ))

/-- The actual consecutive harmonic remainder at every degree at least
two retains the original fractional radial gain at the later index. -/
theorem literal_quadratic_bound_at (f : ℕ) (p z N a j : PTm n)
    (hf : Γ ⊢[PRAAx] le one (num f)) (hN : Γ ⊢[PRAAx] le one N)
    (hz : Γ ⊢[PRAAx] bounded z (radiusNumeratorAt f a) (succ (num f))) :
    let Q := mesh p
    let V := succ a
    Γ ⊢[PRAAx] bounded (highPart (jump p z N) (input p z N) (succ j))
      (V*V*(pw (succ N) V*numeratorAt f Q (succ N))) (N*N*denominatorAt f Q (succ N)) := by
  let Q := mesh p
  let V := succ a
  let R := radiusNumeratorAt f a
  let s := qmul signPoint z
  let u := GaussianRationalTravelScaling.ratio R (succ (num f)) s
  let D := commonDenominatorAt f N Q
  let A := commonBaseAt f N Q a
  let I := commonJumpAt f N Q a
  let l := scaledLogAt f N Q a
  let e := qmul (outerScaleAt (num f) a) (increment N Q)
  let H := highPart (jump p z N) (input p z N) (succ j)
  let E := denominatorAt f Q (succ N)
  let L := pw (succ N) V*numeratorAt f Q (succ N)
  let M := V*V*L
  let F := N*N*E
  have h128 : Γ ⊢[PRAAx] le one (succ (num f) : PTm n) := Common.one_le_succ (num f)
  have hs : Γ ⊢[PRAAx] bounded s R (succ (num f)) :=
    bound_congr (.eqRefl _) (one_mul _) (.eqRefl _) (bounded_product_one_left h128 negative_unit_bounded hz)
  have unit := rescale_point_at f a s hf (qmul_canonical _ _) hs
  have read (x : PTm n) : Γ ⊢[PRAAx] qmul (qmul signPoint x) z ≐ qmul u (qmul (outerScaleAt (num f) a) x) :=
    (qmul_associative _ _ _).eqTrans ((qmul_congr (.eqRefl _) (qmul_commutative _ _)).eqTrans
      ((qmul_associative _ _ _).eqSymm.eqTrans
        ((qmul_congr unit.andE₁.eqSymm (.eqRefl _)).eqTrans (qmul_associative _ _ _))))
  have hd : Γ ⊢[PRAAx] le one D := common_denominator_positive_at f N Q
  have hb := (scaled_log_common_representations_at f N Q a hN).andE₁
  have hi := scaled_log_jump_representation_at (Γ := Γ) f N Q a
  have eqL := r_read l A D hd (qmul_canonical _ _) hb
  have eqI := r_read e I D hd (qmul_canonical _ _) hi
  have inputEq : Γ ⊢[PRAAx] input p z N ≐ qmul u (radiusPoint A D) :=
    (read (ComplexPhase.logSample p N)).eqTrans (qmul_congr (.eqRefl _) eqL)
  have jumpEq : Γ ⊢[PRAAx] jump p z N ≐ qmul u (radiusPoint I D) :=
    (read (increment N Q)).eqTrans (qmul_congr (.eqRefl _) eqI)
  have hinput := bound_congr inputEq.eqSymm (.eqRefl _) (.eqRefl _) (norm_scaled_row u A D hd unit.andE₂)
  have hjump := bound_congr jumpEq.eqSymm (.eqRefl _) (.eqRefl _) (norm_scaled_row u I D hd unit.andE₂)
  have hRad : Γ ⊢[PRAAx] le R (V*succ (num f)) := le_of_eq_add (d := one) (by unfold R V radiusNumeratorAt; ipra_ring)
  have hzV : Γ ⊢[PRAAx] bounded z V one :=
    GaussianCoefficientNameBounds.bounded_radius_mono _ _ _ _ _ h128 (le_refl one)
      (le_congr (Common.mul_one_right R).eqSymm (.eqRefl _) hRad) hz
  have raw := PrincipalTaylorIncrementRadius.high_part_bound (jump p z N) (input p z N) V N I D A D j
    hN hd hd (bound_congr (.eqRefl _) (.eqRefl _) (one_mul N) (jump_bound p z N V one hN (le_refl one) hzV))
    hjump hinput
  have shifted : Γ ⊢[PRAAx] qadd (radiusPoint I D) (radiusPoint A D) ≐ scaledLogAt f (succ N) Q a :=
    (qadd_congr eqI.eqSymm eqL.eqSymm).eqTrans
      ((qadd_commutative _ _).eqTrans (scaled_log_succ_at f N Q a hN).eqSymm)
  let target := qmul (radiusPoint (V*V) (N*N)) (coefficient (scaledLogAt f (succ N) Q a) j)
  have actual : Γ ⊢[PRAAx] GaussianPositiveRadiusFiniteSum.boundBy H target :=
    GaussianPositiveRadiusFiniteSum.bound_congr (.eqRefl _)
      (qmul_congr (.eqRefl _) (coefficient_congr shifted (.eqRefl _))) raw
  have hNN := positive_product N N hN hN
  have hE := denominator_positive_at (Γ := Γ) f Q (succ N)
  have hF := positive_product _ _ hNN hE
  have bound : Γ ⊢[PRAAx] bounded target M F :=
    bounded_product _ _ _ _ _ _ hNN hE (radius_bounded (V*V) (N*N) hNN)
      (scaled_log_coeff_bound_at f (succ N) Q a j (Common.one_le_succ N) (mesh_positive p))
  have order := (bounded_iff_scalar_le target M F (qmul_canonical _ _) actual.andE₁ hF).iffMp bound
  have result := GaussianPositiveRadiusFiniteSum.enlarge_radius _ _ _ M F zero one actual hF (le_refl one)
    (RationalCubeMidpoint.fraction_represents M F hF) (RationalValueBounds.upper_of_order _ _ zero one order)
  change Γ ⊢[PRAAx] bounded H M F
  exact bound_congr (.eqRefl _) (by ipra_ring : Γ ⊢[PRAAx] M*one+zero*F ≐ M) (Common.mul_one_right F) result

/-- After restoring the original reciprocal anchor power and boundary
index, the quadratic part is paid by a single positive radial drop.
This payment is uniform in the original finite Taylor degree. -/
theorem weighted_quadratic_drop_at (f : ℕ) (p z N a j : PTm n)
    (hf : Γ ⊢[PRAAx] le one (num f)) (hN : Γ ⊢[PRAAx] le one N)
    (hz : Γ ⊢[PRAAx] bounded z (radiusNumeratorAt f a) (succ (num f))) :
    let Q := mesh p
    let V := succ a
    Γ ⊢[PRAAx] bounded
      (qmul (radiusPoint (succ N) (pw (succ N) V)) (highPart (jump p z N) (input p z N) (succ j)))
      ((two*blockWidth f)*V*V*dropNumeratorAt f Q N) (dropDenominatorAt f Q N) := by
  let Q := mesh p
  let V := succ a
  let Y := succ N
  let P := pw Y V
  let G := numeratorAt f Q Y
  let D := denominatorAt f Q Y
  let B := denominatorAt f Q N
  let E := dropDenominatorAt f Q N
  let L := dropNumeratorAt f Q N
  let A := V*V*(P*G)
  let U := N*N*D
  let H := highPart (jump p z N) (input p z N) (succ j)
  let Z := qmul (radiusPoint Y P) H
  have hQ := mesh_positive (Γ := Γ) p
  have hp : Γ ⊢[PRAAx] le one P := pw_one_le (Common.one_le_succ N) V
  have hd : Γ ⊢[PRAAx] le one D := denominator_positive_at f Q Y
  have hu : Γ ⊢[PRAAx] le one U := positive_product _ _ (positive_product _ _ hN hN) hd
  have forward : Γ ⊢[PRAAx] le Y (two*N) :=
    le_congr (succ_eq_add_one N).eqSymm (by ipra_ring) (add_le_add_left N hN)
  have first : Γ ⊢[PRAAx] bounded Z (Y*A) (P*U) :=
    bounded_product _ _ _ _ _ _ hp hu (radius_bounded Y P hp) (literal_quadratic_bound_at f p z N a j hf hN hz)
  have reduce : Γ ⊢[PRAAx] le ((Y*A)*(N*D)) ((two*V*V*G)*(P*U)) :=
    le_congr (by dsimp only [A]; ipra_ring) (by dsimp only [U]; ipra_ring)
      (mul_le_mul_right (V*V*(P*G)*(N*D)) forward)
  have hND := positive_product N D hN hd
  have coarse : Γ ⊢[PRAAx] bounded Z (two*V*V*G) (N*D) :=
    GaussianCoefficientNameBounds.bounded_radius_mono _ _ _ _ _ (positive_product _ _ hp hu) hND reduce first
  have drop : Γ ⊢[PRAAx] le (G*B) (blockWidth f*N*L) :=
    le_trans (cross_decreases_at f Q N hQ hN) (drop_payment_at f Q N hQ hN)
  have split : Γ ⊢[PRAAx] E ≐ B*D := .eqRefl _
  have large : Γ ⊢[PRAAx] le ((two*V*V*G)*E) (((two*blockWidth f)*V*V*L)*(N*D)) :=
    le_congr ((by ipra_ring : Γ ⊢[PRAAx] (two*V*V*D)*(G*B) ≐ (two*V*V*G)*(B*D)).eqTrans
        (congrMul (.eqRefl _) split.eqSymm))
      (by ipra_ring)
      (mul_le_mul_left (two*V*V*D) drop)
  exact GaussianCoefficientNameBounds.bounded_radius_mono _ _ _ _ _ hND (drop_den_positive_at f Q N) large coarse

theorem literal_quadratic_bound (p z N a j : PTm n)
    (hN : Γ ⊢[PRAAx] le one N)
    (hz : Γ ⊢[PRAAx] bounded z (radiusNumerator a) (num 128)) :
    let Q := mesh p
    let V := succ a
    Γ ⊢[PRAAx] bounded (highPart (jump p z N) (input p z N) (succ j))
      (V*V*(pw (succ N) V*numerator Q (succ N))) (N*N*denominator Q (succ N)) :=
  literal_quadratic_bound_at 127 p z N a j (Common.one_le_succ (num 126)) hN hz

theorem weighted_quadratic_drop (p z N a j : PTm n)
    (hN : Γ ⊢[PRAAx] le one N)
    (hz : Γ ⊢[PRAAx] bounded z (radiusNumerator a) (num 128)) :
    let Q := mesh p
    let V := succ a
    Γ ⊢[PRAAx] bounded
      (qmul (radiusPoint (succ N) (pw (succ N) V)) (highPart (jump p z N) (input p z N) (succ j)))
      (num 514*V*V*dropNumerator Q N) (dropDenominator Q N) := by
  let V := succ a
  let Q := mesh p
  have factor : Γ ⊢[PRAAx] two*blockWidth 127 ≐ (num 514 : PTm n) := by
    change Γ ⊢[PRAAx] two*succ (two*succ (num 127)) ≐ num 514
    ipra_ring
  exact bound_congr (.eqRefl _) (congrMul (congrMul (congrMul factor (.eqRefl V)) (.eqRefl V))
    (.eqRefl (dropNumerator Q N))) (.eqRefl _) (weighted_quadratic_drop_at 127 p z N a j
    (Common.one_le_succ (num 126)) hN hz)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalTaylorHarmonicIncrement
