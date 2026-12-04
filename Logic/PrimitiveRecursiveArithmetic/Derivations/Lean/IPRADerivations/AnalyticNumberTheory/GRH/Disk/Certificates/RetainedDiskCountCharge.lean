import IPRADerivations.Analysis.Euler.HarmonicLogarithms.Algebra.GaussianHarmonicIntervalPower
import IPRADerivations.Analysis.Exponential.PositiveAxis.NamedValues.GaussianNamedPositiveExponentialOrder
import IPRADerivations.Analysis.Optimization.Convexity.Moduli.RationalConvexEndpointBudget
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.RationalGaussianRealPart
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalReportCharge
import IPRADerivations.Analysis.Euler.HarmonicLogarithms.QuadraticBounds.GaussianHarmonicIntervalLinearRemainder

/-! # Finite harmonic conversion at the original disk radius ratio -/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedDiskCountCharge

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Harmonic (S hB)
open LeanProofs.IPRA.AnalyticNumberTheory.HarmonicChebyshev (S_mono)
open RationalArgmin (rationalLE rationalLE_congr)
open RationalHarmonicInterval (interval common horizon numerator common_value common_canonical at_common)
open GaussianEuclideanDistanceName (fraction fraction_represents)
open RationalArithmetic (add multiply order_of_representations)
open RationalConvexEndpointBudget (order_of_upper)
open RationalValueBounds (upper_of_radius radius_congr)
open Products (fact)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Compare the finite harmonic intervals at a common lower endpoint. -/
theorem interval_numerator_order (a c b Q : PTm n) (h : Γ ⊢[PRAAx] le a c) :
    Γ ⊢[PRAAx] rationalLE (interval a b Q) (interval c b Q) := by
  let L := horizon c b Q
  let F := fact L
  have cap : Γ ⊢[PRAAx] le (horizon a b Q) L :=
    mul_le_mul_left Q (add_le_add_right b h)
  have mono := S_mono (Γ := Γ) F (mul_le_mul_left Q h)
  have e := natEq (eq_add_of_le mono)
  have hf := GammaEulerMesh.factorial_positive (Γ := Γ) L
  apply rationalLE_congr (at_common a b Q L cap) (.eqRefl _)
  apply order_of_representations _ _ _ _ F F (common_value a b Q L) (common_value c b Q L) hf hf
  apply zle_of_toZ (F*monus (S (Q*c) F) (S (Q*a) F))
  simp only [ZT.toZ_mul, ZT.toZ_ofNat]
  simp only [numerator, ZT.toZ]
  dsimp only [F] at e ⊢
  ipra_simps
  linear_combination -Groth.ι (LeanProofs.IPRA.Q.mk Γ (fact L))*e

private theorem interval_fixed_ratio_lower (Q : PTm n) (hQ : Γ ⊢[PRAAx] le one Q) :
    Γ ⊢[PRAAx] rationalLE (fraction one (num 45)) (interval (num 45) (num 44) Q) := by
  let L := horizon (num 45) (num 44) Q
  let F := fact L
  let U := Q*num 45
  let V := Q*num 44
  let A : PTm n := num 45
  have hA : Γ ⊢[PRAAx] le one A := Common.one_le_succ (num 44)
  have eA : Γ ⊢[PRAAx] num 44+one ≐ A := by unfold A; ipra_ring
  have hor : Γ ⊢[PRAAx] le (Q*(num 44+one)) L :=
    le_congr (congrMul (.eqRefl _) eA).eqSymm (.eqRefl _) (RationalHarmonicInterval.left_horizon A (num 44) Q)
  have raw := (GaussianHarmonicIntervalLinearRemainder.rectangles (num 44) one Q L
    (Common.one_le_succ (num 43)) hQ hor).andE₁
  have h : Γ ⊢[PRAAx] le (A*S V F+F) (A*S U F) :=
    le_congr (congrAdd (congrMul eA (.eqRefl _)) (one_mul F))
      (congrMul eA (congrAp2 (sumF hB) (congrMul (.eqRefl _) eA) (.eqRefl _))) raw
  have e := natEq (eq_add_of_le h)
  apply order_of_representations _ _ _ _ A F
    (fraction_represents one A hA) (common_value (num 45) (num 44) Q L) hA (GammaEulerMesh.factorial_positive L)
  apply zle_of_toZ (monus (A*S U F) (A*S V F+F))
  simp only [ZT.toZ_mul, ZT.toZ_ofNat]
  simp only [numerator, ZT.toZ]
  dsimp only [A,U,V,F] at e ⊢
  ipra_simps
  linear_combination -e

private theorem real_embed_interval (a b Q : PTm n) :
    Γ ⊢[PRAAx] fstT (RationalGaussianEmbedding.embed (interval a b Q)) ≐ interval a b Q :=
  (fst_pair _ _).eqTrans (RationalNormalForm.normalize_fixed_point _ (common_canonical a b Q _))

private theorem real_natScale (C f : PTm n) :
    Γ ⊢[PRAAx] fstT (GaussianRationalNaturalScale.natScale C f) ≐ multiply (fraction C one) (fstT f) := by
  let x := GaussianRationalNaturalScale.naturalPoint C
  let y := RationalGaussianEmbedding.embed (fraction C one)
  let z := ComplexLogarithmRemainder.scale C ComplexLogarithmRemainder.oneCode
  have value : Γ ⊢[PRAAx] GaussianRootAlgebra.equal (RationalGaussianEmbedding.native (ZT.ofNat C)) z := by
    apply GaussianRootAlgebra.equal_of_values <;>
      simp only [z, RationalGaussianEmbedding.native, ComplexLogarithmRemainder.eval_re_code,
        ComplexLogarithmRemainder.eval_im_code, GaussianRootAlgebra.re_scale, GaussianRootAlgebra.im_scale,
        GaussianRootAlgebra.re_one, GaussianRootAlgebra.im_one, ZT.toZ_ofNat] <;> (try ipra_simps) <;> ring
  have readY := GaussianRationalHorner.represents_congr (.eqRefl y) value (.eqRefl one)
    (RationalGaussianEmbedding.embed_from_representation _ _ _ (fraction_represents C one (le_refl one)))
  have xy : Γ ⊢[PRAAx] x ≐ y := GaussianRationalHorner.canonical_unique _ _ z one
    (GaussianRationalHorner.ofGaussian_canonical _ _ (le_refl one))
    (RationalGaussianEmbedding.embed_canonical _) (le_refl one)
    (GaussianRationalNaturalScale.natural_point_represents C) readY
  have expanded := (GaussianRationalNaturalScale.natScale_as_product C f).eqTrans
    ((GaussianRationalPowerAlgebra.qmul_commutative _ _).eqTrans
      (GaussianRationalSyntheticDivision.qmul_congr (.eqRefl _) xy))
  exact (congrFst expanded).eqTrans ((RationalGaussianRealPart.real_product f (fraction C one)).eqTrans
    (RationalAlgebra.multiply_commutative _ _))

private theorem interval_power_lower_of_ratio (a b C Q U D : PTm n)
    (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b)
    (hQ : Γ ⊢[PRAAx] le one Q) (hD : Γ ⊢[PRAAx] le one D)
    (hlower : Γ ⊢[PRAAx] rationalLE (fraction U D) (interval a b Q)) :
    Γ ⊢[PRAAx] rationalLE (fraction (C*U) D)
      (add (interval (pw a C) (pw b C) Q) (fraction (two*C) Q)) := by
  let f := interval a b Q
  have hyp := GaussianHarmonicIntervalPower.finite_power a b Q C ha hb hQ
  have symm := GaussianRationalDistanceOrder.distance_symmetric _ _ _ _ hQ hyp
  have scalar := GaussianNamedPositiveExponentialOrder.scalar_coordinate_distance _ _ _ _ hQ symm
  have hx := (real_natScale (Γ := Γ) C (RationalGaussianEmbedding.embed f)).eqTrans
    (RationalAlgebra.multiply_congr (.eqRefl (fraction C one)) (real_embed_interval a b Q))
  have fixed : Γ ⊢[PRAAx] rationalLE (multiply (fraction C one) (fraction U D)) (multiply (fraction C one) f) := by
    apply RationalArithmetic.multiply_monotone
    · exact GaussianRationalL1.nonnegative_of_representation _ _ _ (le_refl one) (fraction_represents C one (le_refl one))
    · exact hlower
  have scaleOne : Γ ⊢[PRAAx] multiply (fraction C one) (fraction U D) ≐ fraction (C*U) D :=
    (RationalNonnegativePowers.fraction_multiply C one U D (le_refl one) hD).eqTrans
      (RationalNonnegativePowers.fraction_congr (.eqRefl _) (one_mul D))
  exact RationalArgmin.transitive (rationalLE_congr scaleOne (.eqRefl _) fixed)
    (order_of_upper _ _ _ _ hQ (upper_of_radius _ _ _ _
      (radius_congr hx (real_embed_interval (pw a C) (pw b C) Q) (.eqRefl _) (.eqRefl _) scalar)))

/-- The native radius ratio raised to a power pays the count divided
by 45, within the explicit error of the finite harmonic mesh. -/
theorem interval_power_lower (C Q : PTm n) (hQ : Γ ⊢[PRAAx] le one Q) :
    Γ ⊢[PRAAx] rationalLE (fraction C (num 45))
      (add (interval (pw (num 45) C) (pw (num 44) C) Q) (fraction (two*C) Q)) :=
  rationalLE_congr (RationalNonnegativePowers.fraction_congr (Common.mul_one_right C) (.eqRefl _))
    (.eqRefl _) (interval_power_lower_of_ratio (num 45) (num 44) C Q one (num 45)
      (Common.one_le_succ (num 44)) (Common.one_le_succ (num 43)) hQ (Common.one_le_succ (num 44))
      (interval_fixed_ratio_lower Q hQ))

private def fineScale : PTm n := num 2048

private theorem fineScale_positive : Γ ⊢[PRAAx] le one (fineScale : PTm n) :=
  Common.one_le_succ (num 2047)

private theorem radius_power_le_harmonic_interval_of_ratio (a b N C F : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hN : Γ ⊢[PRAAx] le one N)
    (h : Γ ⊢[PRAAx] le (pw a C) (N*pw b C))
    (power : Γ ⊢[PRAAx] rationalLE F
      (add (interval (pw a C) (pw b C) (fineScale*num 16))
        (fraction (two*C) (fineScale*num 16)))) :
    Γ ⊢[PRAAx] rationalLE F
      (add (add (interval N one (num 16)) (fraction one (num 16)))
        (fraction (two*C) (fineScale*num 16))) := by
  let P : PTm n := num 16
  let E : PTm n := fineScale
  let Q := E*P
  let u := pw a C
  let v := pw b C
  let err := fraction (two*C) Q
  let coarse := interval N one P
  let error := fraction one P
  have hp : Γ ⊢[PRAAx] le one P := Common.one_le_succ (num 15)
  have he : Γ ⊢[PRAAx] le one E := fineScale_positive
  have hv : Γ ⊢[PRAAx] le one v := pw_one_le hb C
  have lower := interval_numerator_order u (N*v) v Q h
  have same : Γ ⊢[PRAAx] interval (N*v) v Q ≐ interval N one ((v*E)*P) := by
    have e := RationalHarmonicInterval.equal_ratio_refined (Γ := Γ) (N*v) v N one Q (by ipra_ring)
    have start : Γ ⊢[PRAAx] interval (N*v) v Q ≐ interval (N*v) v (one*Q) := by
      ipra_congr (interval (var 0) (var 1) (var 2) : PTm 3)
        with [.eqRefl _, .eqRefl _, (one_mul Q).eqSymm]
    have finish : Γ ⊢[PRAAx] interval N one (v*Q) ≐ interval N one ((v*E)*P) := by
      ipra_congr (interval (var 0) (var 1) (var 2) : PTm 3)
        with [.eqRefl _, .eqRefl _, (mul_assoc v E P).eqSymm]
    exact start.eqTrans (e.eqTrans finish)
  have refin := RationalHarmonicInterval.refinement N one P (v*E) hN (le_refl one) hp
    (Common.one_le_mul v E hv he)
  have coarseUpper : Γ ⊢[PRAAx] rationalLE (interval (N*v) v Q) (add coarse error) :=
    order_of_upper _ _ _ _ hp (upper_of_radius _ _ _ _ (radius_congr same.eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _) refin))
  exact RationalArgmin.transitive power (GaussianRationalSyntheticBounds.add_monotone _ _ _ _
    (RationalArgmin.transitive lower coarseUpper) (RationalArgmin.reflexive err))

/-- The cleared radius-power comparison gives a finite upper bound
using exactly the report's coarse harmonic interval. -/
theorem radius_power_le_harmonic_interval (N C : PTm n) (hN : Γ ⊢[PRAAx] le one N)
    (h : Γ ⊢[PRAAx] le (pw (num 45) C) (N*pw (num 44) C)) :
    Γ ⊢[PRAAx] rationalLE (fraction C (num 45))
      (add (add (interval N one (num 16)) (fraction one (num 16)))
        (fraction (two*C) (fineScale*num 16))) :=
  radius_power_le_harmonic_interval_of_ratio (num 45) (num 44) N C (fraction C (num 45))
    (Common.one_le_succ (num 43)) hN h
    (interval_power_lower C (fineScale*num 16)
      (Common.one_le_mul _ _ fineScale_positive (Common.one_le_succ (num 15))))

open RetainedHorizontalReportCharge (chargeArgument denominator lowerNumerator upperNumerator
  denominator_positive lower_charge_at_least_one)

/-- Read the finite interval on the report's exact factorial
denominator. The extra endpoint in the canonical interval's factorial
horizon changes neither side of its harmonic difference. -/
theorem report_interval_fraction (q J : PTm n) (hN : Γ ⊢[PRAAx] le one (chargeArgument q J)) :
    Γ ⊢[PRAAx] interval (chargeArgument q J) one (num 16) ≐
      fraction (lowerNumerator q J (num 16)) (denominator q J (num 16)) := by
  let P : PTm n := num 16
  let N := chargeArgument q J
  let U := P*N
  let L := horizon N one P
  let F := fact U
  let H := fact L
  let D := denominator q J P
  let A := lowerNumerator q J P
  let gap := monus (S U F) (S P F)
  have pp : Γ ⊢[PRAAx] le one P := Common.one_le_succ (num 15)
  have db := denominator_positive q J P pp
  have pU : Γ ⊢[PRAAx] le P U :=
    le_congr (Common.mul_one_right P) (.eqRefl _) (mul_le_mul_left P hN)
  have uL : Γ ⊢[PRAAx] le U L := RationalHarmonicInterval.left_horizon N one P
  have sameU := natEq (AnalyticNumberTheory.MeshChange.S_denom (Γ := Γ) (le_refl U) uL)
  have sameP := natEq (AnalyticNumberTheory.MeshChange.S_denom (Γ := Γ) pU uL)
  have diff := natEq (eq_add_of_le (S_mono F pU))
  apply RationalFiniteSum.canonical_equal _ _ _ _ H D
    (common_canonical N one P L) (RationalNormalForm.normalize_well_formed _ _ db)
    (common_value N one P L) (fraction_represents A D db) (GammaEulerMesh.factorial_positive L) db
  apply ZT.derive
  simp only [ZT.toZ_mul, ZT.toZ_ofNat]
  simp only [numerator, ZT.toZ]
  change (Groth.ι (IPRA.Q.mk Γ (S U H))-Groth.ι (IPRA.Q.mk Γ (S (P*one) H)))*
      Groth.ι (IPRA.Q.mk Γ (P*F)) = Groth.ι (IPRA.Q.mk Γ (P*gap))*Groth.ι (IPRA.Q.mk Γ H)
  rw [natEq (congrAp2 (sumF hB) (Common.mul_one_right (Γ := Γ) P) (.eqRefl H))]
  dsimp only [H, F, gap] at sameU sameP diff ⊢
  ipra_simps
  linear_combination Groth.ι (IPRA.Q.mk Γ P)*(sameU-sameP+Groth.ι (IPRA.Q.mk Γ (fact L))*diff)

private theorem represented_nat_add (a b A B x y : PTm n)
    (h₁ : Γ ⊢[PRAAx] RationalArithmetic.represents x (ZT.ofNat a) A)
    (h₂ : Γ ⊢[PRAAx] RationalArithmetic.represents y (ZT.ofNat b) B) :
    Γ ⊢[PRAAx] RationalArithmetic.represents (add x y) (ZT.ofNat (a*B+b*A)) (A*B) := by
  have e : Γ ⊢[PRAAx] ZT.eq (ZT.ofNat a*ZT.ofNat B+ZT.ofNat b*ZT.ofNat A) (ZT.ofNat (a*B+b*A)) := by
    apply ZT.derive
    simp only [ZT.toZ_add, ZT.toZ_mul, ZT.toZ_ofNat]
    ipra_simps
  exact GaussianRationalHorner.scalar_congr (.eqRefl _) e (.eqRefl _)
    (RationalRepresentations.represents_add _ _ _ _ _ _ h₁ h₂)

private theorem clear_finite_errors (C B A : PTm n) (hB : Γ ⊢[PRAAx] le one B)
    (hBA : Γ ⊢[PRAAx] le B A)
    (h : Γ ⊢[PRAAx] rationalLE (fraction C (num 45))
      (add (add (fraction A B) (fraction one (num 16))) (fraction (two*C) (fineScale*num 16)))) :
    Γ ⊢[PRAAx] le (B*C) (num 48*A) := by
  let P : PTm n := num 16
  let E : PTm n := fineScale
  let Q := E*P
  let x := B*C
  let D : PTm n := num 32*num 1000+num 678
  have hp : Γ ⊢[PRAAx] le one P := Common.one_le_succ (num 15)
  have ha : Γ ⊢[PRAAx] le one (num 45 : PTm n) := Common.one_le_succ (num 44)
  have hQ : Γ ⊢[PRAAx] le one Q := Common.one_le_mul _ _ fineScale_positive hp
  have first := represented_nat_add A one B P _ _
    (fraction_represents A B hB) (fraction_represents one P hp)
  have rhs := represented_nat_add _ (two*C) (B*P) Q _ _ first (fraction_represents (two*C) Q hQ)
  have cmp := GaussianRationalMetric.comparison_to_cleared _ _ _ _ _ _ (fraction_represents C (num 45) ha) rhs h
  have canceled : Γ ⊢[PRAAx] le (Q*x) ((num 45*Q)*A+(num 45*E)*B+num 90*x) :=
    Common.mul_cancel_le hp (le_congr (by unfold Q x; ipra_ring) (by unfold Q x; ipra_ring) cmp)
  have shaved : Γ ⊢[PRAAx] le (D*x) ((num 45*Q)*A+(num 45*E)*B) :=
    le_of_add_le_add_right (le_congr (by unfold Q E D fineScale P; ipra_ring) (.eqRefl _) canceled)
  have cap : Γ ⊢[PRAAx] le ((num 45*Q)*A+(num 45*E)*B) (D*(num 48*A)) := by
    refine le_trans (add_le_add_left ((num 45*Q)*A) (mul_le_mul_left (num 45*E) hBA)) ?_
    exact le_congr (.eqRefl _) (by unfold Q E D fineScale P; ipra_ring) (le_add_right _ (num 1824*A))
  have hD : Γ ⊢[PRAAx] le one D :=
    le_trans (Common.one_le_succ (num 677)) (le_add_left _ _)
  exact Common.mul_cancel_le hD (le_trans shaved cap)

/-- The original cleared disk count at ratio 45/44 is paid by the
positive-modulus report's lower harmonic charge. -/
theorem disk_count_le_charge (q J C : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hc : Γ ⊢[PRAAx] le (pw (num 45) C) (chargeArgument q J*pw (num 44) C)) :
    Γ ⊢[PRAAx] le (denominator q J (num 16)*C) (num 48*lowerNumerator q J (num 16)) := by
  let P : PTm n := num 16
  let A := lowerNumerator q J P
  let B := denominator q J P
  have n0 : Γ ⊢[PRAAx] le one (chargeArgument q J) := by
    have c : Γ ⊢[PRAAx] le one (num 1600 : PTm n) := Common.one_le_succ (num 1599)
    have u : Γ ⊢[PRAAx] le one (J+num 8) := le_trans (Common.one_le_succ (num 7)) (le_add_left _ _)
    exact Common.one_le_mul _ _ (Common.one_le_mul _ _ (Common.one_le_mul _ _ c hq) u) u
  have hb := denominator_positive (Γ := Γ) q J P (Common.one_le_succ (num 15))
  have eq := report_interval_fraction q J n0
  have observed := radius_power_le_harmonic_interval (chargeArgument q J) C n0 hc
  have e := RationalAlgebra.add_congr (RationalAlgebra.add_congr eq (.eqRefl (fraction one P)))
    (.eqRefl (fraction (two*C) (fineScale*P)))
  exact clear_finite_errors C B A hb (lower_charge_at_least_one q J hq)
    (rationalLE_congr (.eqRefl _) e observed)

private theorem interval_split_ratio_lower (E : PTm n) (hE : Γ ⊢[PRAAx] le one E) :
    Γ ⊢[PRAAx] rationalLE (fraction (num 179) (num 8010))
      (interval (num 45) (num 44) (two*E)) := by
  let Q := two*E
  let L := horizon (num 45) (num 44) Q
  let F := fact L
  let U := Q*num 45
  let V := Q*num 44
  let W := E*num 89
  have hU : Γ ⊢[PRAAx] E*(num 89+one) ≐ U := by dsimp only [U,Q]; ipra_ring
  have hW : Γ ⊢[PRAAx] E*(num 88+one) ≐ W := by dsimp only [W]; ipra_ring
  have hV : Γ ⊢[PRAAx] E*num 88 ≐ V := by dsimp only [V,Q]; ipra_ring
  have uL : Γ ⊢[PRAAx] le U L := RationalHarmonicInterval.left_horizon _ _ _
  have wL : Γ ⊢[PRAAx] le W L :=
    le_trans (le_of_eq_add (d := E) (by dsimp only [U,Q,W]; ipra_ring)) uL
  have first := (GaussianHarmonicIntervalLinearRemainder.rectangles (num 88) one E L
    (Common.one_le_succ (num 87)) hE (le_congr hW.eqSymm (.eqRefl _) wL)).andE₁
  have second := (GaussianHarmonicIntervalLinearRemainder.rectangles (num 89) one E L
    (Common.one_le_succ (num 88)) hE (le_congr hU.eqSymm (.eqRefl _) uL)).andE₁
  have rectangle (c x y : PTm n) (e : Γ ⊢[PRAAx] c+one ≐ y)
      (ex : Γ ⊢[PRAAx] E*c ≐ x) (ey : Γ ⊢[PRAAx] E*(c+one) ≐ E*y)
      (H : Γ ⊢[PRAAx] le ((c+one)*S (E*c) F+one*F) ((c+one)*S (E*(c+one)) F)) :
      Γ ⊢[PRAAx] le (y*S x F+F) (y*S (E*y) F) :=
    le_congr (congrAdd (congrMul e (congrAp2 (sumF hB) ex (.eqRefl _))) (one_mul F))
      (congrMul e (congrAp2 (sumF hB) ey (.eqRefl _))) H
  have left := rectangle (num 88) V (num 89) (by ipra_ring) hV hW first
  have right := rectangle (num 89) W (num 90) (by ipra_ring) (.eqRefl _) (by ipra_ring) second
  have sum : Γ ⊢[PRAAx] le (num 8010*S V F+num 179*F) (num 8010*S U F) := by
    have right' := le_congr (.eqRefl _) (congrMul (.eqRefl _) (congrAp2 (sumF hB)
      (show Γ ⊢[PRAAx] E*num 90 ≐ U by dsimp only [U,Q]; ipra_ring) (.eqRefl _))) right
    ipra_le 90*sl left + 89*sl right'
  let D : PTm n := num 8010
  have hD : Γ ⊢[PRAAx] le one D := Common.one_le_succ (num 8009)
  have delta := natEq (eq_add_of_le sum)
  apply order_of_representations _ _ _ _ D F
    (fraction_represents (num 179) D hD) (common_value (num 45) (num 44) Q L) hD
    (GammaEulerMesh.factorial_positive L)
  apply zle_of_toZ (monus (num 8010*S U F) (num 8010*S V F+num 179*F))
  simp only [ZT.toZ_mul, ZT.toZ_ofNat]
  simp only [numerator, ZT.toZ]
  dsimp only [D,U,V] at delta ⊢
  ipra_simps
  linear_combination -delta

private theorem charge_argument_positive (q j : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] le one (chargeArgument q j) := by
  have c : Γ ⊢[PRAAx] le one (num 1600 : PTm n) := Common.one_le_succ (num 1599)
  have u : Γ ⊢[PRAAx] le one (j+num 8) := le_trans (Common.one_le_succ (num 7)) (le_add_left _ _)
  exact Common.one_le_mul _ _ (Common.one_le_mul _ _ (Common.one_le_mul _ _ c hq) u) u

/-- The `(45/44)^C` disk comparison is paid at the original constant 45
by the upper harmonic numerator. Splitting the unit radius rectangle
provides enough slack to absorb the finite power error at the same mesh. -/
theorem disk_count_le_upper_charge (q j C : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hc : Γ ⊢[PRAAx] le (pw (num 45) C) (chargeArgument q j*pw (num 44) C)) :
    Γ ⊢[PRAAx] le (denominator q j (num 16)*C) (num 45*upperNumerator q j (num 16)) := by
  let P : PTm n := num 16
  let D : PTm n := num 8010
  let H : PTm n := num 179
  let E : PTm n := fineScale
  let Q := E*P
  let A := lowerNumerator q j P
  let B := denominator q j P
  let U := upperNumerator q j P
  let F := fact (P*chargeArgument q j)
  have hp : Γ ⊢[PRAAx] le one P := Common.one_le_succ (num 15)
  have hD : Γ ⊢[PRAAx] le one D := Common.one_le_succ (num 8009)
  have hQ : Γ ⊢[PRAAx] le one Q := Common.one_le_mul _ _ fineScale_positive hp
  have hB := denominator_positive q j P hp
  have hN := charge_argument_positive q j hq
  have basic := interval_split_ratio_lower (Γ := Γ) (num 16384) (Common.one_le_succ (num 16383))
  have eq : Γ ⊢[PRAAx] interval (num 45) (num 44) (two*num 16384) ≐
      interval (num 45) (num 44) Q := by
    have meshEq : Γ ⊢[PRAAx] two*num 16384 ≐ Q := by dsimp only [Q,E,P,fineScale]; ipra_ring
    ipra_congr (interval (num 45) (num 44) (var 0) : PTm 1) with [meshEq]
  have strong := interval_power_lower_of_ratio (num 45) (num 44) C Q H D
    (Common.one_le_succ (num 44)) (Common.one_le_succ (num 43)) hQ hD (rationalLE_congr (.eqRefl _) eq basic)
  have cap := radius_power_le_harmonic_interval_of_ratio (num 45) (num 44) (chargeArgument q j) C (fraction (C*H) D)
    (Common.one_le_succ (num 43)) hN hc strong
  have sum := represented_nat_add A one B P _ _ (fraction_represents A B hB) (fraction_represents one P hp)
  have addUpper : Γ ⊢[PRAAx] add (fraction A B) (fraction one P) ≐ fraction U B := by
    apply RationalFiniteSum.canonical_equal _ _ _ _ (B*P) B
      (RationalArithmetic.add_guard _ _) (RationalNormalForm.normalize_well_formed _ _ hB)
      sum (fraction_represents U B hB) (Common.one_le_mul _ _ hB hp) hB
    apply ZT.derive
    simp only [ZT.toZ_mul, ZT.toZ_ofNat]
    change Groth.ι (LeanProofs.IPRA.Q.mk Γ (A*P+one*(P*F)))*Groth.ι (LeanProofs.IPRA.Q.mk Γ (P*F)) =
      Groth.ι (LeanProofs.IPRA.Q.mk Γ (A+F))*Groth.ι (LeanProofs.IPRA.Q.mk Γ ((P*F)*P))
    ipra_simps
    ring
  have r := rationalLE_congr (.eqRefl _) (RationalAlgebra.add_congr
    ((RationalAlgebra.add_congr (report_interval_fraction q j hN) (.eqRefl _)).eqTrans addUpper) (.eqRefl _)) cap
  have rhs := represented_nat_add U (two*C) B Q _ _ (fraction_represents U B hB) (fraction_represents (two*C) Q hQ)
  have cleared := GaussianRationalMetric.comparison_to_cleared _ _ _ _ _ _
    (fraction_represents (C*H) D hD) rhs r
  have absorb : Γ ⊢[PRAAx] le ((num 178*Q+two*D)*(B*C)) ((H*Q)*(B*C)) := by
    refine mul_le_mul_right (B*C) (le_of_eq_add (d := num 16748) ?_)
    dsimp only [H,Q,E,P,D,fineScale]
    ipra_ring
  have canceled : Γ ⊢[PRAAx] le ((num 178*Q)*(B*C)) ((num 178*Q)*(num 45*U)) := by
    have cut : Γ ⊢[PRAAx] le ((num 178*Q+two*D)*(B*C)) ((D*Q)*U+(two*D)*(B*C)) :=
      le_trans absorb (le_congr (by ipra_ring) (by ipra_ring) cleared)
    have moved : Γ ⊢[PRAAx] le ((num 178*Q)*(B*C)+(two*D)*(B*C))
        ((num 178*Q)*(num 45*U)+(two*D)*(B*C)) :=
      le_congr (by ipra_ring) (by dsimp only [D]; ipra_ring) cut
    exact le_of_add_le_add_right moved
  exact Common.mul_cancel_le (Common.one_le_mul _ _ (Common.one_le_succ (num 177)) hQ) canceled

private theorem interval_tight_ratio_lower (E : PTm n) (hE : Γ ⊢[PRAAx] le one E) :
    Γ ⊢[PRAAx] rationalLE (fraction (num 55) (num 756))
      (interval (num 14) (num 13) (two*E)) := by
  let Q := two*E
  let L := horizon (num 14) (num 13) Q
  let F := fact L
  let U := Q*num 14
  let V := Q*num 13
  let W := E*num 27
  have hU : Γ ⊢[PRAAx] E*(num 27+one) ≐ U := by dsimp only [U,Q]; ipra_ring
  have hW : Γ ⊢[PRAAx] E*(num 26+one) ≐ W := by dsimp only [W]; ipra_ring
  have hV : Γ ⊢[PRAAx] E*num 26 ≐ V := by dsimp only [V,Q]; ipra_ring
  have uL : Γ ⊢[PRAAx] le U L := RationalHarmonicInterval.left_horizon _ _ _
  have wL : Γ ⊢[PRAAx] le W L :=
    le_trans (le_of_eq_add (d := E) (by dsimp only [U,Q,W]; ipra_ring)) uL
  have first := (GaussianHarmonicIntervalLinearRemainder.rectangles (num 26) one E L
    (Common.one_le_succ (num 25)) hE (le_congr hW.eqSymm (.eqRefl _) wL)).andE₁
  have second := (GaussianHarmonicIntervalLinearRemainder.rectangles (num 27) one E L
    (Common.one_le_succ (num 26)) hE (le_congr hU.eqSymm (.eqRefl _) uL)).andE₁
  have rectangle (c x y : PTm n) (e : Γ ⊢[PRAAx] c+one ≐ y)
      (ex : Γ ⊢[PRAAx] E*c ≐ x) (ey : Γ ⊢[PRAAx] E*(c+one) ≐ E*y)
      (H : Γ ⊢[PRAAx] le ((c+one)*S (E*c) F+one*F) ((c+one)*S (E*(c+one)) F)) :
      Γ ⊢[PRAAx] le (y*S x F+F) (y*S (E*y) F) :=
    le_congr (congrAdd (congrMul e (congrAp2 (sumF hB) ex (.eqRefl _))) (one_mul F))
      (congrMul e (congrAp2 (sumF hB) ey (.eqRefl _))) H
  have left := rectangle (num 26) V (num 27) (by ipra_ring) hV hW first
  have right := rectangle (num 27) W (num 28) (by ipra_ring) (.eqRefl _) (by ipra_ring) second
  have sum : Γ ⊢[PRAAx] le (num 756*S V F+num 55*F) (num 756*S U F) := by
    have right' := le_congr (.eqRefl _) (congrMul (.eqRefl _) (congrAp2 (sumF hB)
      (show Γ ⊢[PRAAx] E*num 28 ≐ U by dsimp only [U,Q]; ipra_ring) (.eqRefl _))) right
    ipra_le 28*sl left + 27*sl right'
  let D : PTm n := num 756
  have hD : Γ ⊢[PRAAx] le one D := Common.one_le_succ (num 755)
  have delta := natEq (eq_add_of_le sum)
  apply order_of_representations _ _ _ _ D F
    (fraction_represents (num 55) D hD) (common_value (num 14) (num 13) Q L) hD
    (GammaEulerMesh.factorial_positive L)
  apply zle_of_toZ (monus (num 756*S U F) (num 756*S V F+num 55*F))
  simp only [ZT.toZ_mul, ZT.toZ_ofNat]
  simp only [numerator, ZT.toZ]
  dsimp only [D,U,V] at delta ⊢
  ipra_simps
  linear_combination -delta

/-- The `(14/13)^C` disk comparison is paid at the original crossed-root constant 14
by the upper harmonic numerator. Splitting the unit radius rectangle
provides enough slack to absorb the finite power error at the same mesh. -/
theorem tight_disk_count_le_upper_charge (q j C : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hc : Γ ⊢[PRAAx] le (pw (num 14) C) (chargeArgument q j*pw (num 13) C)) :
    Γ ⊢[PRAAx] le (denominator q j (num 16)*C) (num 14*upperNumerator q j (num 16)) := by
  let P : PTm n := num 16
  let D : PTm n := num 756
  let H : PTm n := num 55
  let E : PTm n := fineScale
  let Q := E*P
  let A := lowerNumerator q j P
  let B := denominator q j P
  let U := upperNumerator q j P
  let F := fact (P*chargeArgument q j)
  have hp : Γ ⊢[PRAAx] le one P := Common.one_le_succ (num 15)
  have hD : Γ ⊢[PRAAx] le one D := Common.one_le_succ (num 755)
  have hQ : Γ ⊢[PRAAx] le one Q := Common.one_le_mul _ _ fineScale_positive hp
  have hB := denominator_positive q j P hp
  have hN := charge_argument_positive q j hq
  have basic := interval_tight_ratio_lower (Γ := Γ) (num 16384) (Common.one_le_succ (num 16383))
  have eq : Γ ⊢[PRAAx] interval (num 14) (num 13) (two*num 16384) ≐
      interval (num 14) (num 13) Q := by
    have meshEq : Γ ⊢[PRAAx] two*num 16384 ≐ Q := by dsimp only [Q,E,P,fineScale]; ipra_ring
    ipra_congr (interval (num 14) (num 13) (var 0) : PTm 1) with [meshEq]
  have strong := interval_power_lower_of_ratio (num 14) (num 13) C Q H D
    (Common.one_le_succ (num 13)) (Common.one_le_succ (num 12)) hQ hD (rationalLE_congr (.eqRefl _) eq basic)
  have cap := radius_power_le_harmonic_interval_of_ratio (num 14) (num 13) (chargeArgument q j) C (fraction (C*H) D)
    (Common.one_le_succ (num 12)) hN hc strong
  have sum := represented_nat_add A one B P _ _ (fraction_represents A B hB) (fraction_represents one P hp)
  have addUpper : Γ ⊢[PRAAx] add (fraction A B) (fraction one P) ≐ fraction U B := by
    apply RationalFiniteSum.canonical_equal _ _ _ _ (B*P) B
      (RationalArithmetic.add_guard _ _) (RationalNormalForm.normalize_well_formed _ _ hB)
      sum (fraction_represents U B hB) (Common.one_le_mul _ _ hB hp) hB
    apply ZT.derive
    simp only [ZT.toZ_mul, ZT.toZ_ofNat]
    change Groth.ι (LeanProofs.IPRA.Q.mk Γ (A*P+one*(P*F)))*Groth.ι (LeanProofs.IPRA.Q.mk Γ (P*F)) =
      Groth.ι (LeanProofs.IPRA.Q.mk Γ (A+F))*Groth.ι (LeanProofs.IPRA.Q.mk Γ ((P*F)*P))
    ipra_simps
    ring
  have r := rationalLE_congr (.eqRefl _) (RationalAlgebra.add_congr
    ((RationalAlgebra.add_congr (report_interval_fraction q j hN) (.eqRefl _)).eqTrans addUpper) (.eqRefl _)) cap
  have rhs := represented_nat_add U (two*C) B Q _ _ (fraction_represents U B hB) (fraction_represents (two*C) Q hQ)
  have cleared := GaussianRationalMetric.comparison_to_cleared _ _ _ _ _ _
    (fraction_represents (C*H) D hD) rhs r
  have absorb : Γ ⊢[PRAAx] le ((num 54*Q+two*D)*(B*C)) ((H*Q)*(B*C)) := by
    refine mul_le_mul_right (B*C) (le_of_eq_add (d := num 31256) ?_)
    dsimp only [H,Q,E,P,D,fineScale]
    ipra_ring
  have canceled : Γ ⊢[PRAAx] le ((num 54*Q)*(B*C)) ((num 54*Q)*(num 14*U)) := by
    have cut : Γ ⊢[PRAAx] le ((num 54*Q+two*D)*(B*C)) ((D*Q)*U+(two*D)*(B*C)) :=
      le_trans absorb (le_congr (by ipra_ring) (by ipra_ring) cleared)
    have moved : Γ ⊢[PRAAx] le ((num 54*Q)*(B*C)+(two*D)*(B*C))
        ((num 54*Q)*(num 14*U)+(two*D)*(B*C)) :=
      le_congr (by ipra_ring) (by dsimp only [D]; ipra_ring) cut
    exact le_of_add_le_add_right moved
  exact Common.mul_cancel_le (Common.one_le_mul _ _ (Common.one_le_succ (num 53)) hQ) canceled

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedDiskCountCharge
