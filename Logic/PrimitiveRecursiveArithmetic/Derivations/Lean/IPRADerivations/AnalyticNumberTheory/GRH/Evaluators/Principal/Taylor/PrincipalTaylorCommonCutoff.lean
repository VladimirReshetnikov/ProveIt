import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Taylor.PrincipalTaylorDensitySlope
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Taylor.PrincipalTaylorCommonClock
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Taylor.PrincipalTaylorOriginalCutoff

/-! The common-clock stored principal coefficient has a cutoff
bound from the centered character variation and the literal mean
pole suffix. -/

set_option autoImplicit false
set_option maxHeartbeats 210000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalTaylorCommonCutoff

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalHorner (canonical qadd qmul)
open GaussianRationalMetric (bounded qsub distanceBounded)
open GaussianRationalReciprocal (bound_congr power)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianReciprocalHorner (qmul_associative qadd_commutative)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr qsub_congr)
open GaussianRationalRoundedPower (multiplication_difference distance_mul_left_one)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianRationalCoefficientScaling (qmul_add)
open GaussianRationalSumAlgebra (qadd_associative qadd_swap_tail)
open GaussianRationalFiniteSum (add_shuffle)
open GaussianNameArithmetic (sum_difference)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded radius_congr)
open PrincipalTaylorCommonClock (commonCoefficient add_distances)
open PrincipalTaylorCoefficientProgram (coefficient)
open PrincipalTaylorCenteringReadback (plainCoefficient decomposition)
open PrincipalTaylorPoleCorrection (mean boundaryCoefficient)
open PrincipalTaylorCommonFold (shift_succ)
open PrincipalTaylorCommonHead (degree_row)
open PrincipalTaylorCenteredTail (centered_cutoff_distance_at)
open PrincipalTaylorDensitySlope (density_slope_split)
open PrincipalTaylorMeanPoleReadback (mean_pole_suffix_bound_at)
open PrincipalTaylorPoleTail (suffix)
open PrincipalMeanFreeTable (centeredTable)
open NonprincipalTaylorWideWeight (radiusNumerator radiusNumeratorAt contract_scaled_distance_at)
open NonprincipalOuterExponentialStep (outerScaleAt)
open NonprincipalOuterGainDyadicRate (blockWidth)
open NonprincipalOuterTaylorAbelRows (dropFactor)
open QuarticTaylorCoefficientProgram (anchor)
open RetainedTaylorWideCutoffTail (reducedAnchor anchor_decomposition)
open RetainedTaylorDegreeBudget (innerNumerator outerNumerator blockSize radius_numerators)
open PrincipalTaylorOriginalCutoff (degreeCost degree_distance)
open PrincipalTaylorCommonPoleTable (table table_length)
open PrincipalTaylorCommonFold (table_weighted_row)
open GaussianRationalHorner (evaluate hornerF)
open GaussianRationalPowerExpansion (terms terms_length power_expansion)
open GaussianEuclideanPolynomialMajorant (entryBody horner_sum)
open GaussianRationalRiemannRefinement (termsDistance sum_distance)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem swap_product (a b c : PTm n) :
    Γ ⊢[PRAAx] qmul a (qmul b c) ≐ qmul b (qmul a c) :=
  (qmul_associative _ _ _).eqSymm.eqTrans
    ((qmul_congr (qmul_commutative _ _) (.eqRefl _)).eqTrans (qmul_associative _ _ _))

def centered (q N p A z j : PTm n) : PTm n :=
  qmul (power z j) (NonprincipalTaylorCoefficientProgram.coefficient (centeredTable q) N p q A j)

private def centerTerm (q N p a z j : PTm n) : PTm n :=
  let A := succ (succ a)
  qadd (qmul (radiusPoint (succ a) one) (centered q N p A z (succ j)))
    (qmul z (centered q N p A z j))

private def densityTerm (N p a z j : PTm n) : PTm n :=
  let A := succ (succ a)
  qadd (qmul (radiusPoint (succ a) one) (plainCoefficient N p A z (succ j)))
    (qmul z (plainCoefficient N p A z j))

private def poleTerm (q N p a z j : PTm n) : PTm n :=
  qmul (power z (succ j)) (boundaryCoefficient q N p (succ (succ a)) (succ j))

/-- Evaluate one positive Taylor coefficient as its two centered terms,
the corresponding two density terms, and the literal pole boundary. -/
theorem common_coefficient_split (q N p a z j : PTm n) (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) :
    let A := succ (succ a)
    Γ ⊢[PRAAx] qmul (power z (succ j)) (commonCoefficient q N p A (succ j)) ≐
      qadd (centerTerm q N p a z j) (qadd (qmul (mean q) (densityTerm N p a z j)) (poleTerm q N p a z j)) := by
  let A := succ (succ a)
  let m := radiusPoint (succ a) one
  let Z := power z (succ j)
  let S := coefficient N p q A (succ j)
  let V := coefficient N p q A j
  let P := boundaryCoefficient q N p A (succ j)
  let M := mean q
  let G := GaussianDominantPairAlgebra.radiusPoint (monus one (eqb (succ j) zero)) one
  have head : Γ ⊢[PRAAx] qmul Z (qmul (radiusPoint (monus A one) one) S) ≐ qmul m (qmul Z S) :=
    (qmul_congr (.eqRefl _) (qmul_congr
      (radius_congr ((succ_monus_succ (succ a) zero).eqTrans (monus_zero _)) (.eqRefl _)) (.eqRefl _))).eqTrans
      (swap_product _ _ _)
  have prev : Γ ⊢[PRAAx] qmul Z (qmul G (coefficient N p q A (monus (succ j) one))) ≐
      qmul z (qmul (power z j) V) :=
    (qmul_commutative _ _).eqTrans ((shift_succ q N p A z j hq).eqTrans
      (qmul_congr (.eqRefl _) ((degree_row q N p A z j hq).eqTrans (qmul_commutative _ _))))
  have split : Γ ⊢[PRAAx] qmul Z (commonCoefficient q N p A (succ j)) ≐
      qadd (qadd (qmul m (qmul Z S)) (qmul z (qmul (power z j) V))) (qmul Z P) :=
    (qmul_add _ _ _).eqTrans
      (qadd_congr ((qmul_add _ _ _).eqTrans (qadd_congr head prev)) (.eqRefl _))
  let c := centered q N p A z (succ j)
  let d := centered q N p A z j
  let h := plainCoefficient N p A z (succ j)
  let o := plainCoefficient N p A z j
  have leading : Γ ⊢[PRAAx] qmul m (qmul Z S) ≐ qadd (qmul m c) (qmul M (qmul m h)) :=
    (qmul_congr (.eqRefl _) (decomposition q N p A z (succ j) hq)).eqTrans
      ((qmul_add _ _ _).eqTrans (qadd_congr (.eqRefl _) (swap_product _ _ _)))
  have previous : Γ ⊢[PRAAx] qmul z (qmul (power z j) V) ≐ qadd (qmul z d) (qmul M (qmul z o)) :=
    (qmul_congr (.eqRefl _) (decomposition q N p A z j hq)).eqTrans
      ((qmul_add _ _ _).eqTrans (qadd_congr (.eqRefl _) (swap_product _ _ _)))
  have join : Γ ⊢[PRAAx] qadd (qmul m (qmul Z S)) (qmul z (qmul (power z j) V)) ≐
      qadd (centerTerm q N p a z j) (qmul M (densityTerm N p a z j)) :=
    (qadd_congr leading previous).eqTrans
      ((add_shuffle _ _ _ _).eqTrans (qadd_congr (.eqRefl _) (qmul_add _ _ _).eqSymm))
  exact split.eqTrans ((qadd_congr join (.eqRefl _)).eqTrans (qadd_associative _ _ _))

private theorem centered_distance_at (f : ℕ) (q H L p J a z j s : PTm n)
    (hf : Γ ⊢[PRAAx] le one (num f)) (hA : Γ ⊢[PRAAx] anchor J ≐ succ (succ a)) (hq : Γ ⊢[PRAAx] le one q)
    (hz : Γ ⊢[PRAAx] bounded z (radiusNumeratorAt f (succ a)) (succ (num f)))
    (hc : Γ ⊢[PRAAx] canonical z) (hH : Γ ⊢[PRAAx] le (unit (blockWidth f*s)) H) :
    let A := succ (succ a)
    Γ ⊢[PRAAx] distanceBounded (centered q (H+L) p A z j) (centered q H p A z j)
      (two*(q*two)*(dropFactor f*A)+two*(q*two)) (unit s) := by
  let A := succ (succ a)
  let Z := power (outerScaleAt (num f) (succ a)) j
  let T := centeredTable q
  let C (N : PTm n) := NonprincipalTaylorCoefficientProgram.coefficient T N p q A j
  have hπ : Γ ⊢[PRAAx] pred (anchor J) ≐ succ a := (congrPred hA).eqTrans (pred_succ _)
  have powEq : Γ ⊢[PRAAx] power (outerScaleAt (num f) (pred (anchor J))) j ≐ Z := by
    ipra_congr (power (outerScaleAt (num f) (var 0)) (var 1) : PTm 2) with [hπ,.eqRefl j] using [Z,NonprincipalOuterExponentialStep.outerScaleAt,PTm.subst_num]
  have eq (N : PTm n) : Γ ⊢[PRAAx] NonprincipalTaylorCoefficientProgram.coefficient T N p q (anchor J) j ≐ C N := by
    ipra_congr (NonprincipalTaylorCoefficientProgram.coefficient (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
      with [.eqRefl _ , .eqRefl _, .eqRefl _, .eqRefl _, hA, .eqRefl _]
  have radius : Γ ⊢[PRAAx] two*(q*two)*(dropFactor f*anchor J)+two*(q*two) ≐
      two*(q*two)*(dropFactor f*A)+two*(q*two) :=
    congrAdd (congrMul (.eqRefl _) (congrMul (.eqRefl _) hA)) (.eqRefl _)
  have raw := centered_cutoff_distance_at f q H p J j L s hq (le_trans hH (le_succ_self H))
  exact contract_scaled_distance_at f (succ a) j z (C (H+L)) (C H) _ _ hf hc hz (unit_positive s)
    (distance_congr (qmul_congr powEq (eq (H+L))) (qmul_congr powEq (eq H)) radius (.eqRefl _) raw)

def cutoffCost (q A : PTm n) : PTm n :=
  let C := two*(q*two)*(num 514*A)+two*(q*two)
  (A+A)*C+(num 1028*A*A+num 4*A)

ipra_subst cutoffCost [PTm.subst_num,two]

def cutoffCostAt (f : ℕ) (q A : PTm n) : PTm n :=
  let C := two*(q*two)*(dropFactor f*A)+two*(q*two)
  (A+A)*C+((num 4*blockWidth f)*A*A+num 4*A)

ipra_subst cutoffCostAt [PTm.subst_num,two,NonprincipalOuterGainDyadicRate.subst_blockWidth,
  dropFactor]

private theorem original_width (H s : PTm n) (hH : Γ ⊢[PRAAx] le (unit (num 257*s)) H) :
    Γ ⊢[PRAAx] le (unit (blockWidth 127*s)) H :=
  le_congr (congrAp2 powF (by change Γ ⊢[PRAAx] num 257*s ≐ succ (two*succ (num 127))*s; ipra_ring)
    (.eqRefl two)) (.eqRefl _) hH

private theorem original_cost (q A : PTm n) : Γ ⊢[PRAAx] cutoffCostAt 127 q A ≐ cutoffCost q A := by
  change Γ ⊢[PRAAx]
    (A+A)*(two*(q*two)*(num 514*A)+two*(q*two))+((num 4*succ (two*succ (num 127)))*A*A+num 4*A) ≐
    (A+A)*(two*(q*two)*(num 514*A)+two*(q*two))+(num 1028*A*A+num 4*A)
  ipra_ring

/-- The full common-clock coefficient comparison for positive degrees,
with the original pole boundary and the same cutoff for both folds. -/
theorem cutoff_distance_succ_at (f : ℕ) (q H L p J a z j s : PTm n)
    (hf : Γ ⊢[PRAAx] le one (num f)) (hA : Γ ⊢[PRAAx] anchor J ≐ succ (succ a)) (hq : Γ ⊢[PRAAx] le one q)
    (hc : Γ ⊢[PRAAx] canonical z)
    (hz : Γ ⊢[PRAAx] bounded z (radiusNumeratorAt f (succ a)) (succ (num f)))
    (hH : Γ ⊢[PRAAx] le (unit (blockWidth f*s)) H) :
    let A := succ (succ a)
    let Z := power z (succ j)
    Γ ⊢[PRAAx] distanceBounded (qmul Z (commonCoefficient q (H+L) p A (succ j)))
      (qmul Z (commonCoefficient q H p A (succ j))) (cutoffCostAt f q A) (unit s) := by
  let A := succ (succ a)
  let m := succ a
  let M := mean q
  let Z := power z (succ j)
  let D := unit s
  let C := two*(q*two)*(dropFactor f*A)+two*(q*two)
  let B (N : PTm n) := centerTerm q N p a z j
  let U (N : PTm n) := densityTerm N p a z j
  let P (N : PTm n) := poleTerm q N p a z j
  let N := H+L
  have hD : Γ ⊢[PRAAx] le one D := unit_positive s
  have hd : Γ ⊢[PRAAx] le one (succ (num f) : PTm n) := Common.one_le_succ (num f)
  have narrow : Γ ⊢[PRAAx] le (radiusNumeratorAt f m*one) (A*succ (num f)) :=
    le_of_eq_add (d := one) (by unfold radiusNumeratorAt A m; ipra_ring)
  have hzA : Γ ⊢[PRAAx] bounded z A one :=
    GaussianCoefficientNameBounds.bounded_radius_mono _ _ _ _ _ hd (le_refl _) narrow hz
  have center : Γ ⊢[PRAAx] distanceBounded (B N) (B H) (m*C+A*C) D :=
    add_distances hD
      (distance_mul_left_one hD (radius_bounded m one (le_refl _))
        (centered_distance_at f q H L p J a z (succ j) s hf hA hq hz hc hH))
      (distance_mul_left_one hD hzA (centered_distance_at f q H L p J a z j s hf hA hq hz hc hH))
  have d₁ : Γ ⊢[PRAAx] qsub (U N) (U H) ≐ suffix p a z (succ H) L j :=
    (sum_difference _ _ _ _).eqTrans
      ((qadd_congr (multiplication_difference _ _ _) (multiplication_difference _ _ _)).eqTrans
        (density_slope_split p a z H L j).eqSymm)
  have input : Γ ⊢[PRAAx] qsub (qadd (qmul M (U N)) (P N)) (qadd (qmul M (U H)) (P H)) ≐
      qadd (qsub (P N) (P H)) (qmul M (suffix p a z (succ H) L j)) :=
    (sum_difference _ _ _ _).eqTrans
      ((qadd_congr ((multiplication_difference _ _ _).eqTrans (qmul_congr (.eqRefl _) d₁)) (.eqRefl _)).eqTrans
        (qadd_commutative _ _))
  have pole : Γ ⊢[PRAAx] distanceBounded (qadd (qmul M (U N)) (P N)) (qadd (qmul M (U H)) (P H))
      ((num 4*blockWidth f)*A*A+num 4*A) D :=
    bound_congr input.eqSymm (.eqRefl _) (.eqRefl _) (mean_pole_suffix_bound_at f q p a z H L j s hf hq hc hz hH)
  have comb := add_distances hD center pole
  have mono : Γ ⊢[PRAAx] le (m*C+A*C+((num 4*blockWidth f)*A*A+num 4*A)) (cutoffCostAt f q A) :=
    le_congr (.eqRefl _) (by unfold cutoffCostAt; change Γ ⊢[PRAAx]
      A*C+A*C+((num 4*blockWidth f)*A*A+num 4*A) ≐ (A+A)*C+((num 4*blockWidth f)*A*A+num 4*A); ipra_ring)
      (add_le_add_right ((num 4*blockWidth f)*A*A+num 4*A) (add_le_add_right (A*C) (mul_le_mul_right C (le_succ_self m))))
  exact distance_congr (common_coefficient_split q N p a z j (Common.pos_of_one_le hq)).eqSymm
    (common_coefficient_split q H p a z j (Common.pos_of_one_le hq)).eqSymm (.eqRefl _) (.eqRefl _)
    (GaussianCoefficientNameBounds.bounded_radius_mono_same hD mono comb)

theorem cutoff_distance_succ (q H L p J a z j s : PTm n)
    (hA : Γ ⊢[PRAAx] anchor J ≐ succ (succ a)) (hq : Γ ⊢[PRAAx] le one q)
    (hc : Γ ⊢[PRAAx] canonical z)
    (hz : Γ ⊢[PRAAx] bounded z (radiusNumerator (succ a)) (num 128))
    (hH : Γ ⊢[PRAAx] le (unit (num 257*s)) H) :
    let A := succ (succ a)
    let Z := power z (succ j)
    Γ ⊢[PRAAx] distanceBounded (qmul Z (commonCoefficient q (H+L) p A (succ j)))
      (qmul Z (commonCoefficient q H p A (succ j))) (cutoffCost q A) (unit s) := by
  exact distance_congr (.eqRefl _) (.eqRefl _) (original_cost _ _) (.eqRefl _)
    (cutoff_distance_succ_at 127 q H L p J a z j s (Common.one_le_succ (num 126)) hA hq hc hz
      (original_width H s hH))

private theorem reduced_positive (J : PTm n) : Γ ⊢[PRAAx] le one (reducedAnchor J) := by
  let W := J+num 12
  have hw : Γ ⊢[PRAAx] le one W :=
    le_trans (Common.one_le_succ (num 11)) (le_add_left (num 12) J)
  have first : Γ ⊢[PRAAx] le (pw two (num 10)) (anchor J) :=
    le_congr (Common.mul_one_right _) (.eqRefl _)
      (mul_le_mul_left (pw two (num 10)) (pw_one_le hw two))
  have hA : Γ ⊢[PRAAx] le (num 1024) (anchor J) :=
    le_congr (pw_numeral 2 10) (.eqRefl _) first
  have low : Γ ⊢[PRAAx] le (num 4) (anchor J) :=
    le_trans (le_of_eq_add (d := num 1020) (by ipra_ring)) hA
  exact Common.one_le_monus_of_lt (num 3) (anchor J) low

theorem report_integral_radius (J z : PTm n)
    (hz : Γ ⊢[PRAAx] bounded z (innerNumerator J) (num 128)) :
    Γ ⊢[PRAAx] bounded z (anchor J) one := by
  have h128 : Γ ⊢[PRAAx] le one (num 128 : PTm n) := Common.one_le_succ (num 127)
  have next : Γ ⊢[PRAAx] le (innerNumerator J) (outerNumerator J) := le_succ_self _
  have blk : Γ ⊢[PRAAx] blockSize J ≐ anchor J*num 128 :=
    (congrMul (pw_numeral 2 7) (.eqRefl _)).eqTrans (mul_comm _ _)
  exact GaussianCoefficientNameBounds.bounded_radius_mono _ _ _ _ _ h128 (le_refl _)
    (le_congr (Common.mul_one_right _).eqSymm blk
      (le_trans next (radius_numerators J).andE₂.andE₁)) hz

private theorem original_outer_radius (J z : PTm n)
    (hz : Γ ⊢[PRAAx] bounded z (innerNumerator J) (num 128)) :
    Γ ⊢[PRAAx] bounded z (radiusNumerator (succ (succ (reducedAnchor J)))) (num 128) := by
  let m := succ (succ (reducedAnchor J))
  let A := anchor J
  let R := radiusNumerator m
  have split : Γ ⊢[PRAAx] A ≐ succ m :=
    (anchor_decomposition J).eqTrans (by dsimp only [m]; ipra_ring)
  have h128 : Γ ⊢[PRAAx] le one (num 128 : PTm n) := Common.one_le_succ (num 127)
  have align : Γ ⊢[PRAAx] succ R ≐ succ (outerNumerator J) := by
    have lift : Γ ⊢[PRAAx] succ R ≐ num 128*succ m := by dsimp only [R,radiusNumerator]; ipra_ring
    exact lift.eqTrans ((congrMul (.eqRefl _) split.eqSymm).eqTrans
      ((congrMul (pw_numeral 2 7).eqSymm (.eqRefl A)).eqTrans (radius_numerators J).andE₂.andE₂))
  have cap : Γ ⊢[PRAAx] le (innerNumerator J) R :=
    le_congr (.eqRefl _) (succ_inj align).eqSymm (le_succ_self _)
  exact GaussianCoefficientNameBounds.bounded_radius_mono _ _ _ _ _ h128 h128 (mul_le_mul_right _ cap) hz

private theorem degree_zero_distance_at (f : ℕ) (q H L p J z s : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hc : Γ ⊢[PRAAx] canonical z)
    (hz : Γ ⊢[PRAAx] bounded z (anchor J) one)
    (hH : Γ ⊢[PRAAx] le (unit s) H) :
    let A := anchor J
    let Z := power z zero
    Γ ⊢[PRAAx] distanceBounded (qmul Z (commonCoefficient q (H+L) p A zero))
      (qmul Z (commonCoefficient q H p A zero)) (cutoffCostAt f q A) (unit s) := by
  let A := anchor J
  let B := reducedAnchor J
  let U := unit s
  have ha := QuarticTaylorBudgets.anchor_positive (Γ := Γ) J
  have hB := reduced_positive (Γ := Γ) J
  have he := anchor_decomposition (Γ := Γ) J
  have hBA : Γ ⊢[PRAAx] le B A :=
    le_congr (.eqRefl _) he.eqSymm (le_trans (le_succ_self B) (le_add_right (succ B) two))
  have hpos := le_trans (unit_positive (Γ := Γ) _) hH
  have raw := degree_distance q H L p B A zero zero z hq hpos hB hBA hc hz (le_refl zero)
  have read (N : PTm n) : Γ ⊢[PRAAx] qmul (commonCoefficient q N p (succ B+two) zero) (power z zero) ≐
      qmul (power z zero) (commonCoefficient q N p A zero) := by
    have e : Γ ⊢[PRAAx] commonCoefficient q N p (succ B+two) zero ≐ commonCoefficient q N p A zero := by
      ipra_congr (commonCoefficient (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5) with
        [.eqRefl _,.eqRefl _,.eqRefl _,he.eqSymm,.eqRefl _]
    exact (qmul_congr e (.eqRefl _)).eqTrans (qmul_commutative _ _)
  let W := monus (succ B+two) one+A+two
  have cap : Γ ⊢[PRAAx] degreeCost B A zero ≐ W :=
    (congrMul (.eqRefl _) (pw_zero A)).eqTrans (Common.mul_one_right W)
  have denominator : Γ ⊢[PRAAx] H*pw B zero ≐ H :=
    (congrMul (.eqRefl _) (pw_zero B)).eqTrans (Common.mul_one_right H)
  have start := distance_congr (read (H+L)) (read H) cap denominator raw
  have w0 : Γ ⊢[PRAAx] le W (num 4*A) := by
    have first : Γ ⊢[PRAAx] le (monus (succ B+two) one) A :=
      le_congr (.eqRefl _) he.eqSymm (Common.monus_le_self _ _)
    have second : Γ ⊢[PRAAx] le two (two*A) :=
      le_congr (Common.mul_one_right two) (.eqRefl _) (mul_le_mul_left two ha)
    exact le_congr (.eqRefl _) (by ipra_ring)
      (add_le_add₂ (add_le_add_right A first) second)
  have more : Γ ⊢[PRAAx] le (num 4*A) (cutoffCostAt f q A) :=
    le_trans (le_add_left _ _) (le_add_left _ _)
  exact distance_radius_mono _ _ _ _ _ _ hpos (unit_positive s)
    (AnalyticNumberTheory.PhiLower.le_mul_mono (le_trans w0 more) hH) start

theorem report_integral_radius_at (f : ℕ) (J z : PTm n)
    (hz : Γ ⊢[PRAAx] bounded z (radiusNumeratorAt f (succ (succ (reducedAnchor J)))) (succ (num f))) :
    Γ ⊢[PRAAx] bounded z (anchor J) one := by
  let A := anchor J
  let a := succ (reducedAnchor J)
  have hA : Γ ⊢[PRAAx] A ≐ succ (succ a) :=
    (anchor_decomposition J).eqTrans (by dsimp only [a]; ipra_ring)
  let F : PTm n := succ (num f)
  have hd : Γ ⊢[PRAAx] le one F := Common.one_le_succ (num f)
  have narrow : Γ ⊢[PRAAx] le (radiusNumeratorAt f (succ a)*one) (A*F) :=
    le_congr (.eqRefl _) (congrMul hA.eqSymm (.eqRefl _))
      (le_of_eq_add (d := one) (by unfold radiusNumeratorAt F; ipra_ring))
  exact GaussianCoefficientNameBounds.bounded_radius_mono _ _ _ _ _ hd (le_refl _) narrow hz

/-- Both the constant and all positive-degree rows have the same
uniform geometric cutoff payment at the original report disk. -/
theorem cutoff_distance_at (f : ℕ) (q H L p J z j s : PTm n) (hf : Γ ⊢[PRAAx] le one (num f)) (hq : Γ ⊢[PRAAx] le one q)
    (hc : Γ ⊢[PRAAx] canonical z)
    (hz : Γ ⊢[PRAAx] bounded z (radiusNumeratorAt f (succ (succ (reducedAnchor J)))) (succ (num f)))
    (hH : Γ ⊢[PRAAx] le (unit (blockWidth f*s)) H) :
    let A := anchor J
    let Z := power z j
    Γ ⊢[PRAAx] distanceBounded (qmul Z (commonCoefficient q (H+L) p A j))
      (qmul Z (commonCoefficient q H p A j)) (cutoffCostAt f q A) (unit s) := by
  let A := anchor J
  let a := succ (reducedAnchor J)
  have hA : Γ ⊢[PRAAx] A ≐ succ (succ a) :=
    (anchor_decomposition J).eqTrans (by dsimp only [a]; ipra_ring)
  have hzA := report_integral_radius_at f J z hz
  have hs : Γ ⊢[PRAAx] le (unit s) H :=
    le_trans (GaussianExponentialReference.unit_monotone
      (le_congr (one_mul s) (.eqRefl _) (mul_le_mul_right s (Common.one_le_succ _)))) hH
  have read (N : PTm n) {i k B : PTm n} {Δ : List (Fm PTm n)}
      (hj : Δ ⊢[PRAAx] i ≐ k) (ha : Δ ⊢[PRAAx] A ≐ B) :
      Δ ⊢[PRAAx] qmul (power z i) (commonCoefficient q N p A i) ≐
        qmul (power z k) (commonCoefficient q N p B k) := by
    ipra_congr (qmul (power (var 0) (var 1)) (commonCoefficient (var 2) (var 3) (var 4) (var 5) (var 1)) : PTm 6)
      with [.eqRefl z,hj,.eqRefl q,.eqRefl N,.eqRefl p,ha]
  refine (zero_or_succ j).orE ?_ ?_
  · let Δ := (j ≐ zero) :: Γ
    have hj : Δ ⊢[PRAAx] j ≐ zero := Prf.hyp0
    exact distance_congr (read (H+L) hj (.eqRefl A)).eqSymm (read H hj (.eqRefl A)).eqSymm
      (.eqRefl _) (.eqRefl _) (degree_zero_distance_at f q H L p J z s hq.wk hc.wk hzA.wk hs.wk)
  · let Δ := (j ≐ succ (pred j)) :: Γ
    have hj : Δ ⊢[PRAAx] j ≐ succ (pred j) := Prf.hyp0
    have a_eq : Δ ⊢[PRAAx] succ (succ a) ≐ A := hA.wk.eqSymm
    have cost : Δ ⊢[PRAAx] cutoffCostAt f q (succ (succ a)) ≐ cutoffCostAt f q A := by
      ipra_congr (cutoffCostAt f (var 0) (var 1) : PTm 2) with [.eqRefl q,a_eq]
    exact distance_congr (read (H+L) hj hA.wk).eqSymm (read H hj hA.wk).eqSymm cost (.eqRefl _)
      (cutoff_distance_succ_at f q H L p J a z (pred j) s hf.wk hA.wk hq.wk hc.wk hz.wk hH.wk)

theorem cutoff_distance (q H L p J z j s : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hc : Γ ⊢[PRAAx] canonical z)
    (hz : Γ ⊢[PRAAx] bounded z (innerNumerator J) (num 128))
    (hH : Γ ⊢[PRAAx] le (unit (num 257*s)) H) :
    let A := anchor J
    let Z := power z j
    Γ ⊢[PRAAx] distanceBounded (qmul Z (commonCoefficient q (H+L) p A j))
      (qmul Z (commonCoefficient q H p A j)) (cutoffCost q A) (unit s) := by
  exact distance_congr (.eqRefl _) (.eqRefl _) (original_cost _ _) (.eqRefl _)
    (cutoff_distance_at 127 q H L p J z j s (Common.one_le_succ (num 126)) hq hc
      (original_outer_radius J z hz) (original_width H s hH))

private theorem evaluation_terms (q N p A d z : PTm n) :
    Γ ⊢[PRAAx] evaluate (table q N p A d) z ≐
      GaussianRationalFiniteSum.sum entryBody (succ d) (terms (table q N p A d) d z) := by
  let T := table q N p A d
  let E := terms T d z
  exact (power_expansion T d z (table_length q N p A d)).eqTrans
    ((congrAp3 hornerF (terms_length T d z) (.eqRefl _) (.eqRefl _)).eqTrans (horner_sum _ _))

/-- The uniform cutoff payment extends to the original common-clock
Horner evaluation, with its original degree. -/
theorem table_cutoff_distance_at (f : ℕ) (q H L p J z d r s : PTm n) (hf : Γ ⊢[PRAAx] le one (num f)) (hq : Γ ⊢[PRAAx] le one q)
    (hc : Γ ⊢[PRAAx] canonical z)
    (hz : Γ ⊢[PRAAx] bounded z (radiusNumeratorAt f (succ (succ (reducedAnchor J)))) (succ (num f)))
    (hH : Γ ⊢[PRAAx] le (unit (blockWidth f*r)) H)
    (hpay : Γ ⊢[PRAAx] le (succ d*unit s) (unit r)) :
    let A := anchor J
    Γ ⊢[PRAAx] distanceBounded (evaluate (table q (H+L) p A d) z) (evaluate (table q H p A d) z)
      (cutoffCostAt f q A) (unit s) := by
  let A := anchor J
  let x := terms (table q (H+L) p A d) d z
  let y := terms (table q H p A d) d z
  let C := cutoffCostAt f q A
  have hU := unit_positive (Γ := Γ) r
  have rows : Γ ⊢[PRAAx] termsDistance entryBody entryBody (succ d) x y C (unit r) := by
    refine .allI (.impI ?_)
    let t (u : PTm n) := Syn.shift u
    let i : PTm (n+1) := var 0
    let Δ := lt i (t (succ d)) :: Γ.map Fm.shift
    have hi : Δ ⊢[PRAAx] le i (t d) := by
      have e : Δ ⊢[PRAAx] lt i (t (succ d)) := Prf.hyp0
      exact Common.le_of_lt_succ (by simpa only [t,Syn.shift,ConciseIPRA.PTm.subst_succ] using e)
    have hc' : Δ ⊢[PRAAx] canonical (t z) := by
      simpa only [Δ,t,Fm.shift,Syn.shift,GaussianRationalHorner.subst_canonical] using hc.shift.wk
    have hf' : Δ ⊢[PRAAx] le one (num f) := by
      simpa only [t,Syn.shift,PTm.subst_num] using (Order.shift_one_le hf).wk
    have hz' : Δ ⊢[PRAAx] bounded (t z) (radiusNumeratorAt f (succ (succ (reducedAnchor (t J))))) (succ (num f)) := by
      simpa only [Δ,t,Fm.shift,Syn.shift,GaussianRationalMetric.subst_bounded,NonprincipalTaylorWideWeight.subst_radiusNumeratorAt,
        RetainedTaylorWideCutoffTail.subst_reducedAnchor,ConciseIPRA.PTm.subst_succ,PTm.subst_num] using hz.shift.wk
    have hh' : Δ ⊢[PRAAx] le (unit (blockWidth f*t r)) (t H) := by
      simpa only [Δ,t,Fm.shift,Syn.shift,subst_le,GaussianCoefficientNameBounds.subst_unit,PTm.subst_mul,NonprincipalOuterGainDyadicRate.subst_blockWidth]
        using hH.shift.wk
    have degree := cutoff_distance_at f (t q) (t H) (t L) (t p) (t J) (t z) i (t r)
      hf' (Order.shift_one_le hq).wk hc' hz' hh'
    have left := table_weighted_row (t q) (t H+t L) (t p) (anchor (t J)) (t d) (t z) i hi
    have right := table_weighted_row (t q) (t H) (t p) (anchor (t J)) (t d) (t z) i hi
    simpa only [Δ,t,i,x,y,A,C,Syn.shift,GaussianRationalPowerExpansion.subst_terms,
      PrincipalTaylorCommonPoleTable.subst_table,QuarticTaylorCoefficientProgram.subst_anchor,
      subst_cutoffCostAt,GaussianCoefficientNameBounds.subst_unit,PTm.subst_add] using
      distance_congr (left.eqTrans (qmul_commutative _ _)).eqSymm
        (right.eqTrans (qmul_commutative _ _)).eqSymm (.eqRefl _) (.eqRefl _) degree
  have native : Γ ⊢[PRAAx] distanceBounded (evaluate (table q (H+L) p A d) z) (evaluate (table q H p A d) z)
      (succ d*C) (unit r) :=
    distance_congr (evaluation_terms q (H+L) p A d z).eqSymm (evaluation_terms q H p A d z).eqSymm
      (.eqRefl _) (.eqRefl _) (sum_distance entryBody entryBody _ _ _ _ _ hU rows)
  have pay : Γ ⊢[PRAAx] le ((succ d*C)*unit s) (C*unit r) :=
    le_congr (by ipra_ring : Γ ⊢[PRAAx] C*(succ d*unit s) ≐ (succ d*C)*unit s) (.eqRefl _)
      (mul_le_mul_left C hpay)
  exact distance_radius_mono _ _ _ _ _ _ hU (unit_positive s) pay native

theorem table_cutoff_distance (q H L p J z d r s : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hc : Γ ⊢[PRAAx] canonical z)
    (hz : Γ ⊢[PRAAx] bounded z (innerNumerator J) (num 128))
    (hH : Γ ⊢[PRAAx] le (unit (num 257*r)) H)
    (hpay : Γ ⊢[PRAAx] le (succ d*unit s) (unit r)) :
    let A := anchor J
    Γ ⊢[PRAAx] distanceBounded (evaluate (table q (H+L) p A d) z) (evaluate (table q H p A d) z)
      (cutoffCost q A) (unit s) := by
  exact distance_congr (.eqRefl _) (.eqRefl _) (original_cost _ _) (.eqRefl _)
    (table_cutoff_distance_at 127 q H L p J z d r s (Common.one_le_succ (num 126)) hq hc
      (original_outer_radius J z hz) (original_width H r hH) hpay)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalTaylorCommonCutoff
