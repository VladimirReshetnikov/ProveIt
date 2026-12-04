import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Bounds.PrincipalWeightRatioError
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Bounds.PrincipalZetaBoundaryBand

/-! The original phase and root-weight observations satisfy the
principal boundary defect at one common precision. -/

set_option autoImplicit false
set_option maxHeartbeats 270000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRawWeightDefect

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qadd qmul qadd_canonical positive_product)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalSyntheticDivision (qone qadd_congr qmul_congr)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_symmetric distance_triangle_same)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianRationalRoundedPower (distance_mul_left distance_mul_left_one)
open GaussianNameEquivalence (cross_diagonal_at cross_symm)
open GaussianNameArithmetic (multiplyF multiplyData multiplyModulus)
open GaussianNameBounds (U sample_bound)
open GaussianNameRingLaws (multiply_sample_error)
open RawCharacterNamedAnchorExponential (nameF data name_regular anchor_factorization)
open RawCharacterWeightedPhaseAgreement (coordinate rowCost factoredF factoredData weighted_phase_against_anchor displacement)
open RawCharacterRealWeightAgreement (rawClock)
open ComplexQuarticVariation (weightedPhase weighted_phase_bound weight_relative_decay)
open PrincipalWeightRatioName (ratioF ratioData ratioExponentF ratioExponentData ratio_exponent_regular weight_name_restore)
open PrincipalWeightRatioError (ratioCost ratio_error)
open PrincipalZetaBoundaryCell (firstOrderRatio)
open PrincipalMeanFreePrefix (regularizingFactor)
open PrincipalMeanFreeTable (natural_radius)
open PrincipalZetaBoundaryBand (defect)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianDominantPairAlgebra (radiusPoint radius_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

private theorem coordinate_canonical (a b tpos tneg den : PTm n) :
    Γ ⊢[PRAAx] GaussianRationalHorner.canonical (coordinate a b tpos tneg den) :=
  qadd_canonical _ _

theorem chart_coordinate (A a b tpos tneg den z : PTm n)
    (hA : Γ ⊢[PRAAx] le one A)
    (hz : Γ ⊢[PRAAx] z ≐ displacement A a b tpos tneg den) :
    Γ ⊢[PRAAx] qadd (regularizingFactor A z) qone ≐ coordinate a b tpos tneg den := by
  let s := coordinate a b tpos tneg den
  have hA' := eq_add_of_le hA
  have e : Γ ⊢[PRAAx] monus A one+one ≐ A := (add_comm _ _).eqTrans hA'.eqSymm
  have a1 : Γ ⊢[PRAAx] qadd (radiusPoint (monus A one) one) qone ≐ radiusPoint A one :=
    (GaussianEulerIncompleteFactorialDenominator.radius_add_same (monus A one) one one (le_refl one)).eqTrans
      (radius_congr e (.eqRefl _))
  exact (GaussianRationalSumAlgebra.qadd_swap_tail _ _ _).eqTrans
    ((qadd_congr (a1.eqTrans (natural_radius A).eqSymm) hz).eqTrans
      (GaussianRationalLinearProduct.add_sub_right _ s (coordinate_canonical a b tpos tneg den)))

def observationCost (H a b tpos tneg den : PTm n) : PTm n := rowCost H a b tpos tneg den+two

theorem raw_against_weight_name (H K p a b tpos tneg den : PTm n)
    (hH : Γ ⊢[PRAAx] le one H) (hb : Γ ⊢[PRAAx] le one b) (hK : Γ ⊢[PRAAx] le (rawClock p b) K) :
    Γ ⊢[PRAAx] distanceBounded (weightedPhase K p a b tpos tneg den H)
      (ap2 nameF p (data H (coordinate a b tpos tneg den))) (observationCost H a b tpos tneg den) (unit p) := by
  let s := coordinate a b tpos tneg den
  have first := weighted_phase_against_anchor p K H zero a b tpos tneg den hH hb hK
  have second := cross_diagonal_at p (cross_symm nameF factoredF (data H s) (factoredData H zero a b tpos tneg den)
    (anchor_factorization H zero s hH (coordinate_canonical a b tpos tneg den)))
  exact distance_triangle_same _ _ _ _ _ _ (unit_positive p) first second

def sampleCost (H a b tpos tneg den B : PTm n) : PTm n :=
  let s := coordinate a b tpos tneg den
  let x := ratioData H s B
  let y := data (succ H) s
  U ratioF x*observationCost (succ H) a b tpos tneg den+
    (multiplyModulus ratioF nameF x y+one+two+observationCost H a b tpos tneg den)

def payment (H a b tpos tneg den B t : PTm n) : PTm n :=
  (H*H*unit t)*sampleCost H a b tpos tneg den B

def defectCost (B : PTm n) : PTm n := num 3*ratioCost B+one

private theorem sample_cost_positive (H a b tpos tneg den B : PTm n) :
    Γ ⊢[PRAAx] le one (sampleCost H a b tpos tneg den B) := by
  let s := coordinate a b tpos tneg den
  let x := ratioData H s B
  let y := data (succ H) s
  apply le_of_eq_add (d := U ratioF x*observationCost (succ H) a b tpos tneg den+
    (multiplyModulus ratioF nameF x y+two+observationCost H a b tpos tneg den))
  dsimp only [sampleCost, s, x, y]
  ipra_ring

theorem weighted_decay (N K p a b tpos tneg den d t : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le one den)
    (hb : Γ ⊢[PRAAx] le one b) (hab : Γ ⊢[PRAAx] le b (d*a))
    (ht : Γ ⊢[PRAAx] le (unit (d*t)) N) :
    Γ ⊢[PRAAx] bounded (weightedPhase K p a b tpos tneg den N) (num 3) (unit t) :=
  bounded_radius_mono _ _ _ _ _ (unit_positive K) (unit_positive t)
    (le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_left (num 3) (weight_relative_decay K a b N d t hb hab ht)))
    (weighted_phase_bound K p a b tpos tneg den N (.andI hN hd))

private theorem paid_ratio_comparison (H K p a b tpos tneg den B C E Q : PTm n)
    (hpos : Γ ⊢[PRAAx] le one H) (hQ : Γ ⊢[PRAAx] le one Q)
    (hs : Γ ⊢[PRAAx] bounded (coordinate a b tpos tneg den) B one)
    (hb : Γ ⊢[PRAAx] le one b) (hK : Γ ⊢[PRAAx] le (rawClock p b) K)
    (hp : Γ ⊢[PRAAx] le ((H*H*Q)*sampleCost H a b tpos tneg den B) (unit p))
    (ratio : let s := coordinate a b tpos tneg den
      Γ ⊢[PRAAx] distanceBounded (ap2 ratioF p (ratioData H s B)) (firstOrderRatio H s) E (H*H))
    (weighted : Γ ⊢[PRAAx] bounded (weightedPhase K p a b tpos tneg den (succ H)) C Q) :
    let W := weightedPhase K p a b tpos tneg den
    Γ ⊢[PRAAx] distanceBounded (qmul (firstOrderRatio H (coordinate a b tpos tneg den)) (W (succ H)))
      (W H) (C*E+one) (H*H*Q) := by
  let N := succ H
  let s := coordinate a b tpos tneg den
  let x := ratioData H s B
  let y := data N s
  let Y := ap2 ratioF p x
  let P := firstOrderRatio H s
  let W := weightedPhase K p a b tpos tneg den
  let F := sampleCost H a b tpos tneg den B
  let D := H*H*Q
  let Uₚ := unit p
  have hUₚ : Γ ⊢[PRAAx] le one Uₚ := unit_positive p
  have hposN := le_trans hpos (le_succ_self H)
  have hHH := positive_product _ _ hpos hpos
  have hD : Γ ⊢[PRAAx] le one D := positive_product _ _ hHH hQ
  have hF : Γ ⊢[PRAAx] le one F := sample_cost_positive H a b tpos tneg den B
  have hDF : Γ ⊢[PRAAx] le D (D*F) :=
    le_congr (Common.mul_one_right D) (.eqRefl _) (mul_le_mul_left D hF)
  have hDpaid := le_trans hDF hp
  have hR := GaussianRadiusExponentialName.name_regular ratioExponentF _ (ratioExponentData H s B)
    (GaussianGammaFiniteApproximantName.exponential_input _ _ (ratio_exponent_regular H s B hpos hs))
  have hN := name_regular N s hposN
  have initial : Γ ⊢[PRAAx] distanceBounded (qmul P (W N)) (qmul Y (W N)) (C*E) D :=
    distance_congr (qmul_commutative _ _) (qmul_commutative _ _) (.eqRefl _) (by dsimp only [D]; ipra_ring)
      (distance_mul_left hQ hHH weighted (distance_symmetric _ _ _ _ hHH ratio))
  have next := distance_mul_left_one hUₚ (sample_bound ratioF x p hR)
    (raw_against_weight_name N K p a b tpos tneg den hposN hb hK)
  have normalized := distance_symmetric _ _ _ _ hUₚ (multiply_sample_error ratioF nameF x y p hR hN)
  have restore := cross_diagonal_at p (weight_name_restore H s B hpos hs)
  have old := distance_symmetric _ _ _ _ hUₚ (raw_against_weight_name H K p a b tpos tneg den hpos hb hK)
  have roundoff : Γ ⊢[PRAAx] distanceBounded (qmul Y (W N)) (W H) F Uₚ :=
    distance_triangle_same _ _ _ _ _ _ hUₚ next
      (distance_triangle_same _ _ _ _ _ _ hUₚ
        (distance_triangle_same _ _ _ _ _ _ hUₚ normalized restore) old)
  have last : Γ ⊢[PRAAx] distanceBounded (qmul Y (W N)) (W H) one D :=
    distance_radius_mono _ _ _ _ _ _ hUₚ hD (le_congr (mul_comm D F) (one_mul Uₚ).eqSymm hp) roundoff
  exact distance_triangle_same _ _ _ _ _ _ hD initial last

/-- The actual adjacent first-order defect with exactly the denominator
used by the geometric cutoff receiver. -/
theorem raw_defect (H K p a b tpos tneg den A z B d t : PTm n)
    (hH : Γ ⊢[PRAAx] le (unit (d*t)) H) (hB : Γ ⊢[PRAAx] le (num 10*B) H)
    (hs : Γ ⊢[PRAAx] bounded (coordinate a b tpos tneg den) B one)
    (hz : Γ ⊢[PRAAx] qadd (regularizingFactor A z) qone ≐ coordinate a b tpos tneg den)
    (hd : Γ ⊢[PRAAx] le one den) (hb : Γ ⊢[PRAAx] le one b) (hab : Γ ⊢[PRAAx] le b (d*a))
    (hK : Γ ⊢[PRAAx] le (rawClock p b) K)
    (hp : Γ ⊢[PRAAx] le (payment H a b tpos tneg den B t) (unit p)) :
    Γ ⊢[PRAAx] defect H K p a b tpos tneg den A z (defectCost B) (unit (d*t)*unit t) := by
  let N := succ H
  let s := coordinate a b tpos tneg den
  let P := firstOrderRatio H s
  let W := weightedPhase K p a b tpos tneg den
  let D := H*H*unit t
  have hpos := le_trans (unit_positive (Γ := Γ) (d*t)) hH
  have hposN := le_trans hpos (le_succ_self H)
  have hT := unit_positive (Γ := Γ) t
  have hHH := positive_product _ _ hpos hpos
  have hD : Γ ⊢[PRAAx] le one D := positive_product _ _ hHH hT
  have hDF : Γ ⊢[PRAAx] le D (D*sampleCost H a b tpos tneg den B) :=
    le_congr (Common.mul_one_right D) (.eqRefl _) (mul_le_mul_left D (sample_cost_positive H a b tpos tneg den B))
  have hSquared : Γ ⊢[PRAAx] le (H*H) (unit p) :=
    le_trans (le_congr (Common.mul_one_right (H*H)) (.eqRefl _) (mul_le_mul_left _ hT)) (le_trans hDF hp)
  have weighted := weighted_decay N K p a b tpos tneg den d t hposN hd hb hab (le_trans hH (le_succ_self H))
  have tight := paid_ratio_comparison H K p a b tpos tneg den B (num 3) (ratioCost B) (unit t)
    hpos hT hs hb hK hp (ratio_error H s B p hpos hB hs hSquared) weighted
  have hU := unit_positive (Γ := Γ) (d*t)
  have target := positive_product _ _ hpos (positive_product _ _ hU hT)
  have finished : Γ ⊢[PRAAx] distanceBounded (qmul P (W N)) (W H) (defectCost B)
      (H*(unit (d*t)*unit t)) := by
    refine distance_radius_mono _ _ _ _ _ _ hD target ?_
      tight
    ipra_le (3*𝔞 (ratioCost B)+1)*𝔞 H*𝔞 (unit t)*sl hH using
      dsimp only [D, defectCost]
      ipra_simps
      ring
  have chart : Γ ⊢[PRAAx] firstOrderRatio H s ≐ firstOrderRatio H (qadd (regularizingFactor A z) qone) :=
    qadd_congr (.eqRefl _) (qmul_congr (.eqRefl _) hz.eqSymm)
  exact distance_congr (qmul_congr chart (.eqRefl _)) (.eqRefl _) (.eqRefl _) (.eqRefl _) finished

private theorem weighted_decay_five_fourths (N K p a b tpos tneg den d t : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le one den)
    (hb : Γ ⊢[PRAAx] le one b) (hab : Γ ⊢[PRAAx] le b (d*a))
    (ht : Γ ⊢[PRAAx] le (unit (d*t)) N) (hp : Γ ⊢[PRAAx] le (num 3) p) :
    Γ ⊢[PRAAx] bounded (weightedPhase K p a b tpos tneg den N) (num 5) (num 4*unit t) := by
  let u := unit p
  let w := rootWeight K a b N
  let W := weightedPhase K p a b tpos tneg den N
  have h8 : Γ ⊢[PRAAx] le (num 8) u :=
    le_congr (show Γ ⊢[PRAAx] unit (num 3) ≐ num 8 from pw_numeral 2 3) (.eqRefl _)
      (GaussianExponentialReference.unit_monotone hp)
  have h4 := Common.one_le_succ (Γ := Γ) (num 3)
  have hT := unit_positive (Γ := Γ) t
  have hU := unit_positive (Γ := Γ) p
  have hV := unit_positive (Γ := Γ) K
  have product := GaussianRationalReciprocal.bounded_product
    _ _ _ _ _ _ hV hU (ComplexQuarticVariation.weight_bound K a b N)
      (ComplexPhaseMagnitude.sample_bound p N tpos tneg den (.andI hN hd))
  refine bounded_radius_mono W _ _ _ _ (positive_product _ _ hV hU) (positive_product _ _ h4 hT) ?_ product
  have decay := weight_relative_decay K a b N d t hb hab ht
  have four : Γ ⊢[PRAAx] le (num 4*(u+two)) (num 5*u) := by ipra_le sl h8
  ipra_le 𝔞 (unit t)*𝔞 w*sl four + 5*𝔞 u*sl decay using ring

/-- The tighter adjacent pole difference keeps the actual index in
the denominator, enabling the full finite doubling-tail bound. -/
theorem raw_defect_sharp (H K p a b tpos tneg den A z B d t H₀ : PTm n)
    (hH : Γ ⊢[PRAAx] le (unit (d*t)) H) (hB : Γ ⊢[PRAAx] le (num 10*B) H)
    (hB0 : Γ ⊢[PRAAx] le (num 8) B) (hclip : Γ ⊢[PRAAx] le H₀ H)
    (h₀ : Γ ⊢[PRAAx] le one H₀)
    (hs : Γ ⊢[PRAAx] bounded (coordinate a b tpos tneg den) B one)
    (hz : Γ ⊢[PRAAx] qadd (regularizingFactor A z) qone ≐ coordinate a b tpos tneg den)
    (hd : Γ ⊢[PRAAx] le one den) (hb : Γ ⊢[PRAAx] le one b) (hab : Γ ⊢[PRAAx] le b (d*a))
    (hK : Γ ⊢[PRAAx] le (rawClock p b) K) (hp0 : Γ ⊢[PRAAx] le (num 3) p)
    (hp : Γ ⊢[PRAAx] le (num 4*payment H a b tpos tneg den B t) (unit p)) :
    Γ ⊢[PRAAx] defect H K p a b tpos tneg den A z (num 5*(B*B)+one) (H₀*(two*unit t)) := by
  let S := coordinate a b tpos tneg den
  let D := H*H
  let Q := num 4*unit t
  have hpos := le_trans (unit_positive (Γ := Γ) (d*t)) hH
  have hD := positive_product _ _ hpos hpos
  have hQ := positive_product (Γ := Γ) _ _ (Common.one_le_succ (num 3)) (unit_positive t)
  have hDQ := positive_product _ _ hD hQ
  have pay : Γ ⊢[PRAAx] le ((H*H*Q)*sampleCost H a b tpos tneg den B) (unit p) :=
    le_congr (by dsimp only [Q,payment]; ipra_ring) (.eqRefl _) hp
  have hpaidD : Γ ⊢[PRAAx] le D (unit p) := by
    have oneQF := positive_product _ _ hQ (sample_cost_positive H a b tpos tneg den B)
    exact le_trans (le_congr (Common.mul_one_right _) (mul_assoc _ _ _).eqSymm (mul_le_mul_left D oneQF)) pay
  have Wcap := weighted_decay_five_fourths (succ H) K p a b tpos tneg den d t
    (le_trans hpos (le_succ_self H)) hd hb hab (le_trans hH (le_succ_self H)) hp0
  have ratio := PrincipalWeightRatioError.ratio_error_sharp H S B p hB0 hB hs hpaidD
  have joint := paid_ratio_comparison H K p a b tpos tneg den B (num 5) (two*(B*B)) Q hpos hQ
    hs hb hK pay ratio Wcap
  have chart : Γ ⊢[PRAAx] firstOrderRatio H S ≐ firstOrderRatio H (qadd (regularizingFactor A z) qone) :=
    qadd_congr (.eqRefl _) (qmul_congr (.eqRefl _) hz.eqSymm)
  have hden := positive_product _ _ hpos
    (positive_product _ _ h₀ (positive_product _ _ Common.one_le_two (unit_positive (Γ := Γ) t)))
  refine distance_radius_mono _ _ _ _ _ _ hDQ hden ?_
    (distance_congr (qmul_congr chart (.eqRefl _)) (.eqRefl _) (.eqRefl _) (.eqRefl _) joint)
  ipra_le 2*𝔞 H*𝔞 (unit t)*(10*𝔞 (B*B)+1)*sl hclip + 2*𝔞 (unit t)*sl (zero_le D) using
    dsimp only [D,Q]
    ipra_simps
    ring

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRawWeightDefect
