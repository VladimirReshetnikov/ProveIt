import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.CharacterArctangentCoherence
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.CharacterPiRadius
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.GaussianRationalFiniteSumAxis
import IPRADerivations.Analysis.RationalArithmetic.Representations.RationalUpperRepresentation
import IPRADerivations.Analysis.Exponential.PositiveAxis.NamedValues.GaussianNamedPositiveExponentialOrder

/-!
# Positive real Machin samples

The literal arctangent rows and both Machin coefficients lie on the
real axis. The first base-five term contributes 16/5, and the two
finite remainders have uniform rational bounds.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 1200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CharacterMachinSampleReal

open_ipra
open LeanProofs.IPRA.Analysis
open CharacterArctangentCoherence (arctan_tail_bounded)
open CharacterPiObservation (piSample piSample_canonical arctanBody arctanTerm arctanSample arctan_body_at arctan_term_exact_bound)
open CharacterPiObservationTail (arctanTail prefix_split)
open CharacterPiRadius (machin piSample_eq_machin arctan_sample_bounded)
open ComplexLogarithmRemainder (code re normSq normSq_eval eval_re_code eval_im_code)
open GaussianCoefficientNameBounds (bounded_radius_mono)
open GaussianFactorBudget (power_positive)
open GaussianRationalCoefficientScaling (qmul_add)
open GaussianRationalDistanceOrder (distance_symmetric)
open GaussianRationalFiniteSum (sum_index_congr)
open GaussianRationalFiniteSumAxis (sum_axis)
open GaussianRationalHorner (ofGaussian ofGaussian_represents ofGaussian_canonical canonical_unique
  cleared_input_exact qadd qmul qadd_canonical qmul_canonical qmul_represents represents_congr scalar_congr positive_product)
open GaussianRationalMetric (bounded distanceBounded bounded_of_same_denominator qsub)
open GaussianRationalPowerDifference (bounded_sum_same)
open GaussianRationalReciprocal (bound_congr bounded_product_one_left)
open GaussianRationalSumAlgebra (qadd_associative)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr qsub_congr qadd_sub_cancel)
open GaussianRootAlgebra (equal equal_of_values equal_refl re_mul im_mul)
open RationalArgmin (rationalLE)
open RationalGaussianEmbedding (axis axis_congr axis_add axis_multiply embed_axis embed_canonical
  embed_from_representation native canonical_axis_roundtrip scalarZero)
open RationalIntegerNormalization (normalize normalize_preserves_value)
open RationalRepresentations (represents_self)
open RationalSupMetric (numeratorOf denominatorOf)
open RationalUpperRepresentation (upper_from_representations)
open RationalValueBounds (upper_of_radius denominator_positive)
open StandardGaussianFiniteFolds (naturalPoint)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

private theorem one_le_five : Γ ⊢[PRAAx] le one (num 5) := by ipra_le 4
private theorem one_le_seven : Γ ⊢[PRAAx] le one (num 7) := by ipra_le 6
private theorem one_le_eight : Γ ⊢[PRAAx] le one (num 8) := by ipra_le 7
private theorem five_le_239 : Γ ⊢[PRAAx] le (num 5) (num 239) := by ipra_le 234
private theorem one_le_239 : Γ ⊢[PRAAx] le one (num 239) := le_trans one_le_five five_le_239

private def realPoint (a : ZT n) (d : PTm n) : PTm n := ofGaussian (native a) d
private def negativeFour : PTm n := realPoint (-(ZT.ofNat (num 4))) one

private theorem real_point_represents (a : ZT n) (d : PTm n) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] RationalArithmetic.represents (fstT (realPoint a d)) a d := by
  have e : Γ ⊢[PRAAx] ZT.eq (re (native a)) a := by
    apply ZT.derive
    simp only [native,eval_re_code]
  exact scalar_congr (.eqRefl _) e (.eqRefl _) (ofGaussian_represents (native a) d hd).andE₁

private theorem real_point_axis (a : ZT n) (d : PTm n) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] axis (realPoint a d) := by
  let q := realPoint a d
  let r := fstT q
  exact axis_congr (canonical_unique _ _ _ d (embed_canonical r) (ofGaussian_canonical _ _ hd) hd
    (embed_from_representation r a d (real_point_represents a d hd)) (ofGaussian_represents _ _ hd)) (embed_axis r)

private theorem arctan_term_axis (b i : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] axis (arctanTerm b i) := by
  unfold arctanTerm
  apply real_point_axis
  change Γ ⊢[PRAAx] le one (succ (two*i)*pw b (succ (two*i)))
  exact positive_product _ _ (Common.one_le_succ _) (power_positive _ _ hb)

theorem arctan_sample_axis (b p : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] axis (arctanSample b p) := by
  apply sum_axis
  refine .allI ?_
  have hs : Γ.map Fm.shift ⊢[PRAAx] le one (Syn.shift b) := by
    simpa [Fm.shift,Syn.shift,one] using hb.shift
  exact axis_congr (arctan_body_at _ _).eqSymm (arctan_term_axis _ _ hs)

theorem pi_sample_axis (p : PTm n) : Γ ⊢[PRAAx] axis (piSample p) := by
  refine axis_congr (piSample_eq_machin p).eqSymm ?_
  unfold machin
  exact axis_add _ _
    (axis_multiply _ _ (real_point_axis (ZT.ofNat (num 16)) one (le_refl _))
      (arctan_sample_axis (num 5) _ one_le_five))
    (axis_multiply _ _ (real_point_axis (-(ZT.ofNat (num 4))) one (le_refl _))
      (arctan_sample_axis (num 239) _ one_le_239))

theorem pi_sample_real_code (p : PTm n) :
    Γ ⊢[PRAAx] sndT (piSample p) ≐ scalarZero :=
  (congrSnd (canonical_axis_roundtrip _ (piSample_canonical p) (pi_sample_axis p)).eqSymm).eqTrans (snd_pair _ _)

theorem pi_sample_represents_real (p : PTm n) :
    Γ ⊢[PRAAx] GaussianRationalHorner.represents (piSample p)
      (native (numeratorOf (fstT (piSample p)))) (denominatorOf (fstT (piSample p))) := by
  let a := fstT (piSample p)
  exact represents_congr (canonical_axis_roundtrip _ (piSample_canonical p) (pi_sample_axis p))
    (equal_refl _) (.eqRefl _) (embed_from_representation a _ _ (represents_self a))

/-- The real contribution of the first base-five term. -/
def center : PTm n := realPoint (ZT.ofNat (num 16)) (num 5)

private theorem arctan_term_zero (b : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] arctanTerm b zero ≐ realPoint (ZT.ofNat one) b := by
  let e := succ (two*(zero : PTm n))
  let R := rem (zero : PTm n) two
  let a := code (⟨monus one R,R⟩ : ZT n) (ZT.ofNat zero)
  let d := e*pw b e
  have he : Γ ⊢[PRAAx] e ≐ one := by dsimp only [e]; ipra_ring
  have hd : Γ ⊢[PRAAx] d ≐ b :=
    (congrMul he ((congrAp2 powF he (.eqRefl b)).eqTrans (pw_one b))).eqTrans (one_mul b)
  have hD := le_congr (.eqRefl _) hd.eqSymm hb
  have hr : Γ ⊢[PRAAx] R ≐ zero := rem_zero two
  have hs := (congrMonus (.eqRefl one) hr).eqTrans (monus_zero one)
  have eq : Γ ⊢[PRAAx] equal a (native (ZT.ofNat one)) := by
    apply equal_of_values
    · simp only [a,native,eval_re_code]
      change 𝔞(monus one R)-𝔞(R) = ZT.toZ Γ (ZT.ofNat one)
      rw [natEq hs,natEq hr]
      ipra_simps
      ring
    · simp only [a,native,eval_im_code]
  change Γ ⊢[PRAAx] ofGaussian a d ≐ ofGaussian (native (ZT.ofNat one)) b
  exact cleared_input_exact _ _ _ (ofGaussian_canonical _ _ hD) hb
    (represents_congr (.eqRefl _) eq hd (ofGaussian_represents _ _ hD))

private theorem first_sample (b : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] arctanSample b one ≐ realPoint (ZT.ofNat one) b :=
  GaussianRationalFiniteSum.sum_singleton arctanBody b ((arctan_body_at zero b).eqTrans (arctan_term_zero b hb))
    (ofGaussian_canonical (native (ZT.ofNat one)) b hb)

private theorem weighted_first_sample :
    Γ ⊢[PRAAx] qmul (naturalPoint (num 16 : PTm n)) (arctanSample (num 5) one) ≐ center := by
  let a := native (ZT.ofNat (num 16 : PTm n))
  let b := native (ZT.ofNat (one : PTm n))
  have h := qmul_represents (Γ := Γ) (ofGaussian a one) (ofGaussian b (num 5)) a b one (num 5)
    (le_refl one) one_le_five (ofGaussian_represents _ _ (le_refl one)) (ofGaussian_represents _ _ one_le_five)
  have eq : Γ ⊢[PRAAx] equal (ComplexLogarithmRemainder.mul a b) a := by
    apply equal_of_values <;> simp only [a,b,native,re_mul,im_mul,eval_re_code,eval_im_code,ZT.toZ_ofNat] <;>
      ipra_simps <;> ring
  refine (qmul_congr (.eqRefl _) (first_sample (num 5) one_le_five)).eqTrans ?_
  exact cleared_input_exact _ _ _ (qmul_canonical _ _) one_le_five
    (represents_congr (.eqRefl _) eq (one_mul _) h)

private theorem split_at_first (p : PTm n) :
    Γ ⊢[PRAAx] piSample p ≐ qadd center
      (machin (arctanTail (num 5) one (p+num 4)) (arctanSample (num 239) (p+num 5))) := by
  let b : PTm n := num 5
  let u := arctanTail b one (p+num 4)
  let v := arctanSample (num 239) (p+num 5)
  let a := naturalPoint (num 16 : PTm n)
  have split : Γ ⊢[PRAAx] arctanSample b (p+num 5) ≐ qadd (arctanSample b one) u :=
    (sum_index_congr arctanBody (by ipra_ring) (.eqRefl b)).eqTrans (prefix_split b one (p+num 4))
  have terms := (qmul_congr (.eqRefl a) split).eqTrans (qmul_add a (arctanSample b one) u)
  refine (piSample_eq_machin p).eqTrans ?_
  change Γ ⊢[PRAAx] qadd (qmul a (arctanSample b (p+num 5))) (qmul negativeFour v) ≐
    qadd center (qadd (qmul a u) (qmul negativeFour v))
  exact (qadd_congr terms (.eqRefl _)).eqTrans
    ((qadd_associative _ _ _).eqTrans (qadd_congr weighted_first_sample (.eqRefl _)))

private theorem real_unit_den_bounded (a : ZT n) (R : PTm n)
    (h : Γ ⊢[PRAAx] normSq (native a) ≐ R*R) :
    Γ ⊢[PRAAx] bounded (realPoint a one) R one :=
  bounded_of_same_denominator (le_refl _) (ofGaussian_represents _ _ (le_refl one))
    (le_congr h.eqSymm (.eqRefl _) (le_refl _))

private theorem sixteen_bounded : Γ ⊢[PRAAx] bounded (naturalPoint (num 16 : PTm n)) (num 16) one := by
  apply real_unit_den_bounded
  apply deriveNat
  simp only [normSq_eval,native,eval_re_code,eval_im_code,ZT.toZ_ofNat]
  ipra_simps
  ring

private theorem negative_four_bounded : Γ ⊢[PRAAx] bounded (negativeFour : PTm n) (num 4) one := by
  apply real_unit_den_bounded
  apply deriveNat
  simp only [normSq_eval,native,eval_re_code,eval_im_code,ZT.toZ_neg,ZT.toZ_ofNat]
  ipra_simps
  ring

private theorem remainder_bounded (p : PTm n) :
    Γ ⊢[PRAAx] bounded (machin (arctanTail (num 5) one (p+num 4))
      (arctanSample (num 239) (p+num 5))) one two := by
  let x := arctanTail (num 5) one (p+num 4)
  let y := arctanSample (num 239) (p+num 5)
  let L : PTm n := num 7*(num 5*num 8)
  let R : PTm n := num 7*num 239
  let D : PTm n := L*num 239
  let A : PTm n := num 16*num 8
  let B : PTm n := num 4*num 8
  have hL := positive_product (Γ := Γ) (num 7) (num 5*num 8) one_le_seven
    (positive_product _ _ one_le_five one_le_eight)
  have hR := positive_product (Γ := Γ) (num 7) (num 239) one_le_seven one_le_239
  have hD : Γ ⊢[PRAAx] le one D := positive_product L (num 239) hL one_le_239
  have hx : Γ ⊢[PRAAx] bounded x (num 8) L :=
    bound_congr (.eqRefl _) (.eqRefl _) (congrMul (.eqRefl _) (congrMul (.eqRefl _) (pw_one (num 8))))
      (arctan_tail_bounded (num 5) one (p+num 4) (le_refl _))
  have hy : Γ ⊢[PRAAx] bounded y (num 8) R := arctan_sample_bounded _ _ five_le_239
  have hA := bounded_product_one_left hL sixteen_bounded hx
  have hB := bounded_product_one_left hR negative_four_bounded hy
  have hA' : Γ ⊢[PRAAx] bounded (qmul (naturalPoint (num 16)) x) (A*num 239) D :=
    bounded_radius_mono _ _ _ _ _ hL hD (le_of_eq_add (d := zero) (by dsimp only [D,L,A]; ipra_ring)) hA
  have hB' : Γ ⊢[PRAAx] bounded (qmul negativeFour y) (B*(num 5*num 8)) D :=
    bounded_radius_mono _ _ _ _ _ hR hD (le_of_eq_add (d := zero) (by dsimp only [D,L,R,B]; ipra_ring)) hB
  have budget : Γ ⊢[PRAAx] le ((A*num 239+B*(num 5*num 8))*two) (one*D) :=
    le_of_eq_add (d := num 16*num 198+num 8) (by dsimp only [D,L,A,B]; ipra_ring)
  exact bounded_radius_mono _ _ _ _ _ hD (le_succ_self one) budget (bounded_sum_same _ _ _ _ _ hD hA' hB')

theorem pi_sample_near_center (p : PTm n) :
    Γ ⊢[PRAAx] distanceBounded (piSample p) center one two := by
  refine bound_congr ?_ (.eqRefl _) (.eqRefl _) (remainder_bounded p)
  exact ((qsub_congr (split_at_first p) (.eqRefl _)).eqTrans
    (qadd_sub_cancel _ _ (qadd_canonical _ _))).eqSymm

/-- Keeping the second base-five term separate gives a uniform radius
of one eighth for the actual finite Machin sample around (16/5). -/
theorem pi_sample_near_center_eighth (p : PTm n) :
    Γ ⊢[PRAAx] distanceBounded (piSample p) center one (num 8) := by
  let b : PTm n := num 5
  let A := naturalPoint (num 16 : PTm n)
  let B := arctanTerm b one
  let W := arctanTail b two (p+num 3)
  let V := arctanSample (num 239) (p+num 5)
  let D : PTm n := num 400
  let Q₁ : PTm n := num 3*pw b (num 3)
  let Q₂ : PTm n := num 7*(b*pw (num 8) two)
  let Q₃ : PTm n := num 7*num 239
  have hD : Γ ⊢[PRAAx] le one D := Common.one_le_succ (num 399)
  have h₁ : Γ ⊢[PRAAx] le one Q₁ := positive_product _ _ (Common.one_le_succ (num 2))
    (power_positive _ _ one_le_five)
  have h₂ : Γ ⊢[PRAAx] le one Q₂ := positive_product _ _ one_le_seven
    (positive_product _ _ one_le_five (power_positive _ _ one_le_eight))
  have h₃ : Γ ⊢[PRAAx] le one Q₃ := positive_product _ _ one_le_seven one_le_239
  have e : Γ ⊢[PRAAx] succ (two*(one : PTm n)) ≐ num 3 := by ipra_ring
  have term₁ : Γ ⊢[PRAAx] bounded B one Q₁ :=
    bound_congr (.eqRefl _) (.eqRefl _) (congrMul e (congrAp2 powF e (.eqRefl _)))
      (arctan_term_exact_bound b one one_le_five)
  have term₂ := arctan_tail_bounded (Γ := Γ) b two (p+num 3) (le_refl b)
  have term₃ := arctan_sample_bounded (Γ := Γ) (num 239) (p+num 5) five_le_239
  have at₁ : Γ ⊢[PRAAx] bounded (qmul A B) (num 18) D := by
    have pay : Γ ⊢[PRAAx] le ((num 16*one)*D) (num 18*Q₁) :=
      le_of_eq_add (d := num 350) (by
        dsimp only [D,Q₁,b]
        have read := natEq (pw_numeral (Γ := Γ) 5 3)
        apply deriveNat
        ipra_simps
        rw [read]
        ring)
    exact bounded_radius_mono _ _ _ _ _ h₁ hD pay (bounded_product_one_left h₁ sixteen_bounded term₁)
  have at₂ : Γ ⊢[PRAAx] bounded (qmul A W) (num 23) D := by
    have pay : Γ ⊢[PRAAx] le ((num 16*num 8)*D) (num 23*Q₂) :=
      le_of_eq_add (d := num 320) (by
        dsimp only [D,Q₂,b]
        have square : Γ ⊢[PRAAx] pw (num 8) two ≐ num 64 := pw_numeral 8 2
        exact (congrMul (.eqRefl _) (congrMul (.eqRefl _) (congrMul (.eqRefl _) square))).eqTrans
          (by ipra_ring))
    exact bounded_radius_mono _ _ _ _ _ h₂ hD pay (bounded_product_one_left h₂ sixteen_bounded term₂)
  have at₃ : Γ ⊢[PRAAx] bounded (qmul negativeFour V) (num 8) D :=
    bounded_radius_mono _ _ _ _ _ h₃ hD
      (le_of_eq_add (d := num 584) (by dsimp only [D,Q₃]; ipra_ring))
      (bounded_product_one_left h₃ negative_four_bounded term₃)
  let R := qadd (qadd (qmul A B) (qmul A W)) (qmul negativeFour V)
  have radius : Γ ⊢[PRAAx] bounded R one (num 8) :=
    bounded_radius_mono _ _ _ _ _ hD one_le_eight
      (le_of_eq_add (d := num 8) (by dsimp only [D]; ipra_ring))
      (bounded_sum_same _ _ _ _ _ hD (bounded_sum_same _ _ _ _ _ hD at₁ at₂) at₃)
  have small : Γ ⊢[PRAAx] arctanSample b two ≐ qadd (arctanSample b one) B :=
    (GaussianRationalFiniteSum.sum_succ arctanBody one b).eqTrans
      (qadd_congr (.eqRefl _) (arctan_body_at one b))
  have large : Γ ⊢[PRAAx] arctanSample b (p+num 5) ≐ qadd (qadd (arctanSample b one) B) W :=
    (sum_index_congr arctanBody (by ipra_ring) (.eqRefl b)).eqTrans
      ((prefix_split b two (p+num 3)).eqTrans (qadd_congr small (.eqRefl _)))
  have first := (qmul_congr (.eqRefl A) large).eqTrans
    ((qmul_add A (qadd (arctanSample b one) B) W).eqTrans
      (qadd_congr ((qmul_add A (arctanSample b one) B).eqTrans
        (qadd_congr weighted_first_sample (.eqRefl _))) (.eqRefl _)))
  have read : Γ ⊢[PRAAx] piSample p ≐ qadd center R :=
    (piSample_eq_machin p).eqTrans ((qadd_congr first (.eqRefl _)).eqTrans
      ((qadd_congr (qadd_associative _ _ _) (.eqRefl _)).eqTrans (qadd_associative _ _ _)))
  exact bound_congr ((qsub_congr read (.eqRefl _)).eqTrans (qadd_sub_cancel _ _ (qadd_canonical _ _))).eqSymm
    (.eqRefl _) (.eqRefl _) radius

def piNumerator (p : PTm n) : PTm n :=
  monus (numeratorOf (fstT (piSample p))).pos (numeratorOf (fstT (piSample p))).neg

def piDenominator (p : PTm n) : PTm n := denominatorOf (fstT (piSample p))

private theorem scalar_cleared_from_center (p a d : PTm n)
    (hb : Γ ⊢[PRAAx] le (num 40*a) (num 123*d)) : Γ ⊢[PRAAx]
    zle (ZT.ofNat a*ZT.ofNat (piDenominator p)) (numeratorOf (fstT (piSample p))*ZT.ofNat d) := by
  let c := fstT (center : PTm n)
  let y := fstT (piSample p)
  let E := denominatorOf y
  let U := ZT.ofNat (num 8*E)*ZT.ofNat (num 16)
  let V := ZT.ofNat (num 8*num 5)*numeratorOf y+ZT.ofNat (one*num 5*E)
  let gap := monus (V.pos+U.neg) (U.pos+V.neg)
  have hnear := distance_symmetric (Γ := Γ) _ _ _ _ one_le_eight (pi_sample_near_center_eighth p)
  have upper := upper_of_radius c y one (num 8)
    (GaussianNamedPositiveExponentialOrder.scalar_coordinate_distance _ _ _ _ one_le_eight hnear)
  have h : Γ ⊢[PRAAx] zle U V :=
    upper_from_representations c y (num 5) E one (num 8) (ZT.ofNat (num 16)) (numeratorOf y)
      (real_point_represents (ZT.ofNat (num 16)) (num 5) one_le_five) (represents_self y) upper
  change Γ ⊢[PRAAx] zle (ZT.ofNat a*ZT.ofNat E) (numeratorOf y*ZT.ofNat d)
  have h40 : Γ ⊢[PRAAx] le one (num 40) := Common.one_le_succ (num 39)
  apply PolynomialBisection.zle_scale_cancel (c := num 40) h40
  apply zle_of_toZ (d*gap+E*monus (num 123*d) (num 40*a))
  have he := zle_toZ h
  have hb' := natEq (eq_add_of_le hb)
  simp only [U,V,ZT.toZ_mul,ZT.toZ_add,ZT.toZ_ofNat] at he ⊢
  ipra_simps
  linear_combination 𝔞(d)*he-𝔞(E)*hb'

private theorem scalar_order_from_center (p a d : PTm n) (hd : Γ ⊢[PRAAx] le one d)
    (hb : Γ ⊢[PRAAx] le (num 40*a) (num 123*d)) : Γ ⊢[PRAAx]
    rationalLE (normalize (ZT.ofNat a) d) (fstT (piSample p)) :=
  RationalArithmetic.order_of_representations _ _ _ _ d (piDenominator p)
    (normalize_preserves_value _ _ hd) (represents_self _) hd (denominator_positive _)
    (scalar_cleared_from_center p a d hb)

theorem pi_sample_real_lower (p : PTm n) : Γ ⊢[PRAAx]
    rationalLE (normalize (ZT.ofNat (num 27)) (num 10)) (fstT (piSample p)) :=
  scalar_order_from_center p (num 27) (num 10) (by ipra_le 9)
    (le_of_eq_add (d := num 150) (by ipra_ring))

theorem pi_sample_real_lower_two (p : PTm n) : Γ ⊢[PRAAx]
    rationalLE (normalize (ZT.ofNat two) one) (fstT (piSample p)) :=
  scalar_order_from_center p two one (le_refl _)
    (le_of_eq_add (d := num 43) (by ipra_ring))

private theorem pi_sample_positive_readback_of_floor (p floor : PTm n)
    (hfloor : Γ ⊢[PRAAx] le (num 40*floor) (num 123*one)) : Γ ⊢[PRAAx]
    GaussianRationalHorner.represents (piSample p)
      (code (ZT.ofNat (piNumerator p)) (ZT.ofNat zero)) (piDenominator p) ⋏
    (le one (piDenominator p) ⋏ le (floor*piDenominator p) (piNumerator p)) := by
  let y := fstT (piSample p)
  let a := numeratorOf y
  let b := piDenominator p
  let U := ZT.ofNat floor*ZT.ofNat b
  let V := a*ZT.ofNat one
  let gap := monus (V.pos+U.neg) (U.pos+V.neg)
  have h : Γ ⊢[PRAAx] zle U V := scalar_cleared_from_center p floor one hfloor
  have he := zle_toZ h
  simp only [U,V,ZT.toZ_mul,ZT.toZ_ofNat] at he
  have hpos : Γ ⊢[PRAAx] le a.neg a.pos := by
    refine le_of_eq_add (d := floor*b+gap) ?_
    apply deriveNat
    simp only [ZT.toZ] at he
    ipra_simps
    linear_combination -he
  have hsplit := natEq (eq_add_of_le hpos)
  have hbound : Γ ⊢[PRAAx] le (floor*b) (piNumerator p) := by
    refine le_of_eq_add (d := gap) ?_
    apply deriveNat
    change 𝔞(monus a.pos a.neg) = 𝔞(floor*b+gap)
    simp only [ZT.toZ] at he
    ipra_simps
    linear_combination -he-hsplit
  refine .andI (represents_congr (.eqRefl _) ?_ (.eqRefl _) (pi_sample_represents_real p))
    (.andI (denominator_positive y) hbound)
  apply equal_of_values
  · simp only [native,eval_re_code,ZT.toZ_ofNat]
    change 𝔞(a.pos)-𝔞(a.neg) = 𝔞(monus a.pos a.neg)
    ipra_simps
    linear_combination hsplit
  · simp only [native,eval_im_code]

/-- Read the literal positive real numerator at the original lower bound. -/
theorem pi_sample_positive_readback (p : PTm n) : Γ ⊢[PRAAx]
    GaussianRationalHorner.represents (piSample p)
      (code (ZT.ofNat (piNumerator p)) (ZT.ofNat zero)) (piDenominator p) ⋏
    (le one (piDenominator p) ⋏ le (two*piDenominator p) (piNumerator p)) :=
  pi_sample_positive_readback_of_floor p two (le_of_eq_add (d := num 43) (by ipra_ring))

/-- The same actual Machin sample has cleared real lower bound three. -/
theorem pi_sample_positive_readback_three (p : PTm n) : Γ ⊢[PRAAx]
    GaussianRationalHorner.represents (piSample p)
      (code (ZT.ofNat (piNumerator p)) (ZT.ofNat zero)) (piDenominator p) ⋏
    (le one (piDenominator p) ⋏ le (num 3*piDenominator p) (piNumerator p)) :=
  pi_sample_positive_readback_of_floor p (num 3) (le_of_eq_add (d := num 3) (by ipra_ring))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CharacterMachinSampleReal
