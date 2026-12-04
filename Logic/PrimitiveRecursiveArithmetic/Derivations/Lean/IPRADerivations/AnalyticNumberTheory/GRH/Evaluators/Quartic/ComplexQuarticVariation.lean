import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.ComplexPhaseVariation
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.ComplexQuarticEvaluator
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.PowerCleared

/-!
# The weight and phase factor in finite complex quartic sums

The varying factor in the compiled summand is the literal integer root
weight divided by its dyadic denominator, times the original phase sample.
Its one-step variation separates the monotone root drop from the phase gap.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ComplexQuarticVariation

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (mul normSq oneCode scale)
open GaussianRootAlgebra (equal equal_of_values re_mul im_mul re_scale im_scale re_one im_one re_sub im_sub sub)
open GaussianRationalHorner (ofGaussian qmul qmul_canonical qmul_represents ofGaussian_canonical ofGaussian_represents
  canonical_unique represents_congr positive_product)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_symmetric distance_triangle_same)
open ComplexQuarticEvaluator (classCode weightedClass summand)

variable {k : Nat} {Γ : List (Fm PTm k)}

/-- The compiled root weight with its actual dyadic denominator. -/
def weight (K a b n : PTm k) : PTm k := ofGaussian (scale (rootWeight K a b n) oneCode) (unit K)

/-- The part of each compiled summand that varies smoothly with its index. -/
def weightedPhase (K p a b tpos tneg den n : PTm k) : PTm k :=
  qmul (weight K a b n) (ComplexPhase.sample p n tpos tneg den)

ipra_subst weight [GaussianCoefficientNameBounds.subst_unit]
ipra_subst weightedPhase [ComplexPhase.subst_sample]

private theorem scale_one_norm (w : PTm k) : Γ ⊢[PRAAx] normSq (scale w oneCode) ≐ w*w :=
  (ComplexLogarithmRemainder.normSq_scale _ _).eqTrans
    ((congrMul (.eqRefl _) ComplexLogarithmRemainder.normSq_one).eqTrans (Common.mul_one_right _))

/-- The magnitude of the actual normalized real weight is at most its own numerator over `2^K`. -/
theorem weight_bound (K a b n : PTm k) : Γ ⊢[PRAAx]
    bounded (weight K a b n) (rootWeight K a b n) (unit K) :=
  GaussianRationalMetric.bounded_of_cleared _ _ _ _ _ (unit_positive K) (unit_positive K)
    (ofGaussian_represents _ _ (unit_positive K))
    (le_congr (congrMul (.eqRefl _) (scale_one_norm _)).eqSymm (mul_comm _ _) (le_refl _))

/-- At a fixed precision, the distance between neighboring weights is their exact cleared drop. -/
theorem weight_drop (K a b n : PTm k) : Γ ⊢[PRAAx]
    distanceBounded (weight K a b (succ n)) (weight K a b n)
      (monus (rootWeight K a b n) (rootWeight K a b (succ n))) (unit K) := by
  let w := rootWeight K a b n
  let v := rootWeight K a b (succ n)
  let d := monus w v
  let D := unit K
  have hD := unit_positive (Γ := Γ) K
  have drop := natEq (eq_add_of_le (rw_anti (Γ := Γ) K a b (le_succ_self n)))
  have diff : Γ ⊢[PRAAx] equal (sub (scale w oneCode) (scale v oneCode)) (scale d oneCode) := by
    apply equal_of_values <;> simp only [re_sub, im_sub, re_scale, im_scale]
    all_goals
      dsimp only [w, v, d]
      rw [drop]
      ipra_simps
      ring
  have sq := (GaussianRootAlgebra.normSq_equal diff).eqTrans (scale_one_norm d)
  apply distance_symmetric _ _ _ _ hD
  apply (GaussianRationalMetric.bounded_difference_iff _ _ _ _ D d D hD hD
    (ofGaussian_represents _ _ hD) (ofGaussian_represents _ _ hD)).iffMpr
  exact le_congr (congrMul (.eqRefl _) sq).eqSymm (mul_comm _ _) (le_refl _)

private theorem multiply_class_weight (K m a b n : PTm k) : Γ ⊢[PRAAx]
    qmul (ofGaussian (classCode m n) one) (weight K a b n) ≐ weightedClass K m a b n := by
  let z := classCode m n
  let w := rootWeight K a b n
  have hD := unit_positive (Γ := Γ) K
  have e : Γ ⊢[PRAAx] equal (mul z (scale w oneCode)) (scale w z) := by
    apply equal_of_values <;> simp only [re_mul, im_mul, re_scale, im_scale, re_one, im_one] <;> ring
  have rep := qmul_represents _ _ z (scale w oneCode) one (unit K) (le_refl one) hD
    (ofGaussian_represents _ _ (le_refl one)) (ofGaussian_represents _ _ hD)
  exact canonical_unique _ _ _ _ (qmul_canonical _ _) (ofGaussian_canonical _ _ hD) hD
    (represents_congr (.eqRefl _) e (one_mul _) rep) (ofGaussian_represents _ _ hD)

/-- Factor the literal summand into the compiled class and the weighted phase. -/
theorem summand_factor (K p m a b tpos tneg den n : PTm k) : Γ ⊢[PRAAx]
    summand K p m a b tpos tneg den n ≐
      qmul (ofGaussian (classCode m n) one) (weightedPhase K p a b tpos tneg den n) :=
  (GaussianRationalSyntheticDivision.qmul_congr (multiply_class_weight K m a b n).eqSymm (.eqRefl _)).eqTrans
    (GaussianReciprocalHorner.qmul_associative _ _ _)

/-- A pointwise bound for the factor used in summation by parts. -/
theorem weighted_phase_bound (K p a b tpos tneg den n : PTm k) (h : Γ ⊢[PRAAx] ComplexPhase.source n den) :
    Γ ⊢[PRAAx] bounded (weightedPhase K p a b tpos tneg den n) (num 3*rootWeight K a b n) (unit K) :=
  GaussianRationalReciprocal.bound_congr (.eqRefl _) (mul_comm _ _) (Common.mul_one_right _)
    (GaussianRationalReciprocal.bounded_product _ _ _ _ _ _ (unit_positive K) (le_refl one) (weight_bound K a b n)
      (ComplexPhaseMagnitude.sample_bound_three p n tpos tneg den h))

/-- The change is bounded by three times the root-weight drop plus the next root weight times the phase gap. -/
theorem weighted_phase_adjacent_unit (K p q a b tpos tneg den n R : PTm k)
    (h : Γ ⊢[PRAAx] ComplexPhase.source n den)
    (hR : Γ ⊢[PRAAx] bounded (ComplexPhase.coefficient tpos tneg den) R one) (hRn : Γ ⊢[PRAAx] le R n) :
    let A := num 3*R*unit p*unit q+n*(unit p+unit q)
    let D := n*unit p*unit q
    Γ ⊢[PRAAx] distanceBounded (weightedPhase K p a b tpos tneg den (succ n))
      (weightedPhase K q a b tpos tneg den n)
      (num 3*monus (rootWeight K a b n) (rootWeight K a b (succ n))*D+rootWeight K a b (succ n)*A)
      (unit K*D) := by
  dsimp only
  let w := rootWeight K a b (succ n)
  let drop := monus (rootWeight K a b n) w
  let u := weight K a b (succ n)
  let v := weight K a b n
  let P := ComplexPhase.sample p (succ n) tpos tneg den
  let Q := ComplexPhase.sample q n tpos tneg den
  let D := n*unit p*unit q
  let A := num 3*R*unit p*unit q+n*(unit p+unit q)
  let U := unit K
  have hU := unit_positive (Γ := Γ) K
  have hD : Γ ⊢[PRAAx] le one D := positive_product _ _ (positive_product _ _ h.andE₁ (unit_positive p)) (unit_positive q)
  have hUD := positive_product _ _ hU hD
  have phase := ComplexPhaseVariation.sample_adjacent_unit p q n tpos tneg den R h hR hRn
  have varyPhase : Γ ⊢[PRAAx] distanceBounded (qmul u P) (qmul u Q) (w*A) (U*D) :=
    GaussianRationalReciprocal.bound_congr
      (GaussianRationalRoundedPower.multiplication_difference u P Q).eqSymm (.eqRefl _) (.eqRefl _)
      (GaussianRationalReciprocal.bounded_product _ _ _ _ _ _ hU hD (weight_bound K a b (succ n)) phase)
  have oneWeight : Γ ⊢[PRAAx] bounded v one one :=
    bounded_radius_mono _ _ _ _ _ hU (le_refl one)
      (le_congr (Common.mul_one_right _).eqSymm (one_mul _).eqSymm (rw_le K a b n)) (weight_bound K a b n)
  have varyWeight := GaussianNameRingLaws.product_left_error u v Q drop U (num 3) one hU
    (weight_drop K a b n) (ComplexPhaseMagnitude.sample_bound_three q n tpos tneg den h) oneWeight
  have sameDen := distance_radius_mono _ _ _ _ (drop*num 3*D) (U*D) hU hUD
    (le_of_eq_add (d := zero) (by ipra_ring)) varyWeight
  exact distance_congr (.eqRefl _) (.eqRefl _) (by dsimp only [drop, w, D, A]; ipra_ring) (.eqRefl _)
    (distance_triangle_same _ _ _ _ _ _ hUD varyPhase sameDen)

theorem weighted_phase_adjacent (K p q a b tpos tneg den n R : PTm k)
    (h : Γ ⊢[PRAAx] ComplexPhase.source n den)
    (hR : Γ ⊢[PRAAx] bounded (ComplexPhase.coefficient tpos tneg den) R one) (hRn : Γ ⊢[PRAAx] le R n) :
    let A := num 9*R*unit p*unit q+n*(unit p+unit q)
    let D := n*unit p*unit q
    Γ ⊢[PRAAx] distanceBounded (weightedPhase K p a b tpos tneg den (succ n))
      (weightedPhase K q a b tpos tneg den n)
      (num 3*monus (rootWeight K a b n) (rootWeight K a b (succ n))*D+rootWeight K a b (succ n)*A)
      (unit K*D) := by
  dsimp only
  have hDen := positive_product _ _ (unit_positive K)
    (positive_product _ _ (positive_product _ _ h.andE₁ (unit_positive p)) (unit_positive q))
  exact GaussianRationalDistanceOrder.distance_radius_mono_same hDen
    (le_of_eq_add (d := rootWeight K a b (succ n)*(num 6*R*unit p*unit q)) (by ipra_ring))
    (weighted_phase_adjacent_unit K p q a b tpos tneg den n R h hR hRn)

/-- At `n ≥ 2^(d*t)`, the literal normalized weight is at most
`2^(-t)` when `b ≤ d*a`. -/
theorem weight_relative_decay (K a b n d t : PTm k) (hb : Γ ⊢[PRAAx] le one b)
    (hab : Γ ⊢[PRAAx] le b (d*a)) (hn : Γ ⊢[PRAAx] le (unit (d*t)) n) :
    Γ ⊢[PRAAx] le (unit t*rootWeight K a b n) (unit K) := by
  let w := rootWeight K a b n
  let S := unit t
  have exps : Γ ⊢[PRAAx] le (t*b) ((d*t)*a) :=
    le_congr (.eqRefl _) (by ipra_ring) (mul_le_mul_left t hab)
  have small : Γ ⊢[PRAAx] le (pw S b) (pw n a) :=
    le_trans (le_congr (pw_pow two t b).eqSymm (pw_pow two (d*t) a).eqSymm
      (pw_le_pw_exp (le_succ_self one) exps)) (pw_le_pw a hn)
  have test : Γ ⊢[PRAAx] le (pw (S*w) b) (pw (unit K) b) :=
    le_congr ((pw_mul_bases S w b).eqTrans (mul_comm _ _)).eqSymm (pw_pow two K b).eqSymm
      (le_trans (mul_le_mul_left (pw w b) small) (rw_spec_le K a b n hb))
  have bs := Common.pos_of_one_le hb
  exact PowerCleared.pw_le_cancel (le_congr (congrAp2 powF bs (.eqRefl _)) (congrAp2 powF bs (.eqRefl _)) test)

/-- With `a/b ≥ 1/2`, the literal root weight above `2^(2t)` is at most `2^-t` after normalization. -/
theorem weight_half_plane_decay (K a b n t : PTm k) (hb : Γ ⊢[PRAAx] le one b)
    (hab : Γ ⊢[PRAAx] le b (two*a)) (hn : Γ ⊢[PRAAx] le (unit (two*t)) n) :
    Γ ⊢[PRAAx] le (unit t*rootWeight K a b n) (unit K) :=
  weight_relative_decay K a b n two t hb hab hn

/-- On the half-plane dyadic clock the actual weighted phase is at most `3·2^-t`. -/
theorem weighted_phase_half_plane (K p a b tpos tneg den n t : PTm k)
    (h : Γ ⊢[PRAAx] ComplexPhase.source n den) (hb : Γ ⊢[PRAAx] le one b)
    (hab : Γ ⊢[PRAAx] le b (two*a)) (hn : Γ ⊢[PRAAx] le (unit (two*t)) n) :
    Γ ⊢[PRAAx] bounded (weightedPhase K p a b tpos tneg den n) (num 3) (unit t) :=
  bounded_radius_mono _ _ _ _ _ (unit_positive K) (unit_positive t)
    (le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_left (num 3) (weight_half_plane_decay K a b n t hb hab hn)))
    (weighted_phase_bound K p a b tpos tneg den n h)

/-- The decay precision and the denominator used to bound the phase
increment can be chosen independently on the same shell. -/
theorem weighted_phase_geometric_shell_unit_at (K p a b tpos tneg den n R d t B : PTm k)
    (h : Γ ⊢[PRAAx] ComplexPhase.source n den)
    (hR : Γ ⊢[PRAAx] bounded (ComplexPhase.coefficient tpos tneg den) R one) (hRn : Γ ⊢[PRAAx] le R n)
    (hb : Γ ⊢[PRAAx] le one b) (hab : Γ ⊢[PRAAx] le b (d*a)) (hn : Γ ⊢[PRAAx] le (unit (d*t)) n)
    (hB : Γ ⊢[PRAAx] le one B) (hBn : Γ ⊢[PRAAx] le B n) :
    let T := unit t
    let U := unit K
    let V := unit p
    let E := T*B*V
    let drop := monus (rootWeight K a b n) (rootWeight K a b (succ n))
    Γ ⊢[PRAAx] distanceBounded (weightedPhase K p a b tpos tneg den (succ n))
      (weightedPhase K p a b tpos tneg den n) (num 3*drop*E+U*(num 3*R*V+two*B)) (U*E) := by
  dsimp only
  let T := unit t
  let U := unit K
  let V := unit p
  let w := rootWeight K a b (succ n)
  have hT := unit_positive (Γ := Γ) t
  have hU := unit_positive (Γ := Γ) K
  have hV := unit_positive (Γ := Γ) p
  have decay : Γ ⊢[PRAAx] le (T*w) U :=
    weight_relative_decay K a b (succ n) d t hb hab (le_trans hn (le_succ_self n))
  have decayB := Common.mul_le_mul hBn decay
  apply distance_radius_mono _ _ _ _ _ _
    (positive_product _ _ hU (positive_product _ _ (positive_product _ _ h.andE₁ hV) hV))
    (positive_product _ _ hU (positive_product _ _ (positive_product _ _ hT hB) hV)) _
    (weighted_phase_adjacent_unit K p p a b tpos tneg den n R h hR hRn)
  let natCast := fun x => Groth.ι (IPRA.Q.mk Γ x)
  ipra_le 3*natCast U*natCast R*(natCast V)^3*sl decayB + 2*natCast U*natCast n*natCast B*(natCast V)^2*sl decay

theorem weighted_phase_geometric_shell_at (K p a b tpos tneg den n R d t B : PTm k)
    (h : Γ ⊢[PRAAx] ComplexPhase.source n den)
    (hR : Γ ⊢[PRAAx] bounded (ComplexPhase.coefficient tpos tneg den) R one) (hRn : Γ ⊢[PRAAx] le R n)
    (hb : Γ ⊢[PRAAx] le one b) (hab : Γ ⊢[PRAAx] le b (d*a)) (hn : Γ ⊢[PRAAx] le (unit (d*t)) n)
    (hB : Γ ⊢[PRAAx] le one B) (hBn : Γ ⊢[PRAAx] le B n) :
    let T := unit t
    let U := unit K
    let V := unit p
    let E := T*B*V
    let drop := monus (rootWeight K a b n) (rootWeight K a b (succ n))
    Γ ⊢[PRAAx] distanceBounded (weightedPhase K p a b tpos tneg den (succ n))
      (weightedPhase K p a b tpos tneg den n) (num 3*drop*E+U*(num 9*R*V+two*B)) (U*E) := by
  dsimp only
  have hDen := positive_product _ _ (unit_positive K)
    (positive_product _ _ (positive_product _ _ (unit_positive t) hB) (unit_positive p))
  exact GaussianRationalDistanceOrder.distance_radius_mono_same hDen
    (le_of_eq_add (d := unit K*(num 6*R*unit p)) (by ipra_ring))
    (weighted_phase_geometric_shell_unit_at K p a b tpos tneg den n R d t B h hR hRn hb hab hn hB hBn)

/-- On a geometric shell above `B = 2^(d*t)`, the adjacent error is
the cleared root drop times `3/2^K`, plus `9R/(2^t*B)` and the phase
rounding allowance `2/2^(p+t)`. -/
theorem weighted_phase_geometric_shell (K p a b tpos tneg den n R d t : PTm k)
    (h : Γ ⊢[PRAAx] ComplexPhase.source n den)
    (hR : Γ ⊢[PRAAx] bounded (ComplexPhase.coefficient tpos tneg den) R one) (hRn : Γ ⊢[PRAAx] le R n)
    (hb : Γ ⊢[PRAAx] le one b) (hab : Γ ⊢[PRAAx] le b (d*a)) (hn : Γ ⊢[PRAAx] le (unit (d*t)) n) :
    let T := unit t
    let B := unit (d*t)
    let U := unit K
    let V := unit p
    let E := T*B*V
    let drop := monus (rootWeight K a b n) (rootWeight K a b (succ n))
    Γ ⊢[PRAAx] distanceBounded (weightedPhase K p a b tpos tneg den (succ n))
      (weightedPhase K p a b tpos tneg den n) (num 3*drop*E+U*(num 9*R*V+two*B)) (U*E) :=
  weighted_phase_geometric_shell_at K p a b tpos tneg den n R d t _
    h hR hRn hb hab hn (unit_positive _) hn

/-- On a dyadic shell the adjacent error is the cleared root drop times `3/2^K`,
plus `9R/2^(3t)` and the phase rounding allowance `2/2^(p+t)`. -/
theorem weighted_phase_shell (K p a b tpos tneg den n R t : PTm k)
    (h : Γ ⊢[PRAAx] ComplexPhase.source n den)
    (hR : Γ ⊢[PRAAx] bounded (ComplexPhase.coefficient tpos tneg den) R one) (hRn : Γ ⊢[PRAAx] le R n)
    (hb : Γ ⊢[PRAAx] le one b) (hab : Γ ⊢[PRAAx] le b (two*a)) (hn : Γ ⊢[PRAAx] le (unit (two*t)) n) :
    let T := unit t
    let U := unit K
    let V := unit p
    let E := T*T*T*V
    let drop := monus (rootWeight K a b n) (rootWeight K a b (succ n))
    Γ ⊢[PRAAx] distanceBounded (weightedPhase K p a b tpos tneg den (succ n))
      (weightedPhase K p a b tpos tneg den n) (num 3*drop*E+U*(num 9*R*V+two*T*T)) (U*E) := by
  dsimp only
  let T := unit t
  let B := unit (two*t)
  let U := unit K
  let V := unit p
  let drop := monus (rootWeight K a b n) (rootWeight K a b (succ n))
  have square : Γ ⊢[PRAAx] T*T ≐ B :=
    (pw_add two t t).eqSymm.eqTrans (congrAp2 powF (by ipra_ring) (.eqRefl _))
  have scaleEq : Γ ⊢[PRAAx] T*B*V ≐ T*T*T*V :=
    (congrMul (congrMul (.eqRefl _) square.eqSymm) (.eqRefl _)).eqTrans (by ipra_ring)
  have rowEq : Γ ⊢[PRAAx] two*B ≐ two*T*T :=
    (congrMul (.eqRefl _) square.eqSymm).eqTrans (by ipra_ring)
  exact distance_congr (.eqRefl _) (.eqRefl _)
    (congrAdd (congrMul (.eqRefl (num 3*drop)) scaleEq)
      (congrMul (.eqRefl U) (congrAdd (.eqRefl (num 9*R*V)) rowEq)))
    (congrMul (.eqRefl U) scaleEq)
    (weighted_phase_geometric_shell K p a b tpos tneg den n R two t h hR hRn hb hab hn)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ComplexQuarticVariation
