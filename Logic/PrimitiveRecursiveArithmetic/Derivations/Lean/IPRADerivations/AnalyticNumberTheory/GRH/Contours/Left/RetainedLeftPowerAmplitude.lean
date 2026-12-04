import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Left.RetainedLeftContourPowerMesh
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Bounds.RootWeightExponent
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Kernel.RetainedKernelDividedDifference
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedCrossedRootAmplitude

/-! # Sharp real amplitude of the original left-contour power sample -/

set_option autoImplicit false
set_option maxHeartbeats 730000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLeftPowerAmplitude

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianRationalHorner (qmul positive_product)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bounded_product_one_left bounded_product bound_congr)
open GaussianRationalNaturalScale (naturalPoint natScale_as_product)
open GaussianNamedNaturalScale (natural_point_bound)
open GaussianReciprocalHorner (qmul_associative)
open RetainedHorizontalContourKernel (powerSample)
open ComplexQuarticVariation (weight weight_bound)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem relative_root_bound (p N L S : PTm n) (hN : Γ ⊢[PRAAx] le one N)
    (hS : Γ ⊢[PRAAx] le one S) (hx : Γ ⊢[PRAAx] le (num 8*L) (num 3*S)) :
    Γ ⊢[PRAAx] le (rootWeight p (monus (two*S) L) S N) (rootWeight p (num 13) (num 8) N) := by
  let a := monus (two*S) L
  let R := num 8*S
  have eight : Γ ⊢[PRAAx] le one (num 8 : PTm n) := Common.one_le_succ (num 7)
  have hR := positive_product _ _ eight hS
  have inside : Γ ⊢[PRAAx] le L (two*S) := by
    apply Common.mul_cancel_le eight
    exact le_trans hx (le_of_eq_add (d := num 13*S) (by ipra_ring))
  have restore : Γ ⊢[PRAAx] L+a ≐ two*S := (eq_add_of_le inside).eqSymm
  have ea : Γ ⊢[PRAAx] le (num 13*S) (num 8*a) := by
    apply le_of_add_le_add_right (c := num 8*L)
    have endSum : Γ ⊢[PRAAx] num 8*a+num 8*L ≐ num 16*S :=
      (by ipra_ring : Γ ⊢[PRAAx] num 8*a+num 8*L ≐ num 8*(L+a)).eqTrans
        ((congrMul (.eqRefl _) restore).eqTrans (by ipra_ring))
    exact le_congr (.eqRefl _) endSum.eqSymm
      (le_congr (.eqRefl _) (by ipra_ring) (add_le_add₂ (le_refl (num 13*S)) hx))
  have lift : Γ ⊢[PRAAx] rootWeight p a S N ≐ rootWeight p (num 8*a) R N :=
    rw_equivalent_exponents p N hS hR (by unfold R; ipra_ring)
  have lower : Γ ⊢[PRAAx] rootWeight p (num 13*S) R N ≐ rootWeight p (num 13) (num 8) N :=
    rw_equivalent_exponents p N hR eight (by unfold R; ipra_ring)
  exact le_congr lift.eqSymm lower (rw_exponent_anti p R N hR hN ea)

/-- An eighth-power test on the rational amplitude scale pays the exact
real weight already stored in the original power sample. -/
theorem scaled_weight_bound (p N L S C D : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hS : Γ ⊢[PRAAx] le one S)
    (hx : Γ ⊢[PRAAx] le (num 8*L) (num 3*S))
    (hscale : Γ ⊢[PRAAx] le (pw N (num 3)*pw D (num 8)) (pw C (num 8))) :
    Γ ⊢[PRAAx] le (D*pw N two*rootWeight p (monus (two*S) L) S N) (C*unit p) := by
  let v := rootWeight p (num 13) (num 8) N
  let U := unit p
  let k : PTm n := num 8
  have hv : Γ ⊢[PRAAx] le (pw v k*pw N (num 13)) (pw U k) :=
    le_congr (.eqRefl _) (pw_pow two p k).eqSymm
      (rw_spec_le p (num 13) k N (Common.one_le_succ (num 7)))
  have hprod := Common.mul_le_mul hscale hv
  have eN : Γ ⊢[PRAAx] two*k ≐ num 3+num 13 := by unfold k; ipra_ring
  have readN : Γ ⊢[PRAAx] pw (pw N two) k ≐ pw N (num 3)*pw N (num 13) :=
    (pw_pow _ _ _).eqTrans
      ((congrAp2 powF eN (.eqRefl _)).eqTrans (pw_add N (num 3) (num 13)))
  have expand : Γ ⊢[PRAAx] pw (D*pw N two*v) k ≐
      (pw N (num 3)*pw D k)*(pw v k*pw N (num 13)) := by
    refine (pw_mul_bases _ _ _).eqTrans
      ((congrMul (pw_mul_bases _ _ _) (.eqRefl _)).eqTrans ?_)
    exact (congrMul (congrMul (.eqRefl _) readN) (.eqRefl _)).eqTrans (by ipra_ring)
  have powers : Γ ⊢[PRAAx] le (pw (D*pw N two*v) k) (pw (C*U) k) :=
    le_congr expand.eqSymm (pw_mul_bases C U k).eqSymm hprod
  exact le_trans (mul_le_mul_left (D*pw N two) (relative_root_bound p N L S hN hS hx))
    (PowerCleared.pw_le_cancel (k := num 7) powers)

/-- The original power sample has amplitude bounded by N times the
three-eighths scale, with the existing phase rounding allowance. -/
theorem power_sample_bound (p N L S a b C D : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hS : Γ ⊢[PRAAx] le one S) (hD : Γ ⊢[PRAAx] le one D)
    (hx : Γ ⊢[PRAAx] le (num 8*L) (num 3*S))
    (hscale : Γ ⊢[PRAAx] le (pw N (num 3)*pw D (num 8)) (pw C (num 8))) :
    Γ ⊢[PRAAx] bounded (powerSample p N L S a b) (N*C*(unit p+two)) (D*unit p) := by
  let k := monus (two*S) L
  let w := rootWeight p k S N
  let U := unit p
  let A := pw N (num 3)
  let X := naturalPoint A
  let Q := weight p k S N
  let P := ComplexPhase.sample p N b a S
  have hU : Γ ⊢[PRAAx] le one U := unit_positive p
  have raw : Γ ⊢[PRAAx] bounded (qmul X Q) (A*w) U :=
    bounded_product_one_left hU (natural_point_bound A) (weight_bound p k S N)
  have sharp : Γ ⊢[PRAAx] bounded (qmul X Q) (N*C) D := by
    apply bounded_radius_mono _ _ _ _ _ hU hD ?_ raw
    have scaled := mul_le_mul_right N (scaled_weight_bound p N L S C D hN hS hx hscale)
    exact le_congr
      ((by ipra_ring : Γ ⊢[PRAAx] D*pw N two*w*N ≐ (pw N two*N)*w*D).eqTrans
        (congrMul (congrMul (pw_succ N two).eqSymm (.eqRefl _)) (.eqRefl _)))
      (by ipra_ring) scaled
  have phase : Γ ⊢[PRAAx] bounded P (U+two) U := ComplexPhaseMagnitude.sample_bound p N b a S (.andI hN hS)
  have read : Γ ⊢[PRAAx] powerSample p N L S a b ≐ qmul (qmul X Q) P :=
    (natScale_as_product A (qmul Q P)).eqTrans (qmul_associative X Q P).eqSymm
  exact bound_congr read.eqSymm (.eqRefl _) (.eqRefl _) (bounded_product _ _ _ _ _ _ hD hU sharp phase)

/-- The upward dyadic enclosure of the three-eighths power uses the
same root search as the actual contour sampler. -/
def ceilingNumerator (j N : PTm n) : PTm n := N*succ (rootWeight j (num 5) (num 8) N)

theorem ceiling_eighth_enclosure (j N : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] le (pw (N*rootWeight j (num 5) (num 8) N) (num 8))
      (pw N (num 3)*pw (unit j) (num 8)) ⋏
      le (pw N (num 3)*pw (unit j) (num 8)) (pw (ceilingNumerator j N) (num 8)) := by
  let b : PTm n := num 8
  let P := unit j
  let w := rootWeight j (num 5) b N
  have eN : Γ ⊢[PRAAx] b ≐ num 3+num 5 := by unfold b; ipra_ring
  have readN : Γ ⊢[PRAAx] pw N b ≐ pw N (num 3)*pw N (num 5) :=
    (congrAp2 powF eN (.eqRefl _)).eqTrans (pw_add N (num 3) (num 5))
  have expand (x : PTm n) : Γ ⊢[PRAAx] pw (N*x) b ≐
      pw N (num 3)*(pw x b*pw N (num 5)) :=
    (pw_mul_bases _ _ _).eqTrans ((congrMul readN (.eqRefl _)).eqTrans (by ipra_ring))
  have lower : Γ ⊢[PRAAx] le (pw w b*pw N (num 5)) (pw P b) :=
    le_congr (.eqRefl _) (pw_pow two j b).eqSymm
      (rw_spec_le j (num 5) b N (Common.one_le_succ (num 7)))
  have upper : Γ ⊢[PRAAx] le (pw P b) (pw (succ w) b*pw N (num 5)) := by
    refine .orE (lt_or_le w P) ?_ ?_
    · exact le_of_lt (lt_congr (pw_pow two j b).eqSymm (.eqRefl _)
        (rw_spec_gt j (num 5) b N Prf.hyp0))
    · let Δ := le P w :: Γ
      have bigger : Δ ⊢[PRAAx] le (pw P b) (pw (succ w) b) :=
        pw_le_pw b (le_trans Prf.hyp0 (le_succ_self w))
      have n5 : Δ ⊢[PRAAx] le one (pw N (num 5)) := BlockChain.one_le_pw' hN.wk (num 5)
      exact le_trans bigger (le_congr (Common.mul_one_right _)
        (.eqRefl _) (mul_le_mul_left (pw (succ w) b) n5))
  exact .andI
    (le_congr (expand w).eqSymm (.eqRefl _) (mul_le_mul_left (pw N (num 3)) lower))
    (le_congr (.eqRefl _) (expand (succ w)).eqSymm (mul_le_mul_left (pw N (num 3)) upper))

theorem power_sample_against_ceiling (p j N L S a b : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hS : Γ ⊢[PRAAx] le one S)
    (hx : Γ ⊢[PRAAx] le (num 8*L) (num 3*S)) :
    Γ ⊢[PRAAx] bounded (powerSample p N L S a b)
      (N*ceilingNumerator j N*(unit p+two)) (unit j*unit p) :=
  power_sample_bound _ _ _ _ _ _ _ _ hN hS (unit_positive _) hx (ceiling_eighth_enclosure j N hN).andE₂

private theorem smoothing_scale (y h C D : PTm n) (hsmall : Γ ⊢[PRAAx] le (num 8*h) y)
    (hscale : Γ ⊢[PRAAx] le (pw y (num 3)*pw D (num 8)) (pw C (num 8))) :
    Γ ⊢[PRAAx] le (pw (y+h) (num 3)*pw (num 8*D) (num 8)) (pw (num 9*C) (num 8)) := by
  let A : PTm n := num 8
  let B : PTm n := num 9
  let t : PTm n := num 3
  let r : PTm n := num 5
  let k : PTm n := num 8
  have ksplit : Γ ⊢[PRAAx] k ≐ t+r := by unfold k t r; ipra_ring
  have split (x : PTm n) : Γ ⊢[PRAAx] pw x k ≐ pw x t*pw x r :=
    (congrAp2 powF ksplit (.eqRefl _)).eqTrans (pw_add _ _ _)
  have ratio : Γ ⊢[PRAAx] le (A*(y+h)) (B*y) :=
    le_congr (by unfold A; ipra_ring) (by unfold A B; ipra_ring)
      (add_le_add₂ (le_refl (A*y)) hsmall)
  have cubic : Γ ⊢[PRAAx] le (pw A t*pw (y+h) t) (pw B t*pw y t) :=
    le_congr (pw_mul_bases _ _ _) (pw_mul_bases _ _ _) (pw_le_pw t ratio)
  have factor : Γ ⊢[PRAAx] le (pw A r) (pw B r) := pw_le_pw _ (by unfold A B; ipra_le 1)
  have first : Γ ⊢[PRAAx] le (pw (y+h) t*(pw A k*pw D k)) (pw B k*(pw y t*pw D k)) := by
    refine le_congr ?_ ?_ (Common.mul_le_mul cubic (mul_le_mul_right (pw D k) factor))
    · exact (by ipra_ring : Γ ⊢[PRAAx] pw A t*pw (y+h) t*(pw A r*pw D k) ≐
        pw (y+h) t*((pw A t*pw A r)*pw D k)).eqTrans
          (congrMul (.eqRefl _) (congrMul (split A).eqSymm (.eqRefl _)))
    · exact (by ipra_ring : Γ ⊢[PRAAx] pw B t*pw y t*(pw B r*pw D k) ≐
        (pw B t*pw B r)*(pw y t*pw D k)).eqTrans
          (congrMul (split B).eqSymm (.eqRefl _))
  exact le_congr (congrMul (.eqRefl _) (pw_mul_bases A D k).eqSymm) (pw_mul_bases B C k).eqSymm
    (le_trans first (mul_le_mul_left (pw B k) hscale))

private theorem endpoint_budget (y h H C P : PTm n)
    (hsmall : Γ ⊢[PRAAx] le (num 8*h) y) (hH : Γ ⊢[PRAAx] le y (h*H))
    (hP : Γ ⊢[PRAAx] le (num 8) P) :
    Γ ⊢[PRAAx] le ((y+h+y)*(num 9*C)*(P+two)) ((h*(num 4*H*C))*(num 8*P)) := by
  have h2 : Γ ⊢[PRAAx] le (two*h) y :=
    le_trans (mul_le_mul_right h (by ipra_le 6)) hsmall
  have span : Γ ⊢[PRAAx] le (two*(y+h+y)) (num 5*(h*H)) :=
    le_trans (le_congr (by ipra_ring) (by ipra_ring) (add_le_add₂ (le_refl (num 4*y)) h2))
      (mul_le_mul_left (num 5) hH)
  have phase : Γ ⊢[PRAAx] le (num 4*(P+two)) (num 5*P) :=
    le_congr (by ipra_ring) (by ipra_ring) (add_le_add₂ (le_refl (num 4*P)) hP)
  have combined := mul_le_mul_right (num 9*C) (Common.mul_le_mul span phase)
  have gain : Γ ⊢[PRAAx] le (num 225) (num 256) := by ipra_le 31
  have sharpened : Γ ⊢[PRAAx] le (num 5*(h*H)*(num 5*P)*(num 9*C)) (num 256*(h*H*C*P)) :=
    le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_right (h*H*C*P) gain)
  apply Common.mul_cancel_le (Common.one_le_succ (num 7))
  exact le_congr (by ipra_ring) (by ipra_ring) (le_trans combined sharpened)

/-- The actual high-bin numerator is bounded at the three-eighths
scale. The exact endpoint budgets absorb the phase rounding. -/
theorem numerator_bound (p y h L S a b H C D : PTm n)
    (hy : Γ ⊢[PRAAx] le one y) (hS : Γ ⊢[PRAAx] le one S) (hD : Γ ⊢[PRAAx] le one D)
    (hx : Γ ⊢[PRAAx] le (num 8*L) (num 3*S))
    (hsmall : Γ ⊢[PRAAx] le (num 8*h) y) (hH : Γ ⊢[PRAAx] le y (h*H))
    (hp : Γ ⊢[PRAAx] le (num 3) p)
    (hscale : Γ ⊢[PRAAx] le (pw y (num 3)*pw D (num 8)) (pw C (num 8))) :
    Γ ⊢[PRAAx] bounded (RetainedKernelDividedDifference.numerator p y h L S a b)
      (h*(num 4*H*C)) D := by
  let Y := y+h
  let P := unit p
  let B := num 8*D
  let A := num 9*C
  have hB : Γ ⊢[PRAAx] le one B := positive_product _ _ (Common.one_le_succ (num 7)) hD
  have hP : Γ ⊢[PRAAx] le one P := unit_positive p
  have hY : Γ ⊢[PRAAx] le one Y := le_trans hy (le_add_right _ _)
  have upperScale := smoothing_scale y h C D hsmall hscale
  have lowerScale : Γ ⊢[PRAAx] le (pw y (num 3)*pw B (num 8)) (pw A (num 8)) :=
    le_trans (mul_le_mul_right (pw B (num 8)) (pw_le_pw (num 3) (le_add_right y h))) upperScale
  have up := power_sample_bound p Y L S a b A B hY hS hB hx upperScale
  have low := power_sample_bound p y L S a b A B hy hS hB hx lowerScale
  have den := positive_product _ _ hB hP
  have joined := GaussianMonicResidualRadius.bounded_difference_same_den _ _ _ _ _ den up low
  have P8 : Γ ⊢[PRAAx] le (num 8) P :=
    le_congr (pw_numeral 2 3) (.eqRefl _) (pw_le_pw_exp Common.one_le_two hp)
  have paid := mul_le_mul_right D (endpoint_budget y h H C P hsmall hH P8)
  exact bounded_radius_mono _ _ _ _ _ den hD
    (le_congr (by unfold Y A; ipra_ring) (by unfold B; ipra_ring) paid) joined

theorem numerator_bound_at_ceiling (p j y h L S a b H : PTm n)
    (hy : Γ ⊢[PRAAx] le one y) (hS : Γ ⊢[PRAAx] le one S)
    (hx : Γ ⊢[PRAAx] le (num 8*L) (num 3*S))
    (hsmall : Γ ⊢[PRAAx] le (num 8*h) y) (hH : Γ ⊢[PRAAx] le y (h*H))
    (hp : Γ ⊢[PRAAx] le (num 3) p) :
    Γ ⊢[PRAAx] bounded (RetainedKernelDividedDifference.numerator p y h L S a b)
      (h*(num 4*H*ceilingNumerator j y)) (unit j) :=
  numerator_bound _ _ _ _ _ _ _ _ _ _ hy hS (unit_positive j) hx hsmall hH hp
    (ceiling_eighth_enclosure j y hy).andE₂

/-- The three-eighths cap follows from the literal left mark index on
every refinement of the selected rectangle mesh. -/
theorem refined_left_abscissa_cap (N Q A a : PTm n) (ha : Γ ⊢[PRAAx] le a N) :
    let L := A*RetainedRectangleRootSelection.leftNumerator N Q a
    let S := A*RetainedRectangleRootSelection.meshDenominator N Q
    Γ ⊢[PRAAx] le (num 8*L) (num 3*S) := by
  dsimp [RetainedRectangleRootSelection.leftNumerator, RetainedRectangleRootSelection.meshDenominator]
  exact le_congr (by ipra_ring) (by ipra_ring)
    (mul_le_mul_right (num 8*A*Q) (add_le_add₂ (le_refl (two*N)) ha))

/-- The high-bin hypothesis of the original left kernel receiver holds
at the literal refined abscissa, evaluated on either signed ordinate. -/
theorem refined_numerator_bound_at_ceiling (p j y h N Q A a u v H : PTm n)
    (hy : Γ ⊢[PRAAx] le one y) (hN : Γ ⊢[PRAAx] le one N)
    (hQ : Γ ⊢[PRAAx] le one Q) (hA : Γ ⊢[PRAAx] le one A)
    (ha : Γ ⊢[PRAAx] le a N)
    (hsmall : Γ ⊢[PRAAx] le (num 8*h) y) (hH : Γ ⊢[PRAAx] le y (h*H))
    (hp : Γ ⊢[PRAAx] le (num 3) p) :
    let L := A*RetainedRectangleRootSelection.leftNumerator N Q a
    let S := A*RetainedRectangleRootSelection.meshDenominator N Q
    Γ ⊢[PRAAx] bounded (RetainedKernelDividedDifference.numerator p y h L S u v)
      (h*(num 4*H*ceilingNumerator j y)) (unit j) := by
  intro L S
  have hS : Γ ⊢[PRAAx] le one S :=
    positive_product _ _ hA
      (positive_product _ _ (positive_product _ _ (Common.one_le_succ (num 7)) hN) hQ)
  exact numerator_bound_at_ceiling _ _ _ _ _ _ _ _ _ hy hS
    (refined_left_abscissa_cap N Q A a ha) hsmall hH hp

/-- An integer secant certificate for all exponents at most three
halves on the original small smoothing interval. -/
theorem smoothing_amplitude_secant (y h : PTm n) (small : Γ ⊢[PRAAx] le (num 8*h) y) :
    Γ ⊢[PRAAx] le (pw (num 5) two*pw (y+h) (num 3))
      (pw (num 5*y+num 8*h) two*y) := by
  have cubic (u : PTm n) : Γ ⊢[PRAAx] pw u (num 3) ≐ u*u*u :=
    (pw_succ u two).eqTrans (congrMul (Common.pw_two u) (.eqRefl _))
  have h3 : Γ ⊢[PRAAx] le (num 3*h) y := le_trans (mul_le_mul_right h (by ipra_le 5)) small
  have reserve : Γ ⊢[PRAAx] le (num 25) (num 32) := by ipra_le 7
  have h25 : Γ ⊢[PRAAx] le (num 25*h) (num 4*y) :=
    le_trans (mul_le_mul_right h reserve)
      (le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_left (num 4) small))
  have tail : Γ ⊢[PRAAx] le (num 25*h*h*h) (num 4*y*h*h) :=
    le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_right (h*h) h25)
  have cover : Γ ⊢[PRAAx] le (num 15*y*h*h) (num 5*y*y*h) :=
    le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_right (num 5*y*h) h3)
  have correction : Γ ⊢[PRAAx] le (num 11*y*h*h+num 25*h*h*h) (num 5*y*y*h) :=
    le_trans (le_congr (.eqRefl _) (by ipra_ring) (add_le_add₂ (le_refl (num 11*y*h*h)) tail)) cover
  let commonTerms := num 25*y*y*y+num 75*y*y*h+num 64*y*h*h
  have comparison := add_le_add₂ (le_refl commonTerms) correction
  exact le_congr
    ((by unfold commonTerms; ipra_ring : Γ ⊢[PRAAx]
      commonTerms+(num 11*y*h*h+num 25*h*h*h) ≐ num 25*((y+h)*(y+h)*(y+h))).eqTrans
      (congrMul (pw_numeral 5 2).eqSymm (cubic (y+h)).eqSymm))
    ((by unfold commonTerms; ipra_ring : Γ ⊢[PRAAx]
      commonTerms+num 5*y*y*h ≐ (num 5*y+num 8*h)*(num 5*y+num 8*h)*y).eqTrans
      (congrMul (Common.pw_two _).eqSymm (.eqRefl _))) comparison

/-- A secant of slope 8/5 bounds the actual unnormalized radial
amplitude at the two smoothing endpoints. The only extra term is
the earlier dyadic root-rounding allowance. -/
theorem left_radial_amplitude_secant (p y h L S : PTm n) (hy : Γ ⊢[PRAAx] le one y)
    (hS : Γ ⊢[PRAAx] le one S) (hx : Γ ⊢[PRAAx] le (num 8*L) (num 3*S))
    (small : Γ ⊢[PRAAx] le (num 8*h) y) :
    let a := monus (two*S) L
    Γ ⊢[PRAAx] le ((num 5*y)*RetainedCrossedRootAmplitude.amplitude p a S (y+h))
      ((num 5*y+num 8*h)*(RetainedCrossedRootAmplitude.amplitude p a S y+pw y (num 3))) := by
  intro a
  have half : Γ ⊢[PRAAx] le (two*L) S := by
    apply Common.mul_cancel_le (Common.one_le_succ (num 3))
    exact le_congr (by ipra_ring) (.eqRefl _)
      (le_trans hx (le_of_eq_add (d := S) (by ipra_ring)))
  have inside : Γ ⊢[PRAAx] le L (two*S) := by
    refine le_trans ?_ (le_trans half ?_)
    · exact le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right L Common.one_le_two)
    · exact le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right S Common.one_le_two)
  have restore : Γ ⊢[PRAAx] L+a ≐ two*S := (eq_add_of_le inside).eqSymm
  have above : Γ ⊢[PRAAx] le a (num 3*S) :=
    le_trans (Common.monus_le_self _ _) (le_of_eq_add (d := S) (by ipra_ring))
  have split : Γ ⊢[PRAAx] num 3*S ≐ (S+L)+a :=
    (by ipra_ring : Γ ⊢[PRAAx] num 3*S ≐ S+two*S).eqTrans
      ((congrAdd (.eqRefl S) restore.eqSymm).eqTrans (add_assoc _ _ _).eqSymm)
  have read : Γ ⊢[PRAAx] monus (num 3*S) a ≐ S+L :=
    (congrMonus split (.eqRefl _)).eqTrans (add_monus _ _)
  have exponent : Γ ⊢[PRAAx] le (two*monus (num 3*S) a) (num 3*S) :=
    le_congr ((by ipra_ring : Γ ⊢[PRAAx] two*S+two*L ≐ two*(S+L)).eqTrans
      (congrMul (.eqRefl two) read.eqSymm)) (by ipra_ring)
      (add_le_add₂ (le_refl (two*S)) half)
  have cert := smoothing_amplitude_secant y h small
  have homogeneous : Γ ⊢[PRAAx] le (pw (num 5*y) two*pw (y+h) (num 3))
      (pw (num 5*y+num 8*h) two*pw y (num 3)) := by
    have scaled := mul_le_mul_right (pw y two) cert
    refine le_congr ?_ ?_ scaled
    · exact (by ipra_ring : Γ ⊢[PRAAx] (pw (num 5) two*pw (y+h) (num 3))*pw y two ≐
        (pw (num 5) two*pw y two)*pw (y+h) (num 3)).eqTrans
          (congrMul (pw_mul_bases _ _ _).eqSymm (.eqRefl _))
    · exact (by ipra_ring : Γ ⊢[PRAAx] (pw (num 5*y+num 8*h) two*y)*pw y two ≐
        pw (num 5*y+num 8*h) two*(pw y two*y)).eqTrans
          (congrMul (.eqRefl _) (pw_succ y two).eqSymm)
  exact RetainedCrossedRootAmplitude.amplitude_le_of_scaled_power p a S y (y+h)
    (num 5*y) (num 5*y+num 8*h) two (num 3) hS Common.one_le_two hy (le_add_right _ _)
    above exponent homogeneous

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLeftPowerAmplitude
