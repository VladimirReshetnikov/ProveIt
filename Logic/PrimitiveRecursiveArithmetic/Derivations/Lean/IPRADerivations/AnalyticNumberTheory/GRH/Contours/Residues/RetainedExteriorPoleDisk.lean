import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Kernel.RetainedRealKernelPrecision
import IPRADerivations.Analysis.Geometry.GeometricBounds.GaussianRationalFiniteGeometric
import IPRADerivations.Analysis.Geometry.GeometricBounds.GaussianRationalGeometricPowerTail

/-! # A fixed rational disk for the exterior pole at zero on the report rectangle -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedExteriorPoleDisk

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Probability.Variance (ad)
open ComplexLogarithmRemainder (code scale oneCode normSq normSq_code eval_re_code eval_im_code)
open GaussianRootAlgebra (equal equal_of_values re_sub im_sub re_scale im_scale re_mul im_mul re_one im_one)
open GaussianRationalHorner (qmul canonical_unique ofGaussian ofGaussian_represents ofGaussian_canonical
  qmul_represents qmul_canonical represents_congr positive_product)
open GaussianRationalMetric (qsub qsub_represents qsub_canonical bounded distanceBounded)
open GaussianRationalReciprocal (reciprocal qone qone_represents_scaled power power_canonical reciprocal_identity)
open GaussianRationalFiniteGeometric (geometricSum)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalSyntheticDivision (qmul_congr qsub_congr)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianReciprocalHorner (qmul_associative qmul_one_right qsub_add_cancel)
open GaussianRationalLowerBounds (lower inverse_bound norm_positive)
open RetainedHorizontalContourGeometry (point)
open GaussianCoefficientNameBounds (bounded_radius_mono)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

def scaleDenominator (H : PTm n) : PTm n := num 8*((H+two)*(H+two))
def contractionNumerator (H : PTm n) : PTm n := monus (num 8*scaleDenominator H) one

private def chartNumerator (H x S a b : PTm n) : PTm n :=
  code (ZT.ofNat (monus (scaleDenominator H*S) x)) (⟨b,a⟩ : ZT n)

/-- 1−z/C at the original physical query, expressed in the common
positive integer denominator. -/
def chart (H x S a b : PTm n) : PTm n :=
  ofGaussian (chartNumerator H x S a b) (scaleDenominator H*S)

theorem scale_lower (H : PTm n) : Γ ⊢[PRAAx] le two (scaleDenominator H) := by
  have h₂ : Γ ⊢[PRAAx] le two (H+two) := le_add_left two H
  have h₄ := mul_le_mul_left (num 8) (Common.mul_le_mul h₂ h₂)
  refine le_trans ?_ h₄
  exact le_of_eq_add (d := num 30) (by ipra_ring)

private theorem chart_norm (H x S a b : PTm n) :
    Γ ⊢[PRAAx] normSq (chartNumerator H x S a b) ≐
      monus (scaleDenominator H*S) x*monus (scaleDenominator H*S) x+ad b a*ad b a := by
  have e := sq_nat (Γ := Γ) (⟨b,a⟩ : ZT n)
  rw [ZT.toZ_sq] at e
  apply deriveNat
  dsimp only [chartNumerator]
  rw [normSq_code,e,ZT.toZ_ofNat]
  ipra_simps
  ring

/-- The disk contains every original physical query of the selected
rectangle. The explicit contraction is independent of the mesh. -/
theorem chart_contracts (H x S a b : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hx : Γ ⊢[PRAAx] le x (two*S))
    (hl : Γ ⊢[PRAAx] le S (num 4*x)) (ht : Γ ⊢[PRAAx] le (ad b a) (H*S)) :
    Γ ⊢[PRAAx] bounded (chart H x S a b) (contractionNumerator H) (num 8*scaleDenominator H) := by
  let C := scaleDenominator H
  let m := contractionNumerator H
  let g := monus (C*S) x
  let d := ad b a
  have hC : Γ ⊢[PRAAx] le one C := le_trans Common.one_le_two (scale_lower H)
  have hCS := positive_product _ _ hC hS
  have h8 : Γ ⊢[PRAAx] le one (num 8*C) := positive_product _ _ (Common.one_le_succ (num 7)) hC
  have hle : Γ ⊢[PRAAx] le x (C*S) := le_trans hx (mul_le_mul_right S (scale_lower H))
  have h0 : Γ ⊢[PRAAx] x+g ≐ C*S := (eq_add_of_le hle).eqSymm
  have h1 : Γ ⊢[PRAAx] one+m ≐ num 8*C := (eq_add_of_le h8).eqSymm
  have hxs : Γ ⊢[PRAAx] le (x*x) ((two*S)*(two*S)) := Common.mul_le_mul hx hx
  have hts : Γ ⊢[PRAAx] le (d*d) ((H*S)*(H*S)) := Common.mul_le_mul ht ht
  have needed : Γ ⊢[PRAAx] le (num 64*(g*g+d*d)) (m*m*(S*S)) := by
    have hh : Γ ⊢[PRAAx] le (x*x+d*d) ((H+two)*(H+two)*(S*S)) := by
      apply le_trans (add_le_add₂ hxs hts)
      ipra_le 4*𝔞 H*𝔞 S^2
    have cross : Γ ⊢[PRAAx] le (C*S*S) (C*S*(num 4*x)) :=
      mul_le_mul_left (C*S) hl
    have rhs : Γ ⊢[PRAAx] m*m+num 16*C ≐ num 64*(C*C)+one := by
      have q := natEq h1
      ipra_lc (𝔞 m+8*𝔞 C-1)*q
    have lo : Γ ⊢[PRAAx] le (num 64*(g*g+d*d)+num 16*C*(S*S)) (num 64*(C*C)*(S*S)) := by
      have hzero := natEq h0
      simp only [Q.mk_add,Q.mk_mul,map_add,map_mul] at hzero
      have sq : Γ ⊢[PRAAx] g*g+x*x+two*g*x ≐ (C*S)*(C*S) := by
        ipra_lc (𝔞 g+𝔞 x+𝔞 C*𝔞 S)*hzero
      have expr : Γ ⊢[PRAAx] g*g+two*(C*S)*x ≐ (C*S)*(C*S)+x*x := by
        ipra_lc natEq sq - 2*𝔞 x*hzero
      have hh' : Γ ⊢[PRAAx] le (num 64*(x*x+d*d)) (num 8*C*(S*S)) :=
        le_congr (.eqRefl _) (by dsimp only [C,scaleDenominator]; ipra_ring) (mul_le_mul_left (num 64) hh)
      have cross' : Γ ⊢[PRAAx] le (num 32*C*(S*S)) (num 128*(C*S)*x) :=
        le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_left (num 32) cross)
      have pay : Γ ⊢[PRAAx] le (num 64*(x*x+d*d)+num 16*C*(S*S)) (num 128*(C*S)*x) := by
        have small : Γ ⊢[PRAAx] le (num 64*(x*x+d*d)+num 16*C*(S*S)+num 8*C*(S*S))
            (num 64*(x*x+d*d)+num 32*C*(S*S)) :=
          le_of_eq_add (d := num 8*C*(S*S)) (by ipra_ring)
        apply le_of_add_le_add_right (c := num 8*C*(S*S))
        exact le_trans small (le_congr (.eqRefl _) (add_comm _ _) (add_le_add₂ hh' cross'))
      have eq : Γ ⊢[PRAAx] num 64*(g*g)+num 128*(C*S)*x ≐ num 64*(C*C)*(S*S)+num 64*(x*x) :=
        (by ipra_ring : Γ ⊢[PRAAx] num 64*(g*g)+num 128*(C*S)*x ≐ num 64*(g*g+two*(C*S)*x)).eqTrans
          ((congrMul (.eqRefl _) expr).eqTrans (by ipra_ring))
      exact le_of_add_le_add_right (c := num 64*(x*x))
        (le_congr (by ipra_ring) eq (add_le_add_left (num 64*(g*g)) pay))
    have lo' := le_trans lo (le_add_right (num 64*(C*C)*(S*S)) (S*S))
    apply le_of_add_le_add_right (c := num 16*C*(S*S))
    have eq : Γ ⊢[PRAAx] num 64*(C*C)*(S*S)+S*S ≐ m*m*(S*S)+num 16*C*(S*S) :=
      (by ipra_ring : Γ ⊢[PRAAx] num 64*(C*C)*(S*S)+S*S ≐ (num 64*(C*C)+one)*(S*S)).eqTrans
        ((congrMul rhs.eqSymm (.eqRefl _)).eqTrans (by ipra_ring))
    exact le_congr (.eqRefl _) eq lo'
  have clear : Γ ⊢[PRAAx] le ((num 8*C)*(num 8*C)*normSq (chartNumerator H x S a b))
      (m*m*((C*S)*(C*S))) :=
    le_congr (by ipra_ring) (by ipra_ring)
      (mul_le_mul_left (C*C) (le_congr (congrMul (.eqRefl _) (chart_norm H x S a b)).eqSymm (.eqRefl _) needed))
  exact GaussianRationalMetric.bounded_of_cleared _ _ _ _ _ hCS h8
    (ofGaussian_represents _ _ hCS) clear

theorem complement (H x S a b : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hx : Γ ⊢[PRAAx] le x (two*S)) :
    Γ ⊢[PRAAx] qsub qone (chart H x S a b) ≐ qmul (ofGaussian oneCode (scaleDenominator H)) (point x S a b) := by
  let C := scaleDenominator H
  let D := C*S
  let g := monus D x
  let X := code (ZT.ofNat x) (⟨a,b⟩ : ZT n)
  let Y := chartNumerator H x S a b
  have hc : Γ ⊢[PRAAx] le one C := le_trans Common.one_le_two (scale_lower H)
  have hd : Γ ⊢[PRAAx] le one D := positive_product _ _ hc hS
  have hxD : Γ ⊢[PRAAx] le x D := le_trans hx (mul_le_mul_right S (scale_lower H))
  have left := qsub_represents _ _ (scale D oneCode) Y D hd (qone_represents_scaled D)
    (ofGaussian_represents Y D hd)
  have right := qmul_represents _ _ oneCode X C S hc hS
    (ofGaussian_represents oneCode C hc) (ofGaussian_represents X S hS)
  have same : Γ ⊢[PRAAx] equal (GaussianRootAlgebra.sub (scale D oneCode) Y)
      (ComplexLogarithmRemainder.mul oneCode X) := by
    apply equal_of_values
    · rw [re_sub,re_scale,re_mul,re_one,im_one]
      dsimp only [Y,X,chartNumerator]
      rw [eval_re_code,eval_re_code,ZT.toZ_ofNat,ZT.toZ_ofNat]
      have q := natEq (eq_add_of_le hxD)
      ipra_simps
      linear_combination q
    · rw [im_sub,im_scale,im_mul,re_one,im_one]
      dsimp only [Y,X,chartNumerator]
      rw [eval_im_code,eval_im_code]
      simp only [ZT.toZ]
      ring
  exact canonical_unique _ _ _ D (qsub_canonical _ _) (qmul_canonical _ _) hd
    (represents_congr (.eqRefl _) same (.eqRefl _) left) right

/-- A specific finite polynomial approximation to the exterior pole,
namely λ⁻¹ times the first N powers of the disk coordinate. -/
def derivativeSample (H x S a b N : PTm n) : PTm n :=
  qmul (ofGaussian oneCode (scaleDenominator H)) (geometricSum (chart H x S a b) N)

theorem derivative_identity (H x S a b N : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hx : Γ ⊢[PRAAx] le x (two*S)) :
    Γ ⊢[PRAAx] qmul (point x S a b) (derivativeSample H x S a b N) ≐
      qsub qone (power (chart H x S a b) N) := by
  let u := point x S a b
  let l := ofGaussian oneCode (scaleDenominator H)
  let w := chart H x S a b
  let V := geometricSum w N
  exact (qmul_associative u l V).eqSymm.eqTrans
    ((qmul_congr ((qmul_commutative u l).eqTrans (complement H x S a b hS hx).eqSymm) (.eqRefl _)).eqTrans
      (GaussianRationalFiniteGeometric.finite w N))

private theorem contraction_succ (H : PTm n) :
    Γ ⊢[PRAAx] contractionNumerator H+one ≐ num 8*scaleDenominator H := by
  have h : Γ ⊢[PRAAx] le one (num 8*scaleDenominator H) :=
    positive_product _ _ (Common.one_le_succ (num 7)) (le_trans Common.one_le_two (scale_lower H))
  exact (add_comm _ _).eqTrans (eq_add_of_le h).eqSymm

/-- The derivative polynomial approaches the bare pole at zero
uniformly on the original rectangle with an explicit rational rate. -/
theorem exterior_pole_error (H x S a b N : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hx : Γ ⊢[PRAAx] le x (two*S))
    (hl : Γ ⊢[PRAAx] le S (num 4*x)) (ht : Γ ⊢[PRAAx] le (ad b a) (H*S)) :
    Γ ⊢[PRAAx] distanceBounded (reciprocal (point x S a b)) (derivativeSample H x S a b N)
      (num 4*contractionNumerator H) (contractionNumerator H+N) := by
  let u := point x S a b
  let v := reciprocal u
  let w := chart H x S a b
  let d := derivativeSample H x S a b N
  let t := power w N
  let B := contractionNumerator H
  have h4 : Γ ⊢[PRAAx] le one (num 4) := Common.one_le_succ (num 3)
  have hu : Γ ⊢[PRAAx] lower u one (num 4) := RetainedRealKernelPrecision.point_real_lower x S a b one (num 4)
    hS h4 (le_congr (one_mul _).eqSymm (.eqRefl _) hl)
  have vp := inverse_bound u one (num 4) (le_refl _) h4 hu
  have hB : Γ ⊢[PRAAx] le one B :=
    Common.one_le_monus_of_lt one (num 8*scaleDenominator H)
      (le_trans (by ipra_le 14) (mul_le_mul_left (num 8) (scale_lower H)))
  have step : Γ ⊢[PRAAx] bounded w B (B+one) :=
    GaussianRationalReciprocal.bound_congr (.eqRefl _) (.eqRefl _) (contraction_succ H).eqSymm
      (chart_contracts H x S a b hS hx hl ht)
  have pow := GaussianRationalGeometricPowerTail.power_tail w B one N hB step
  have denom := le_trans hB (le_add_right B N)
  have pd : Γ ⊢[PRAAx] bounded t B (B+N) :=
    GaussianRationalReciprocal.bound_congr (.eqRefl _) (.eqRefl _)
      (congrAdd (.eqRefl B) (Common.mul_one_right N)) pow
  have tail := GaussianRationalReciprocal.bounded_product_one_left denom vp pd
  have identity := derivative_identity H x S a b N hS hx
  have invert := reciprocal_identity u (norm_positive _ _ _ (le_refl _) h4 hu)
  have dv : Γ ⊢[PRAAx] qmul v (qsub qone t) ≐ d :=
    (qmul_congr (.eqRefl v) identity.eqSymm).eqTrans
      ((qmul_associative v u d).eqSymm.eqTrans
        ((qmul_congr ((qmul_commutative v u).eqTrans invert) (.eqRefl d)).eqTrans
          ((qmul_commutative qone d).eqTrans (qmul_one_right d (qmul_canonical _ _)))))
  have residual : Γ ⊢[PRAAx] qsub qone (qsub qone t) ≐ t :=
    (qsub_congr (GaussianRationalLinearProduct.add_sub_right t qone GaussianRationalSyntheticDivision.qone_canonical).eqSymm
      (.eqRefl _)).eqTrans (qsub_add_cancel t _ (power_canonical w N))
  have e : Γ ⊢[PRAAx] qsub v d ≐ qmul v t :=
    (qsub_congr (qmul_one_right v (GaussianRationalReciprocal.reciprocal_canonical u)).eqSymm dv.eqSymm).eqTrans
      ((GaussianRationalRoundedPower.multiplication_difference v qone (qsub qone t)).eqTrans
        (qmul_congr (.eqRefl v) residual))
  exact GaussianRationalReciprocal.bound_congr e.eqSymm (.eqRefl _) (.eqRefl _) tail

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedExteriorPoleDisk
