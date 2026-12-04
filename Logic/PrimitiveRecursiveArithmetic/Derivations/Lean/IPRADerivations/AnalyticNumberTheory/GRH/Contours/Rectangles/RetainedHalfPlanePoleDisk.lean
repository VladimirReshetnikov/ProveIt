import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedExteriorPoleDisk

/-! # A uniform rational disk for a translated pole in a strict half-plane -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHalfPlanePoleDisk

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
open GaussianRationalSyntheticDivision (qmul_congr qsub_congr qone_canonical)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianReciprocalHorner (qmul_associative qmul_one_right qsub_add_cancel)
open GaussianRationalLowerBounds (lower inverse_bound norm_positive)
open RetainedHorizontalContourGeometry (point)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

def scaleDenominator (H Q : PTm n) : PTm n := two*Q*((H+one)*(H+one))

def contractionDenominator (H Q : PTm n) : PTm n := two*Q*scaleDenominator H Q

def contractionNumerator (H Q : PTm n) : PTm n := monus (contractionDenominator H Q) one

def inverseScale (H Q : PTm n) : PTm n := ofGaussian oneCode (scaleDenominator H Q)

private def chartNumerator (C x S a b : PTm n) : PTm n :=
  code (ZT.ofNat (monus (C*S) x)) (⟨b,a⟩ : ZT n)

def chart (H Q x S a b : PTm n) : PTm n :=
  let C := scaleDenominator H Q
  ofGaussian (chartNumerator C x S a b) (C*S)

ipra_subst scaleDenominator
ipra_subst contractionDenominator
ipra_subst contractionNumerator
ipra_subst inverseScale
ipra_subst chartNumerator [ComplexLogarithmRemainder.subst_code,ZT.subst,ZT.ofNat]
ipra_subst chart

theorem scale_positive (H Q : PTm n) (hQ : Γ ⊢[PRAAx] le one Q) :
    Γ ⊢[PRAAx] le one (scaleDenominator H Q) :=
  positive_product _ _ (positive_product _ _ Common.one_le_two hQ)
    (positive_product _ _ (le_add_left one H) (le_add_left one H))

theorem scale_covers (H Q : PTm n) (hQ : Γ ⊢[PRAAx] le one Q) :
    Γ ⊢[PRAAx] le H (scaleDenominator H Q) := by
  have h : Γ ⊢[PRAAx] le H ((H+one)*(H+one)) := by ipra_le 𝔞 H^2+𝔞 H+1
  exact le_trans h (le_congr (one_mul _) (.eqRefl _)
    (mul_le_mul_right _ (positive_product _ _ Common.one_le_two hQ)))

theorem contraction_den_positive (H Q : PTm n) (hQ : Γ ⊢[PRAAx] le one Q) :
    Γ ⊢[PRAAx] le two (contractionDenominator H Q) := by
  have h := positive_product _ _ hQ (scale_positive H Q hQ)
  exact le_congr (Common.mul_one_right two) (mul_assoc _ _ _).eqSymm (mul_le_mul_left two h)

theorem contraction_succ (H Q : PTm n) (hQ : Γ ⊢[PRAAx] le one Q) :
    Γ ⊢[PRAAx] contractionNumerator H Q+one ≐ contractionDenominator H Q :=
  (add_comm _ _).eqTrans (eq_add_of_le (le_trans Common.one_le_two (contraction_den_positive H Q hQ))).eqSymm

theorem contraction_num_positive (H Q : PTm n) (hQ : Γ ⊢[PRAAx] le one Q) :
    Γ ⊢[PRAAx] le one (contractionNumerator H Q) :=
  Common.one_le_monus_of_lt one _ (contraction_den_positive H Q hQ)

private theorem chart_norm (C x S a b : PTm n) :
    Γ ⊢[PRAAx] normSq (chartNumerator C x S a b) ≐
      monus (C*S) x*monus (C*S) x+ad b a*ad b a := by
  have e := sq_nat (Γ := Γ) (⟨b,a⟩ : ZT n)
  rw [ZT.toZ_sq] at e
  apply deriveNat
  dsimp only [chartNumerator]
  rw [normSq_code,e,ZT.toZ_ofNat]
  ipra_simps
  ring

private theorem clearance_squared (H Q x S t : PTm n) (hQ : Γ ⊢[PRAAx] le one Q)
    (hx : Γ ⊢[PRAAx] le x (H*S)) (ht : Γ ⊢[PRAAx] le t (H*S))
    (hl : Γ ⊢[PRAAx] le S (Q*x)) :
    let C := scaleDenominator H Q
    let g := monus (C*S) x
    Γ ⊢[PRAAx] le (Q*(g*g+t*t)+C*(S*S)) (Q*((C*S)*(C*S))) := by
  let C := scaleDenominator H Q
  let g := monus (C*S) x
  have hxC := le_trans hx (mul_le_mul_right S (scale_covers H Q hQ))
  have e : Γ ⊢[PRAAx] x+g ≐ C*S := (eq_add_of_le hxC).eqSymm
  have eq : Γ ⊢[PRAAx] g*g+two*(C*S)*x ≐ (C*S)*(C*S)+x*x := by
    have p := natEq e
    simp only [IPRA.Q.mk_add,IPRA.Q.mk_mul,map_add,map_mul] at p
    ipra_lc (𝔞 g+𝔞 C*𝔞 S-𝔞 x)*p
  have sq := add_le_add₂ (Common.mul_le_mul hx hx) (Common.mul_le_mul ht ht)
  have cap : Γ ⊢[PRAAx] le (Q*(x*x+t*t)) (C*(S*S)) := by
    have more : Γ ⊢[PRAAx] le ((H*S)*(H*S)+(H*S)*(H*S)) (two*((H+one)*(H+one))*(S*S)) := by
      ipra_le (4*𝔞 H+2)*𝔞 S^2
    exact le_congr (.eqRefl _) (by unfold C scaleDenominator; ipra_ring)
      (mul_le_mul_left Q (le_trans sq more))
  have cross : Γ ⊢[PRAAx] le (two*C*(S*S)) (two*Q*(C*S)*x) :=
    le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_left (two*C*S) hl)
  have pay : Γ ⊢[PRAAx] le (Q*(x*x+t*t)+C*(S*S)) (two*Q*(C*S)*x) :=
    le_trans (le_congr (.eqRefl _) (by ipra_ring) (add_le_add_right (C*(S*S)) cap)) cross
  have neq : Γ ⊢[PRAAx] Q*(g*g)+two*Q*(C*S)*x ≐ Q*((C*S)*(C*S))+Q*(x*x) :=
    (by ipra_ring : Γ ⊢[PRAAx] Q*(g*g)+two*Q*(C*S)*x ≐ Q*(g*g+two*(C*S)*x)).eqTrans
      ((congrMul (.eqRefl Q) eq).eqTrans (by ipra_ring))
  exact le_of_add_le_add_right (c := Q*(x*x))
    (le_congr (by ipra_ring) neq (add_le_add_left (Q*(g*g)) pay))

/-- All points of a strict positive-real box belong to one rational
disk, with a contraction independent of the mesh denominator. -/
theorem chart_contracts (H Q x S a b : PTm n)
    (hQ : Γ ⊢[PRAAx] le one Q) (hS : Γ ⊢[PRAAx] le one S)
    (hx : Γ ⊢[PRAAx] le x (H*S)) (ht : Γ ⊢[PRAAx] le (ad b a) (H*S))
    (hl : Γ ⊢[PRAAx] le S (Q*x)) :
    Γ ⊢[PRAAx] bounded (chart H Q x S a b) (contractionNumerator H Q) (contractionDenominator H Q) := by
  let C := scaleDenominator H Q
  let M := contractionDenominator H Q
  let B := contractionNumerator H Q
  let P := (C*S)*(C*S)
  let N := normSq (chartNumerator C x S a b)
  have hC := scale_positive H Q hQ
  have hCS := positive_product _ _ hC hS
  have hM := le_trans Common.one_le_two (contraction_den_positive H Q hQ)
  have bound : Γ ⊢[PRAAx] le (Q*N+C*(S*S)) (Q*P) := by
    have b₀ := clearance_squared H Q x S (ad b a) hQ hx ht hl
    exact le_congr (congrAdd (congrMul (.eqRefl _) (chart_norm C x S a b).eqSymm) (.eqRefl _)) (.eqRefl _) b₀
  have paid : Γ ⊢[PRAAx] le (M*M*N+two*M*P) (M*M*P) :=
    le_congr (by unfold M contractionDenominator P; ipra_ring) (by unfold M contractionDenominator; ipra_ring)
      (mul_le_mul_left (num 4*Q*(C*C)) bound)
  have bb : Γ ⊢[PRAAx] B*B+two*M ≐ M*M+one := by
    have e := natEq (contraction_succ H Q hQ)
    change 𝔞 (B+one) = 𝔞 M at e
    simp only [IPRA.Q.mk_add,map_add,IPRA.Q.mk_one,map_one] at e
    ipra_lc (𝔞 B+𝔞 M-1)*e
  have grow := le_trans paid (le_add_right (M*M*P) P)
  have rhs : Γ ⊢[PRAAx] M*M*P+P ≐ B*B*P+two*M*P :=
    (by ipra_ring : Γ ⊢[PRAAx] M*M*P+P ≐ (M*M+one)*P).eqTrans
      ((congrMul bb.eqSymm (.eqRefl _)).eqTrans (by ipra_ring))
  have finish := le_of_add_le_add_right (c := two*M*P) (le_congr (.eqRefl _) rhs grow)
  exact GaussianRationalMetric.bounded_of_cleared _ _ _ _ _ hCS hM
    (ofGaussian_represents _ _ hCS) finish

theorem chart_complement (H Q x S a b : PTm n)
    (hQ : Γ ⊢[PRAAx] le one Q) (hS : Γ ⊢[PRAAx] le one S) (hx : Γ ⊢[PRAAx] le x (H*S)) :
    Γ ⊢[PRAAx] qsub qone (chart H Q x S a b) ≐ qmul (inverseScale H Q) (point x S a b) := by
  let C := scaleDenominator H Q
  let D := C*S
  let g := monus D x
  let X := code (ZT.ofNat x) (⟨a,b⟩ : ZT n)
  let Y := chartNumerator C x S a b
  have hC := scale_positive H Q hQ
  have hD := positive_product _ _ hC hS
  have hle := le_trans hx (mul_le_mul_right S (scale_covers H Q hQ))
  have v := qsub_represents qone (chart H Q x S a b) (scale D oneCode) Y D hD
    (qone_represents_scaled D) (ofGaussian_represents Y D hD)
  have u := qmul_represents (inverseScale H Q) (point x S a b) oneCode X C S hC hS
    (ofGaussian_represents oneCode C hC) (ofGaussian_represents X S hS)
  have e : Γ ⊢[PRAAx] equal (GaussianRootAlgebra.sub (scale D oneCode) Y)
      (ComplexLogarithmRemainder.mul oneCode X) := by
    apply equal_of_values
    · rw [re_sub,re_scale,re_mul,re_one,im_one]
      dsimp only [X,Y,chartNumerator]
      rw [eval_re_code,eval_re_code,ZT.toZ_ofNat,ZT.toZ_ofNat]
      have q := natEq (eq_add_of_le hle)
      change 𝔞 D = 𝔞 (x+g) at q
      ipra_simps
      linear_combination q
    · rw [im_sub,im_scale,im_mul,re_one,im_one]
      dsimp only [X,Y,chartNumerator]
      rw [eval_im_code,eval_im_code]
      simp only [ZT.toZ]
      ring
  exact canonical_unique _ _ _ D (qsub_canonical _ _) (qmul_canonical _ _) hD
    (represents_congr (.eqRefl _) e (.eqRefl _) v) u

theorem chart_value (H Q x S a b : PTm n)
    (hQ : Γ ⊢[PRAAx] le one Q) (hS : Γ ⊢[PRAAx] le one S) (hx : Γ ⊢[PRAAx] le x (H*S)) :
    Γ ⊢[PRAAx] qsub qone (qmul (inverseScale H Q) (point x S a b)) ≐ chart H Q x S a b := by
  let w := chart H Q x S a b
  have hD := positive_product _ _ (scale_positive H Q hQ) hS
  exact (qsub_congr (.eqRefl _) (chart_complement H Q x S a b hQ hS hx).eqSymm).eqTrans
    ((qsub_congr (GaussianRationalLinearProduct.add_sub_right w qone qone_canonical).eqSymm (.eqRefl _)).eqTrans
      (qsub_add_cancel w _ (ofGaussian_canonical _ _ hD)))

def derivativeSample (H Q x S a b N : PTm n) : PTm n :=
  qmul (inverseScale H Q) (geometricSum (chart H Q x S a b) N)

theorem derivative_identity (H Q x S a b N : PTm n)
    (hQ : Γ ⊢[PRAAx] le one Q) (hS : Γ ⊢[PRAAx] le one S)
    (hx : Γ ⊢[PRAAx] le x (H*S)) :
    Γ ⊢[PRAAx] qmul (point x S a b) (derivativeSample H Q x S a b N) ≐
      qsub qone (power (chart H Q x S a b) N) := by
  let u := point x S a b
  let l := inverseScale H Q
  let w := chart H Q x S a b
  let V := geometricSum w N
  exact (qmul_associative u l V).eqSymm.eqTrans
    ((qmul_congr ((qmul_commutative u l).eqTrans (chart_complement H Q x S a b hQ hS hx).eqSymm) (.eqRefl _)).eqTrans
      (GaussianRationalFiniteGeometric.finite w N))

/-- Uniform finite inverse error at the literal translated point. -/
theorem pole_error (H Q x S a b N : PTm n)
    (hQ : Γ ⊢[PRAAx] le one Q) (hS : Γ ⊢[PRAAx] le one S)
    (hx : Γ ⊢[PRAAx] le x (H*S)) (ht : Γ ⊢[PRAAx] le (ad b a) (H*S))
    (hl : Γ ⊢[PRAAx] le S (Q*x)) :
    let B := contractionNumerator H Q
    Γ ⊢[PRAAx] distanceBounded (reciprocal (point x S a b)) (derivativeSample H Q x S a b N) (Q*B) (B+N) := by
  let B := contractionNumerator H Q
  let u := point x S a b
  let v := reciprocal u
  let w := chart H Q x S a b
  let d := derivativeSample H Q x S a b N
  let t := power w N
  have hu : Γ ⊢[PRAAx] lower u one Q := RetainedRealKernelPrecision.point_real_lower x S a b one Q
    hS hQ (le_congr (one_mul _).eqSymm (.eqRefl _) hl)
  have vp := inverse_bound u one Q (le_refl _) hQ hu
  have hB := contraction_num_positive H Q hQ
  have step : Γ ⊢[PRAAx] bounded w B (B+one) :=
    GaussianRationalReciprocal.bound_congr (.eqRefl _) (.eqRefl _) (contraction_succ H Q hQ).eqSymm
      (chart_contracts H Q x S a b hQ hS hx ht hl)
  have pow := GaussianRationalGeometricPowerTail.power_tail w B one N hB step
  have denom := le_trans hB (le_add_right B N)
  have pd : Γ ⊢[PRAAx] bounded t B (B+N) :=
    GaussianRationalReciprocal.bound_congr (.eqRefl _) (.eqRefl _)
      (congrAdd (.eqRefl B) (Common.mul_one_right N)) pow
  have tail := GaussianRationalReciprocal.bounded_product_one_left denom vp pd
  have identity := derivative_identity H Q x S a b N hQ hS hx
  have invert := reciprocal_identity u (norm_positive _ _ _ (le_refl _) hQ hu)
  have dv : Γ ⊢[PRAAx] qmul v (qsub qone t) ≐ d :=
    (qmul_congr (.eqRefl v) identity.eqSymm).eqTrans
      ((qmul_associative v u d).eqSymm.eqTrans
        ((qmul_congr ((qmul_commutative v u).eqTrans invert) (.eqRefl _)).eqTrans
          ((qmul_commutative qone d).eqTrans (qmul_one_right d (qmul_canonical _ _)))))
  have residual : Γ ⊢[PRAAx] qsub qone (qsub qone t) ≐ t :=
    (qsub_congr (GaussianRationalLinearProduct.add_sub_right t qone qone_canonical).eqSymm
      (.eqRefl _)).eqTrans (qsub_add_cancel t _ (power_canonical w N))
  have e : Γ ⊢[PRAAx] qsub v d ≐ qmul v t :=
    (qsub_congr (qmul_one_right v (GaussianRationalReciprocal.reciprocal_canonical u)).eqSymm dv.eqSymm).eqTrans
      ((GaussianRationalRoundedPower.multiplication_difference v qone (qsub qone t)).eqTrans
        (qmul_congr (.eqRefl v) residual))
  exact GaussianRationalReciprocal.bound_congr e.eqSymm (.eqRefl _) (.eqRefl _) tail

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHalfPlanePoleDisk
