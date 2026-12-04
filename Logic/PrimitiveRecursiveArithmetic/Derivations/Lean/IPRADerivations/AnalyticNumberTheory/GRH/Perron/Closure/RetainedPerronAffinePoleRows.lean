import IPRADerivations.AnalyticNumberTheory.GRH.Perron.Closure.RetainedPerronRationalWinding
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Kernel.RetainedRealKernelPrecision
import IPRADerivations.Analysis.Beta.EulerProducts.GaussianEulerBetaProductValue
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianRationalInverseQuadraticAlgebra

/-! Exact affine transport of the horizontal and vertical pole cells
between the closing chart and the physical Perron mesh. -/

set_option autoImplicit false
set_option maxHeartbeats 470000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPerronAffinePoleRows

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qmul qmul_canonical positive_product ofGaussian ofGaussian_canonical
  ofGaussian_represents qmul_represents represents_congr canonical_unique)
open GaussianRationalMetric (qsub qsub_canonical qsub_represents)
open GaussianRationalSyntheticDivision (rescale_to qmul_congr qone)
open GaussianRationalReciprocal (reciprocal reciprocal_canonical)
open GaussianRationalLowerBounds (lower lower_congr lower_to_cleared lower_from_representation product_lower reciprocal_identity_of_lower)
open GaussianRationalNaturalScale (naturalPoint natural_point_represents)
open GaussianRationalPowerAlgebra (qmul_commutative qmul_shuffle)
open GaussianReciprocalHorner (qmul_associative qmul_one_right)
open GaussianRationalInverseQuadraticAlgebra (cancel_nested_product)
open GaussianRootAlgebra (equal_of_values re_mul im_mul re_scale im_scale re_one im_one re_sub im_sub)
open ComplexLogarithmRemainder (code scale oneCode normSq eval_re_code eval_im_code)
open RetainedHorizontalContourGeometry (centered point)
open RetainedRightContourRootSum (contourStep)
open RetainedInteriorWeightedPole (horizontalStep weightedPole)
open RetainedPerronRationalWinding (chartDilation chartDenominator chartLeft chartPole chartPoleNumerator
  chart_mesh_factorization chart_pole_affine_index)
open RetainedPerronWindingGeometry (closingScale)
open QuarticTaylorCoefficientProgram (anchor)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Moving a positive factor from a denominator into the value is an
exact normalized rational identity for any Gaussian numerator. -/
theorem cancel_chart_dilation (a D K : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (hK : Γ ⊢[PRAAx] le one K) :
    Γ ⊢[PRAAx] qmul (naturalPoint K) (ofGaussian a (K*D)) ≐ ofGaussian a D := by
  let c := scale K oneCode
  let b := scale K a
  have hKD := positive_product _ _ hK hD
  have source := qmul_represents (naturalPoint K) (ofGaussian a (K*D)) c a one (K*D)
    (le_refl _) hKD (natural_point_represents K) (ofGaussian_represents a (K*D) hKD)
  have target := rescale_to (ofGaussian a D) a D K (K*D) (ofGaussian_represents a D hD) (mul_comm _ _)
  have eq : Γ ⊢[PRAAx] GaussianRootAlgebra.equal (ComplexLogarithmRemainder.mul c a) b := by
    apply equal_of_values <;>
      simp only [b,c,re_mul,im_mul,re_scale,im_scale,re_one,im_one] <;> ring
  exact canonical_unique _ _ b (K*D) (qmul_canonical _ _) (ofGaussian_canonical _ _ hD) hKD
    (represents_congr (.eqRefl _) eq (one_mul _) source) target

/-- The affine dilation cancels between the oriented differential and
the reciprocal pole distance. -/
theorem affine_weighted_difference (stepZ stepW dZ dW c K B D : PTm n)
    (hk : Γ ⊢[PRAAx] le one K) (hB : Γ ⊢[PRAAx] le one B) (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] lower dW B D)
    (ds : Γ ⊢[PRAAx] dZ ≐ qmul (naturalPoint K) dW)
    (ss : Γ ⊢[PRAAx] stepZ ≐ qmul (naturalPoint K) stepW) :
    Γ ⊢[PRAAx] qmul (qmul stepZ c) (reciprocal dZ) ≐ qmul (qmul stepW c) (reciprocal dW) := by
  let m := naturalPoint K
  let u := reciprocal dZ
  let v := reciprocal dW
  have hz : Γ ⊢[PRAAx] lower dZ (K*B) D := lower_congr ds.eqSymm (.eqRefl _) (one_mul D)
    (product_lower m dW K one B D (le_refl one) hD (GaussianEulerBetaProductValue.natural_point_lower K) h)
  have iz := reciprocal_identity_of_lower dZ (K*B) D (positive_product _ _ hk hB) hD hz
  have iw := reciprocal_identity_of_lower dW B D hB hD h
  have scaledInv : Γ ⊢[PRAAx] qmul dW (qmul m u) ≐ qone :=
    (qmul_associative _ _ _).eqSymm.eqTrans
      ((qmul_congr ((qmul_commutative dW m).eqTrans ds.eqSymm) (.eqRefl u)).eqTrans iz)
  have eq : Γ ⊢[PRAAx] qmul m u ≐ v :=
    (qmul_one_right _ (qmul_canonical _ _)).eqSymm.eqTrans
      ((qmul_congr (.eqRefl _) iw.eqSymm).eqTrans (cancel_nested_product _ dW v (reciprocal_canonical _)
        ((qmul_commutative _ _).eqTrans scaledInv)))
  exact (qmul_congr (qmul_congr ss (.eqRefl c)) (.eqRefl u)).eqTrans
    ((qmul_associative (qmul m stepW) c u).eqTrans
      ((qmul_congr (.eqRefl _) (qmul_commutative c u)).eqTrans
        ((qmul_shuffle m stepW u c).eqTrans ((qmul_commutative _ _).eqTrans (qmul_congr (.eqRefl _) eq)))))

/-- The same numerator encodes the displacement from the prescribed
pole in both the physical mesh and the chart mesh. -/
def poleDisplacementNumerator (M S₀ U A x j : PTm n) (left atZero : Bool) : PTm n :=
  code (⟨x,A*chartPoleNumerator M S₀ left atZero⟩ : ZT n) (⟨j,A*U⟩ : ZT n)

theorem chart_query_displacement (J M S₀ U A x j : PTm n) (left atZero : Bool)
    (hS : Γ ⊢[PRAAx] le one (chartDenominator M S₀ left)) (hA : Γ ⊢[PRAAx] le one A) :
    let Q := A*chartDenominator M S₀ left
    let G := poleDisplacementNumerator M S₀ U A x j left atZero
    Γ ⊢[PRAAx] qsub (centered J x Q j (A*U)) (chartPole J M S₀ U left atZero) ≐ ofGaussian G Q := by
  let S := chartDenominator M S₀ left
  let Q := A*S
  let X := chartPoleNumerator M S₀ left atZero
  let G := poleDisplacementNumerator M S₀ U A x j left atZero
  let a := code (⟨x,Q*anchor J⟩ : ZT n) (⟨j,A*U⟩ : ZT n)
  let b := code (⟨X,S*anchor J⟩ : ZT n) (⟨U,U⟩ : ZT n)
  let r := chartPole J M S₀ U left atZero
  have hQ := positive_product _ _ hA hS
  have target := ofGaussian_represents G Q hQ
  have nr := rescale_to r b S A Q (ofGaussian_represents b S hS) (mul_comm _ _)
  have source := qsub_represents (centered J x Q j (A*U)) r a (scale A b) Q hQ
    (ofGaussian_represents a Q hQ) nr
  have eq : Γ ⊢[PRAAx] GaussianRootAlgebra.equal (GaussianRootAlgebra.sub a (scale A b)) G := by
    apply equal_of_values
    · dsimp only [a,b,G,Q,poleDisplacementNumerator]
      simp only [re_sub,re_scale,eval_re_code]
      simp only [ZT.toZ]
      ipra_simps
      ring
    · dsimp only [a,b,G,poleDisplacementNumerator]
      simp only [im_sub,im_scale,eval_im_code]
      simp only [ZT.toZ]
      ipra_simps
      ring
  exact canonical_unique _ _ G Q (qsub_canonical _ _) (ofGaussian_canonical _ _ hQ) hQ
    (represents_congr (.eqRefl _) eq (.eqRefl _) source) target

private theorem affine_pole_row (I J M S₀ U A x j c B D : PTm n) (left atZero : Bool)
    (hS₀ : Γ ⊢[PRAAx] le one S₀) (hK : Γ ⊢[PRAAx] le one (chartDilation M left))
    (hA : Γ ⊢[PRAAx] le one A) (hB : Γ ⊢[PRAAx] le one B) (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] lower (ofGaussian (poleDisplacementNumerator M S₀ U A x j left atZero)
      (A*chartDenominator M S₀ left)) B D) :
    let Q := A*chartDenominator M S₀ left
    let P := A*S₀
    let G := poleDisplacementNumerator M S₀ U A x j left atZero
    Γ ⊢[PRAAx] weightedPole (ofGaussian I Q) c (chartPole J M S₀ U left atZero)
      (centered J x Q j (A*U)) ≐
      qmul (qmul (ofGaussian I P) c) (reciprocal (ofGaussian G P)) := by
  let K := chartDilation M left
  let Q := A*chartDenominator M S₀ left
  let P := A*S₀
  let G := poleDisplacementNumerator M S₀ U A x j left atZero
  have hS : Γ ⊢[PRAAx] le one (chartDenominator M S₀ left) := positive_product _ _ hS₀ hK
  have hP := positive_product _ _ hA hS₀
  have q := chart_mesh_factorization (Γ := Γ) M S₀ A left
  have scale (a : PTm n) : Γ ⊢[PRAAx] ofGaussian a P ≐ qmul (naturalPoint K) (ofGaussian a Q) := by
    have e : Γ ⊢[PRAAx] ofGaussian a (K*P) ≐ ofGaussian a Q := by
      ipra_congr (ofGaussian (var 0) (var 1) : PTm 2) with [.eqRefl a,q.eqSymm]
    exact (cancel_chart_dilation a P K hP hK).eqSymm.eqTrans (qmul_congr (.eqRefl _) e)
  have diff := chart_query_displacement J M S₀ U A x j left atZero hS hA
  change Γ ⊢[PRAAx] qmul (qmul (ofGaussian I Q) c)
    (reciprocal (qsub (centered J x Q j (A*U)) (chartPole J M S₀ U left atZero))) ≐ _
  have invEq : Γ ⊢[PRAAx] reciprocal (qsub (centered J x Q j (A*U)) (chartPole J M S₀ U left atZero)) ≐
      reciprocal (ofGaussian G Q) := by ipra_congr (reciprocal (var 0) : PTm 1) with [diff]
  exact (qmul_congr (.eqRefl _) invEq).eqTrans
    (affine_weighted_difference _ _ _ _ c K B D hK hB hD h (scale G) (scale I)).eqSymm

/-- Exact vertical pole-cell transport back to the selected physical mesh. -/
theorem affine_vertical_pole_row (J M S₀ U A x j c B D : PTm n) (left atZero : Bool)
    (hS₀ : Γ ⊢[PRAAx] le one S₀) (hK : Γ ⊢[PRAAx] le one (chartDilation M left))
    (hA : Γ ⊢[PRAAx] le one A) (hB : Γ ⊢[PRAAx] le one B) (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] lower (ofGaussian (poleDisplacementNumerator M S₀ U A x j left atZero)
      (A*chartDenominator M S₀ left)) B D) :
    let Q := A*chartDenominator M S₀ left
    let P := A*S₀
    let G := poleDisplacementNumerator M S₀ U A x j left atZero
    Γ ⊢[PRAAx] weightedPole (contourStep Q) c (chartPole J M S₀ U left atZero)
      (centered J x Q j (A*U)) ≐ qmul (qmul (contourStep P) c) (reciprocal (ofGaussian G P)) :=
  affine_pole_row (ComplexPhase.numerator one zero) J M S₀ U A x j c B D left atZero hS₀ hK hA hB hD h

/-- Exact horizontal pole-cell transport back to the selected physical mesh. -/
theorem affine_horizontal_pole_row (J M S₀ U A x j c B D : PTm n) (left atZero : Bool)
    (hS₀ : Γ ⊢[PRAAx] le one S₀) (hK : Γ ⊢[PRAAx] le one (chartDilation M left))
    (hA : Γ ⊢[PRAAx] le one A) (hB : Γ ⊢[PRAAx] le one B) (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] lower (ofGaussian (poleDisplacementNumerator M S₀ U A x j left atZero)
      (A*chartDenominator M S₀ left)) B D) :
    let Q := A*chartDenominator M S₀ left
    let P := A*S₀
    let G := poleDisplacementNumerator M S₀ U A x j left atZero
    Γ ⊢[PRAAx] weightedPole (horizontalStep Q) c (chartPole J M S₀ U left atZero)
      (centered J x Q j (A*U)) ≐ qmul (qmul (horizontalStep P) c) (reciprocal (ofGaussian G P)) :=
  affine_pole_row (code (ZT.ofNat one) (⟨zero,zero⟩ : ZT n)) J M S₀ U A x j c B D left atZero hS₀ hK hA hB hD h

/-- The original Perron line is the right edge of the left closure and
the left edge of the right closure. This is its actual refined numerator. -/
def perronEdgeNumerator (M S₀ A : PTm n) (left : Bool) : PTm n :=
  A*(if left then two*chartDenominator M S₀ true else chartLeft M S₀)

private theorem perron_edge_pole_offset (M S₀ A : PTm n) (left atZero : Bool)
    (hM : Γ ⊢[PRAAx] le two M) :
    Γ ⊢[PRAAx] perronEdgeNumerator M S₀ A left ≐
      A*chartPoleNumerator M S₀ left atZero+(if atZero then two else num 3)*(A*S₀) := by
  cases left
  · cases atZero
    · change Γ ⊢[PRAAx] A*(S₀*(M+two)) ≐ A*(S₀*pred M)+num 3*(A*S₀)
      have e := natEq (Common.pos_of_two_le hM)
      apply deriveNat
      ipra_simps
      linear_combination (Groth.ι (Q.mk Γ A))*(Groth.ι (Q.mk Γ S₀))*e
    · change Γ ⊢[PRAAx] A*(S₀*(M+two)) ≐ A*(S₀*M)+two*(A*S₀)
      ipra_ring
  · cases atZero
    · have e := natEq (chart_pole_affine_index (Γ := Γ) M S₀ true false hM)
      change Γ ⊢[PRAAx] A*(two*chartDenominator M S₀ true) ≐
        A*chartPoleNumerator M S₀ true false+num 3*(A*S₀)
      change Groth.ι (Q.mk Γ (chartPoleNumerator M S₀ true false+S₀*(two+one))) =
        Groth.ι (Q.mk Γ (two*chartDenominator M S₀ true)) at e
      apply deriveNat
      ipra_simps
      linear_combination -(Groth.ι (Q.mk Γ A))*e
    · have e := natEq (chart_pole_affine_index (Γ := Γ) M S₀ true true hM)
      change Γ ⊢[PRAAx] A*(two*chartDenominator M S₀ true) ≐
        A*chartPoleNumerator M S₀ true true+two*(A*S₀)
      change Groth.ι (Q.mk Γ (chartPoleNumerator M S₀ true true+S₀*(two+zero))) =
        Groth.ι (Q.mk Γ (two*chartDenominator M S₀ true)) at e
      apply deriveNat
      ipra_simps
      linear_combination -(Groth.ι (Q.mk Γ A))*e

/-- On the original Perron edge, the chart displacement becomes the
physical z or z+1 at the exact original full-mesh ordinate. -/
theorem perron_edge_displacement (M S₀ H U A j : PTm n) (left atZero : Bool)
    (hM : Γ ⊢[PRAAx] le two M) (hS₀ : Γ ⊢[PRAAx] le one S₀) (hA : Γ ⊢[PRAAx] le one A)
    (hU : Γ ⊢[PRAAx] le U (S₀*H)) :
    let P := A*S₀
    let x := perronEdgeNumerator M S₀ A left
    let i := monus (P*H) (A*U)+j
    let v := (if atZero then two else num 3)*P
    Γ ⊢[PRAAx] ofGaussian (poleDisplacementNumerator M S₀ U A x j left atZero) P ≐ point v P i (P*H) := by
  let P := A*S₀
  let x := perronEdgeNumerator M S₀ A left
  let i := monus (P*H) (A*U)+j
  let v := (if atZero then two else num 3)*P
  let G := poleDisplacementNumerator M S₀ U A x j left atZero
  let F := code (ZT.ofNat v) (⟨i,P*H⟩ : ZT n)
  have hP : Γ ⊢[PRAAx] le one P := positive_product _ _ hA hS₀
  have hAU : Γ ⊢[PRAAx] le (A*U) (P*H) :=
    le_congr (.eqRefl _) (by dsimp only [P]; ipra_ring) (mul_le_mul_left A hU)
  have eq : Γ ⊢[PRAAx] GaussianRootAlgebra.equal G F := by
    apply equal_of_values
    · have e : Γ ⊢[PRAAx] x ≐ A*chartPoleNumerator M S₀ left atZero+v :=
        perron_edge_pole_offset M S₀ A left atZero hM
      have re := natEq e
      dsimp only [G,F,poleDisplacementNumerator]
      simp only [eval_re_code,ZT.toZ_ofNat]
      simp only [ZT.toZ] at *
      ipra_simps
      linear_combination re
    · have y := natEq (eq_add_of_le hAU)
      dsimp only [G,F,poleDisplacementNumerator]
      simp only [eval_im_code]
      simp only [ZT.toZ] at *
      dsimp only [i]
      ipra_simps
      linear_combination y
  exact canonical_unique _ _ F P (ofGaussian_canonical _ _ hP) (ofGaussian_canonical _ _ hP) hP
    (represents_congr (.eqRefl _) eq (.eqRefl _) (ofGaussian_represents G P hP)) (ofGaussian_represents F P hP)

/-- On the original vertical Perron edge the prescribed poles are
separated automatically, and affine transport gives their physical cells. -/
theorem perron_edge_pole_row (J M S₀ H U A j c : PTm n) (left atZero : Bool)
    (hM : Γ ⊢[PRAAx] le two M) (hS₀ : Γ ⊢[PRAAx] le one S₀) (hA : Γ ⊢[PRAAx] le one A)
    (hU : Γ ⊢[PRAAx] le U (S₀*H)) :
    let Q := A*chartDenominator M S₀ left
    let P := A*S₀
    let x := perronEdgeNumerator M S₀ A left
    let i := monus (P*H) (A*U)+j
    let v := (if atZero then two else num 3)*P
    Γ ⊢[PRAAx] weightedPole (contourStep Q) c (chartPole J M S₀ U left atZero)
      (centered J x Q j (A*U)) ≐ qmul (qmul (contourStep P) c) (reciprocal (point v P i (P*H))) := by
  let K := chartDilation M left
  let Q := A*chartDenominator M S₀ left
  let P := A*S₀
  let x := perronEdgeNumerator M S₀ A left
  let G := poleDisplacementNumerator M S₀ U A x j left atZero
  let i := monus (P*H) (A*U)+j
  let v := (if atZero then two else num 3)*P
  have hk : Γ ⊢[PRAAx] le one K := by
    have m := le_trans Common.one_le_two hM
    cases left
    · exact m
    · exact le_trans m (le_add_right M two)
  have q : Γ ⊢[PRAAx] Q ≐ K*P := chart_mesh_factorization M S₀ A left
  have hp : Γ ⊢[PRAAx] le one P := positive_product _ _ hA hS₀
  have hq : Γ ⊢[PRAAx] le one Q := le_congr (.eqRefl _) q.eqSymm (positive_product _ _ hk hp)
  have e : Γ ⊢[PRAAx] ofGaussian G P ≐ point v P i (P*H) :=
    perron_edge_displacement M S₀ H U A j left atZero hM hS₀ hA hU
  have hv : Γ ⊢[PRAAx] le one (if atZero then two else num 3) := by
    cases atZero
    · exact Common.one_le_succ (num 2)
    · exact Common.one_le_two
  have pNorm : Γ ⊢[PRAAx] lower (ofGaussian G P) one one :=
    lower_congr e.eqSymm (.eqRefl _) (.eqRefl _)
      (RetainedRealKernelPrecision.point_real_lower v P i (P*H) one one hp (le_refl one)
        (le_congr (.eqRefl _) (one_mul v).eqSymm (mul_le_mul_right P hv)))
  have clear := lower_to_cleared (ofGaussian G P) G P one one hp (le_refl one)
    (ofGaussian_represents G P hp) pNorm
  have lhs : Γ ⊢[PRAAx] (K*K)*(one*one*(P*P)) ≐ one*one*(Q*Q) :=
    (by ipra_ring : Γ ⊢[PRAAx] (K*K)*(one*one*(P*P)) ≐ one*one*((K*P)*(K*P))).eqTrans
      (congrMul (.eqRefl _) (congrMul q.eqSymm q.eqSymm))
  have qNorm : Γ ⊢[PRAAx] lower (ofGaussian G Q) one K :=
    lower_from_representation _ G Q one K hq hk (ofGaussian_represents G Q hq)
      (le_congr lhs (by ipra_ring) (mul_le_mul_left (K*K) clear))
  have flow := affine_vertical_pole_row J M S₀ U A x j c one K left atZero hS₀ hk hA (le_refl one) hk qNorm
  have eq : Γ ⊢[PRAAx] reciprocal (ofGaussian G P) ≐ reciprocal (point v P i (P*H)) := by
    simpa only [GaussianRationalReciprocal.subst_reciprocal,Syn.subst_var,Syn.inst_zero] using
      (Prf.eqCongr1 (reciprocal (var 0)) e)
  exact flow.eqTrans (qmul_congr (.eqRefl _) eq)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPerronAffinePoleRows
