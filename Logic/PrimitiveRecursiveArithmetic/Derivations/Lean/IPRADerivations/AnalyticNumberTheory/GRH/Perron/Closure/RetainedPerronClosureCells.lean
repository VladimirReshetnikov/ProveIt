import IPRADerivations.AnalyticNumberTheory.GRH.Perron.Kernel.RetainedPerronRegularChartBuffer
import IPRADerivations.AnalyticNumberTheory.GRH.Perron.Closure.RetainedPerronAffinePoleRows

/-! Exact scalar Perron closure cells as the sum of the chart regular
polynomial and the two literal constant-residue pole cells. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPerronClosureCells

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalHorner (qzero qadd qmul evaluate positive_product ofGaussian ofGaussian_represents
  ofGaussian_canonical canonical_unique represents_congr)
open GaussianRationalMetric (qsub qnegative qsub_canonical qsub_represents)
open GaussianRationalReciprocal (reciprocal)
open GaussianRationalLowerBounds (lower lower_congr product_lower)
open GaussianRationalSyntheticDivision (qone qmul_congr qadd_congr qsub_congr rescale_to)
open GaussianRationalNaturalScale (naturalPoint natural_point_represents)
open GaussianReciprocalHorner (qmul_associative qadd_commutative)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalCoefficientScaling (qmul_add)
open GaussianInverseBinomialRows (negative_product)
open GaussianRootAlgebra (equal_of_values re_sub im_sub re_scale im_scale re_add im_add re_one im_one)
open ComplexLogarithmRemainder (code scale oneCode eval_re_code eval_im_code)
open RetainedPerronTwoPoleAlgebra (regularBuffer two_pole_quotient)
open RetainedPerronRationalWinding (chartDilation chartDenominator chartPoleNumerator chartPole chart_mesh_factorization)
open RetainedPerronRegularChartBuffer (physicalShift physicalArgument chartRegularBuffer chart_regular_at pole_zero_numerator)
open RetainedPerronAffinePoleRows (poleDisplacementNumerator cancel_chart_dilation chart_query_displacement
  affine_weighted_difference)
open RetainedHorizontalContourGeometry (point centered)
open RetainedInteriorWeightedPole (weightedPole)
open RetainedPerronWindingGeometry (closingScale poleNumerator)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem pole_numerator_gap (M S₀ : PTm n) (left : Bool) (hM : Γ ⊢[PRAAx] le two M) :
    Γ ⊢[PRAAx] chartPoleNumerator M S₀ left true ≐ chartPoleNumerator M S₀ left false+S₀ := by
  have m := natEq (Common.pos_of_two_le hM)
  cases left
  · change Γ ⊢[PRAAx] S₀*M ≐ S₀*pred M+S₀
    apply deriveNat
    ipra_simps
    linear_combination (Groth.ι (Q.mk Γ S₀))*m
  · change Γ ⊢[PRAAx] S₀*((M+two)+M) ≐ S₀*((M+two)+pred M)+S₀
    apply deriveNat
    ipra_simps
    linear_combination (Groth.ι (Q.mk Γ S₀))*m

private def physicalDisplacement (M w : PTm n) (left atZero : Bool) : PTm n :=
  if atZero then physicalArgument M w left else qadd (physicalArgument M w left) qone

/-- The two physical displacements are the actual chart displacements
multiplied by the same affine dilation. -/
theorem closure_physical_displacement (J M S₀ U A x j : PTm n) (left atZero : Bool)
    (hM : Γ ⊢[PRAAx] le two M) (hS₀ : Γ ⊢[PRAAx] le one S₀)
    (hK : Γ ⊢[PRAAx] le one (chartDilation M left)) (hA : Γ ⊢[PRAAx] le one A) :
    let Q := A*chartDenominator M S₀ left
    let w := point x Q j (A*U)
    let k := naturalPoint (chartDilation M left)
    Γ ⊢[PRAAx] physicalDisplacement M w left atZero ≐
      qmul k (qsub (centered J x Q j (A*U)) (chartPole J M S₀ U left atZero)) := by
  let K := chartDilation M left
  let Q := A*chartDenominator M S₀ left
  let P := A*S₀
  let w := point x Q j (A*U)
  let shift := physicalShift M left
  let g := code (ZT.ofNat x) (⟨j,A*U⟩ : ZT n)
  let b := scale shift oneCode
  let G (side : Bool) := poleDisplacementNumerator M S₀ U A x j left side
  have hS : Γ ⊢[PRAAx] le one (chartDenominator M S₀ left) := positive_product _ _ hS₀ hK
  have hP := positive_product _ _ hA hS₀
  have q : Γ ⊢[PRAAx] Q ≐ K*P := chart_mesh_factorization M S₀ A left
  have rescaled (a : PTm n) : Γ ⊢[PRAAx] qmul (naturalPoint K) (ofGaussian a Q) ≐ ofGaussian a P := by
    have e : Γ ⊢[PRAAx] ofGaussian a Q ≐ ofGaussian a (K*P) := by
      ipra_congr (ofGaussian (var 0) (var 1) : PTm 2) with [.eqRefl a,q]
    exact (qmul_congr (.eqRefl _) e).eqTrans (cancel_chart_dilation a P K hP hK)
  have ea : Γ ⊢[PRAAx] A*chartPoleNumerator M S₀ left true ≐ P*shift :=
    (congrMul (.eqRefl A) (pole_zero_numerator M S₀ left)).eqTrans (by dsimp only [P,shift]; ipra_ring)
  have rb := rescale_to (Γ := Γ) (naturalPoint shift) b one P P (natural_point_represents shift) (one_mul P)
  have r0 := qsub_represents (ofGaussian g P) (naturalPoint shift) g (scale P b) P hP
    (ofGaussian_represents g P hP) rb
  have e0 : Γ ⊢[PRAAx] GaussianRootAlgebra.equal (GaussianRootAlgebra.sub g (scale P b)) (G true) := by
    apply equal_of_values
    · have ex := natEq ea
      dsimp only [g,b,G,poleDisplacementNumerator]
      simp only [re_sub,re_scale,re_one,eval_re_code,ZT.toZ_ofNat]
      simp only [ZT.toZ]
      ipra_simps
      linear_combination ex
    · dsimp only [g,b,G,poleDisplacementNumerator]
      simp only [im_sub,im_scale,im_one,eval_im_code]
      simp only [ZT.toZ]
      ipra_simps
      ring
  let z := physicalArgument M w left
  have z0 : Γ ⊢[PRAAx] z ≐ ofGaussian (G true) P :=
    (qsub_congr (rescaled g) (.eqRefl _)).eqTrans
      (canonical_unique _ _ (G true) P (qsub_canonical _ _) (ofGaussian_canonical _ _ hP) hP
        (represents_congr (.eqRefl _) e0 (.eqRefl _) r0) (ofGaussian_represents _ _ hP))
  have a1 : Γ ⊢[PRAAx] A*chartPoleNumerator M S₀ left true ≐ A*chartPoleNumerator M S₀ left false+P :=
    (congrMul (.eqRefl A) (pole_numerator_gap M S₀ left hM)).eqTrans (by dsimp only [P]; ipra_ring)
  have eq1 : Γ ⊢[PRAAx] GaussianRootAlgebra.equal
      (ComplexLogarithmRemainder.add (G true) (scale P oneCode)) (G false) := by
    apply equal_of_values
    · have ex := natEq a1
      dsimp only [G,poleDisplacementNumerator]
      simp only [re_add,re_scale,re_one,eval_re_code]
      simp only [ZT.toZ]
      ipra_simps
      linear_combination -ex
    · dsimp only [G,poleDisplacementNumerator]
      simp only [im_add,im_scale,im_one,eval_im_code]
      simp only [ZT.toZ]
      ipra_simps
      ring
  have unitRep := rescale_to (Γ := Γ) (qone : PTm n) oneCode one P P (ofGaussian_represents _ _ (le_refl one)) (one_mul P)
  have addRep := GaussianRationalHorner.qadd_represents (ofGaussian (G true) P) qone (G true) (scale P oneCode) P hP
    (ofGaussian_represents _ _ hP) unitRep
  have z1 : Γ ⊢[PRAAx] qadd z qone ≐ ofGaussian (G false) P :=
    (qadd_congr z0 (.eqRefl _)).eqTrans
      (canonical_unique _ _ (G false) P (GaussianRationalHorner.qadd_canonical _ _) (ofGaussian_canonical _ _ hP) hP
        (represents_congr (.eqRefl _) eq1 (.eqRefl _) addRep) (ofGaussian_represents _ _ hP))
  have back := (qmul_congr (.eqRefl (naturalPoint K))
    (chart_query_displacement J M S₀ U A x j left atZero hS hA)).eqTrans (rescaled (G atZero))
  cases atZero
  · exact z1.eqTrans back.eqSymm
  · exact z0.eqTrans back.eqSymm

/-- Physical P/(z*(z+1)) followed by the chart differential times K. -/
def closureCell (C M w step : PTm n) (left : Bool) : PTm n :=
  let z := physicalArgument M w left
  qmul step (qmul (naturalPoint (chartDilation M left)) (qmul (evaluate C z) (reciprocal (qmul z (qadd z qone)))))

/-- Exact decomposition at each chart boundary cell, where the two
positive supplied margins concern the original affine pole distances. -/
theorem closure_cell_split (C d J M S₀ U A x j step V : PTm n) (left : Bool)
    (hd : Γ ⊢[PRAAx] le one d) (hC : Γ ⊢[PRAAx] length C ≐ succ (succ d))
    (hM : Γ ⊢[PRAAx] le two M) (hS₀ : Γ ⊢[PRAAx] le one S₀) (hA : Γ ⊢[PRAAx] le one A)
    (hV : Γ ⊢[PRAAx] le one V)
    (h0 : let S := A*chartDenominator M S₀ left
      Γ ⊢[PRAAx] lower (qsub (centered J x S j (A*U)) (chartPole J M S₀ U left true)) one V)
    (h1 : let S := A*chartDenominator M S₀ left
      Γ ⊢[PRAAx] lower (qsub (centered J x S j (A*U)) (chartPole J M S₀ U left false)) one V) :
    let S := A*chartDenominator M S₀ left
    let w := point x S j (A*U)
    let q := centered J x S j (A*U)
    Γ ⊢[PRAAx] closureCell C M w step left ≐
      qadd (qmul step (evaluate (chartRegularBuffer C d M left) w))
        (qadd (weightedPole step (evaluate C qzero) (chartPole J M S₀ U left true) q)
          (weightedPole step (qnegative (evaluate C (qnegative qone))) (chartPole J M S₀ U left false) q)) := by
  let S := A*chartDenominator M S₀ left
  let w := point x S j (A*U)
  let q := centered J x S j (A*U)
  let z := physicalArgument M w left
  let y := qadd z qone
  let K := chartDilation M left
  let k := naturalPoint K
  let a := evaluate C qzero
  let b := evaluate C (qnegative qone)
  let R := evaluate (regularBuffer C d) z
  let p0 := chartPole J M S₀ U left true
  let p1 := chartPole J M S₀ U left false
  have hk : Γ ⊢[PRAAx] le one K := by
    have pos := le_trans Common.one_le_two hM
    cases left
    · exact pos
    · exact le_trans pos (le_add_right M two)
  have e0 : Γ ⊢[PRAAx] z ≐ qmul k (qsub q p0) :=
    closure_physical_displacement J M S₀ U A x j left true hM hS₀ hk hA
  have e1 : Γ ⊢[PRAAx] y ≐ qmul k (qsub q p1) :=
    closure_physical_displacement J M S₀ U A x j left false hM hS₀ hk hA
  have kb := GaussianEulerBetaProductValue.natural_point_lower (Γ := Γ) K
  have phys (v r : PTm n) (ev : Γ ⊢[PRAAx] v ≐ qmul k (qsub q r))
      (hv : Γ ⊢[PRAAx] lower (qsub q r) one V) : Γ ⊢[PRAAx] lower v K V :=
    lower_congr ev.eqSymm (Common.mul_one_right K) (one_mul V)
      (product_lower k (qsub q r) K one one V (le_refl _) hV kb hv)
  have split := two_pole_quotient C d z K V K V hC (qsub_canonical _ _) hk hV hk hV
    (phys z p0 e0 h0) (phys y p1 e1 h1)
  have regular := chart_regular_at C d M w left hd
  have pole (r v c : PTm n) (ev : Γ ⊢[PRAAx] v ≐ qmul k (qsub q r))
      (hv : Γ ⊢[PRAAx] lower (qsub q r) one V) :
      Γ ⊢[PRAAx] qmul step (qmul k (qmul c (reciprocal v))) ≐ weightedPole step c r q := by
    have e := affine_weighted_difference (qmul k step) step v (qsub q r) c K one V
      hk (le_refl one) hV hv ev (.eqRefl _)
    exact (qmul_associative step k (qmul c (reciprocal v))).eqSymm.eqTrans
      ((qmul_congr (qmul_commutative step k) (.eqRefl _)).eqTrans
        ((qmul_associative (qmul k step) c (reciprocal v)).eqSymm.eqTrans e))
  have parts : Γ ⊢[PRAAx] qsub (qmul a (reciprocal z)) (qmul b (reciprocal y)) ≐
      qadd (qmul a (reciprocal z)) (qmul (qnegative b) (reciprocal y)) :=
    qadd_congr (.eqRefl _) (negative_product b (reciprocal y))
  have expandInner := (qmul_congr (.eqRefl k) parts).eqTrans (qmul_add k _ _)
  have expandOuter := (qmul_congr (.eqRefl step) expandInner).eqTrans (qmul_add step _ _)
  have partition := (qmul_congr (.eqRefl k) split).eqTrans (qmul_add k R _)
  exact (qmul_congr (.eqRefl step) partition).eqTrans ((qmul_add step _ _).eqTrans
    (qadd_congr (qmul_congr (.eqRefl step) regular.eqSymm)
      (expandOuter.eqTrans (qadd_congr (pole p0 z a e0 h0) (pole p1 y (qnegative b) e1 h1)))))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPerronClosureCells
