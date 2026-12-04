import IPRADerivations.AnalyticNumberTheory.GRH.Perron.Closure.RetainedPerronOuterSideGeometry
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalOppositeSignProduct
import IPRADerivations.Probability.MedianWeighted

/-! The displacement from 2 on both original affine Perron grids. -/

set_option autoImplicit false
set_option maxHeartbeats 620000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPerronOuterSideArgument

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Probability.Variance (ad)
open LeanProofs.IPRA.Probability.MedianWeighted (ad_le_of ad_le_of₁ ad_le_of₂)
open ComplexLogarithmRemainder (code scale oneCode normSq normSq_code eval_re_code eval_im_code)
open GaussianRationalHorner (canonical ofGaussian_represents positive_product represents represents_congr scalar_congr)
open GaussianRationalMetric (bounded bounded_of_cleared qnegative qnegative_canonical qnegative_represents qsub qsub_canonical qsub_represents)
open GaussianRationalNaturalScale (naturalPoint natural_point_represents)
open GaussianRationalReciprocal (bounded_negative)
open GaussianRationalSyntheticBounds (natCode)
open GaussianRationalSyntheticDivision (rescale_to)
open GaussianRootAlgebra (equal equal_refl equal_of_values re_sub im_sub re_neg re_scale im_scale re_one im_one)
open RationalArgmin (rationalLE)
open RetainedHorizontalContourGeometry (point)
open RetainedPerronAffinePoleRows (poleDisplacementNumerator)
open RetainedPerronOuterSideGeometry (physical_displacement_at)
open RetainedPerronRationalWinding (chartDenominator chartDilation chartLeft chartPoleNumerator)
open RetainedPerronRegularChartBuffer (physicalArgument physicalShift pole_zero_numerator)
open RetainedPerronWindingGeometry (closingScale)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

def shiftedArgument (M S₀ U A x j : PTm n) (left : Bool) : PTm n :=
  qsub (physicalArgument M (point x (A*chartDenominator M S₀ left) j (A*U)) left) (naturalPoint two)

private def realOrigin (M S₀ A : PTm n) (left : Bool) : PTm n :=
  (physicalShift M left+two)*(A*S₀)

def shiftedNumerator (M S₀ U A x j : PTm n) (left : Bool) : PTm n :=
  code (⟨x,realOrigin M S₀ A left⟩ : ZT n) (⟨j,A*U⟩ : ZT n)

/-- The original chart query minus 2 has exactly the physical denominator A*S₀. -/
theorem shifted_argument_represents (J M S₀ U A x j : PTm n) (left : Bool)
    (hM : Γ ⊢[PRAAx] le two M) (hS₀ : Γ ⊢[PRAAx] le one S₀) (hA : Γ ⊢[PRAAx] le one A) :
    Γ ⊢[PRAAx] represents (shiftedArgument M S₀ U A x j left) (shiftedNumerator M S₀ U A x j left) (A*S₀) := by
  let P := A*S₀
  let Q := A*chartDenominator M S₀ left
  let z := physicalArgument M (point x Q j (A*U)) left
  let G := poleDisplacementNumerator M S₀ U A x j left true
  let B := shiftedNumerator M S₀ U A x j left
  let N : PTm n := scale two oneCode
  have hP := positive_product _ _ hA hS₀
  have src : Γ ⊢[PRAAx] represents z G P := by
    simpa only [if_pos rfl,if_true] using
      represents_congr (physical_displacement_at J M S₀ U A x j left true hM hS₀ hA).eqSymm
        (equal_refl G) (.eqRefl P) (ofGaussian_represents G P hP)
  have twoRep : Γ ⊢[PRAAx] represents (naturalPoint two) (scale P N) P :=
    rescale_to (naturalPoint two) N one P P (natural_point_represents two) (one_mul P)
  have difference := qsub_represents z (naturalPoint two) G (scale P N) P hP src twoRep
  have origin := natEq (pole_zero_numerator (Γ := Γ) M S₀ left)
  have e : Γ ⊢[PRAAx] equal (GaussianRootAlgebra.sub G (scale P N)) B := by
    apply equal_of_values
    · simp only [G,B,N,shiftedNumerator,poleDisplacementNumerator,realOrigin,re_sub,re_scale,re_one,eval_re_code]
      simp only [ZT.toZ,P]
      ipra_simps
      linear_combination -𝔞(A)*origin
    · simp only [G,B,N,shiftedNumerator,poleDisplacementNumerator,im_sub,im_scale,im_one,eval_im_code]
      simp only [ZT.toZ]
      ipra_simps
      ring
  exact represents_congr (.eqRefl _) e (.eqRefl P) difference

private theorem horizontal_range (M S₀ A x : PTm n) (left : Bool)
    (hl : Γ ⊢[PRAAx] le (A*chartLeft M S₀) x)
    (hr : Γ ⊢[PRAAx] le x (two*(A*chartDenominator M S₀ left))) :
    let B := realOrigin M S₀ A left
    let R := (M+two)*(A*S₀)
    Γ ⊢[PRAAx] le (ad x B) R ⋏ (if left then le x B else le B x) := by
  intro B R
  cases left
  · have base : Γ ⊢[PRAAx] B ≐ A*chartLeft M S₀ := by
      change Γ ⊢[PRAAx] (M+two)*(A*S₀) ≐ A*(S₀*(M+two))
      ipra_ring
    have side := le_congr base.eqSymm (.eqRefl x) hl
    have top : Γ ⊢[PRAAx] le (two*(A*chartDenominator M S₀ false)) (B+R) := by
      apply le_of_eq_add (d := (num 4)*(A*S₀))
      change Γ ⊢[PRAAx] (M+two)*(A*S₀)+(M+two)*(A*S₀) ≐ two*(A*(S₀*M))+(num 4)*(A*S₀)
      ipra_ring
    exact .andI (ad_le_of₂ side (le_trans hr top)) side
  · have base : Γ ⊢[PRAAx] B ≐ A*chartLeft M S₀+R := by
      change Γ ⊢[PRAAx] (two*succ M+two)*(A*S₀) ≐ A*(S₀*(M+two))+(M+two)*(A*S₀)
      ipra_ring
    have top : Γ ⊢[PRAAx] B ≐ two*(A*chartDenominator M S₀ true) := by
      change Γ ⊢[PRAAx] (two*succ M+two)*(A*S₀) ≐ two*(A*(S₀*(M+two)))
      ipra_ring
    have side := le_congr (.eqRefl x) top.eqSymm hr
    have pay := le_congr base.eqSymm (.eqRefl _) (add_le_add_right R hl)
    exact .andI (ad_le_of₁ side pay) side

/-- The original grid has the expected real sign relative to 2. Both
orientations of the displacement stay in a fixed radius independent
of the affine refinement numerator. -/
theorem shifted_argument_bounds (J M H S₀ U A x j : PTm n) (left : Bool)
    (hM : Γ ⊢[PRAAx] le two M) (hS₀ : Γ ⊢[PRAAx] le one S₀) (hA : Γ ⊢[PRAAx] le one A)
    (hU : Γ ⊢[PRAAx] le U (S₀*H)) (hj : Γ ⊢[PRAAx] le j (two*(A*U)))
    (hl : Γ ⊢[PRAAx] le (A*chartLeft M S₀) x)
    (hr : Γ ⊢[PRAAx] le x (two*(A*chartDenominator M S₀ left))) :
    let w := shiftedArgument M S₀ U A x j left
    let R := M+H+num 4
    Γ ⊢[PRAAx] canonical w ⋏ canonical (qnegative w) ⋏ bounded w R one ⋏ bounded (qnegative w) R one ⋏
      (if left then rationalLE (fstT w) (natCode zero) ⋏ rationalLE (natCode zero) (fstT (qnegative w))
       else rationalLE (natCode zero) (fstT w) ⋏ rationalLE (fstT (qnegative w)) (natCode zero)) := by
  intro w R
  let P := A*S₀
  let V := A*U
  let B := realOrigin M S₀ A left
  let X := (M+two)*P
  let Y := H*P
  let G := shiftedNumerator M S₀ U A x j left
  let re := (⟨x,B⟩ : ZT n)
  have hP := positive_product _ _ hA hS₀
  have rep := shifted_argument_represents J M S₀ U A x j left hM hS₀ hA
  have horizontal := horizontal_range M S₀ A x left hl hr
  have high : Γ ⊢[PRAAx] le V Y :=
    le_congr (.eqRefl _) (by dsimp only [Y,P]; ipra_ring) (mul_le_mul_left A hU)
  have jCap : Γ ⊢[PRAAx] le j (two*V) := hj
  have pay : Γ ⊢[PRAAx] le j (V+Y) :=
    le_trans jCap (le_congr (by ipra_ring) (.eqRefl _) (add_le_add_left V high))
  have vertical : Γ ⊢[PRAAx] le (ad j V) Y :=
    ad_le_of pay (le_trans high (le_add_left Y j))
  have norm : Γ ⊢[PRAAx] normSq G ≐ ad x B*ad x B+ad j V*ad j V := by
    have rx := sq_nat (Γ := Γ) re
    have iy := sq_nat (Γ := Γ) (⟨j,V⟩ : ZT n)
    simp only [ZT.toZ_sq] at rx iy
    apply deriveNat
    change 𝔞(normSq (code re (⟨j,V⟩ : ZT n))) = _
    rw [normSq_code,rx,iy,Q.mk_add,map_add]
  have cap : Γ ⊢[PRAAx] le (X+Y) (R*P) :=
    le_of_eq_add (d := two*P) (by dsimp only [X,Y,R]; ipra_ring)
  have parts : Γ ⊢[PRAAx] le (normSq G) (X*X+Y*Y) :=
    le_congr norm.eqSymm (.eqRefl _) (Common.add_le_add
      (Common.mul_le_mul horizontal.andE₁ horizontal.andE₁) (Common.mul_le_mul vertical vertical))
  have cross : Γ ⊢[PRAAx] le (X*X+Y*Y) ((X+Y)*(X+Y)) :=
    le_of_eq_add (d := two*X*Y) (by ipra_ring)
  have total := le_trans parts (le_trans cross (Common.mul_le_mul cap cap))
  have ball : Γ ⊢[PRAAx] bounded w R one :=
    bounded_of_cleared w G P R one hP (le_refl one) rep (le_congr (by ipra_ring) (by ipra_ring) total)
  refine .andI (qsub_canonical _ _) (.andI (qnegative_canonical w) (.andI ball
    (.andI (bounded_negative w R one (le_refl one) ball) ?_)))
  have real : Γ ⊢[PRAAx] RationalArithmetic.represents (fstT w) re P := by
    apply scalar_congr (.eqRefl _) _ (.eqRefl P) rep.andE₁
    apply ZT.derive
    simp only [shiftedNumerator,re,B,eval_re_code]
  have negative := qnegative_represents w G P rep
  have realNeg : Γ ⊢[PRAAx] RationalArithmetic.represents (fstT (qnegative w)) (-re) P := by
    apply scalar_congr (.eqRefl _) _ (.eqRefl P) negative.andE₁
    apply ZT.derive
    rw [re_neg]
    simp only [G,shiftedNumerator,re,B,eval_re_code,ZT.toZ_neg]
  cases left
  · exact .andI (RationalOppositeSignProduct.nonnegative_of_representation _ _ _ hP real horizontal.andE₂)
      (RationalOppositeSignProduct.nonpositive_of_representation _ _ _ hP realNeg horizontal.andE₂)
  · exact .andI (RationalOppositeSignProduct.nonpositive_of_representation _ _ _ hP real horizontal.andE₂)
      (RationalOppositeSignProduct.nonnegative_of_representation _ _ _ hP realNeg horizontal.andE₂)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPerronOuterSideArgument
