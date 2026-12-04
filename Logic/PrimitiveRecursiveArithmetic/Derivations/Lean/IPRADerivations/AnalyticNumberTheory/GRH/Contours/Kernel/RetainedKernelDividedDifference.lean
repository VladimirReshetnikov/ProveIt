import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Kernel.RetainedRealKernelPrecision
import IPRADerivations.Analysis.Integration.Moments.GaussianMomentReflection

/-! # The original sampled kernel's denominator in a divided difference -/

set_option autoImplicit false
set_option maxHeartbeats 340000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedKernelDividedDifference

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (code scale oneCode eval_re_code eval_im_code)
open GaussianRootAlgebra (equal_of_values re_add im_add re_scale im_scale)
open GaussianRationalHorner (qadd qmul canonical_unique ofGaussian_represents ofGaussian_canonical
  represents_congr qadd_canonical qmul_canonical qadd_represents)
open GaussianRationalMetric (qsub qnegative qnegative_canonical)
open GaussianRationalReciprocal (qone reciprocal normNumerator qone_represents_scaled reciprocal_canonical)
open GaussianRationalSyntheticDivision (qadd_congr qsub_congr qmul_congr qone_canonical reverse_difference)
open GaussianRationalPowerDifference (product_difference)
open GaussianRationalPowerAlgebra (qmul_commutative commute_nested swap_last)
open GaussianReciprocalHorner (qmul_associative qmul_one_right)
open GaussianRationalCoefficientScaling (qmul_add)
open GaussianNameArithmetic (sum_difference_cancel_right)
open GaussianNameReciprocal (inverse_difference)
open GaussianMomentReflection (negative_right_product)
open GaussianRationalLowerBounds (lower reciprocal_identity_of_lower)
open RetainedHorizontalContourGeometry (point kernelDenominator)
open RetainedHorizontalContourKernel (powerSample kernel)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

def numerator (p y h x S a b : PTm n) : PTm n :=
  qsub (powerSample p (y+h) x S a b) (powerSample p y x S a b)

def denominator (h z : PTm n) : PTm n :=
  qmul (point h one zero zero) (qmul z (qadd z qone))

def slope (h z w : PTm n) : PTm n :=
  qmul (point h one zero zero) (qadd (qadd z qone) w)

theorem point_plus_one (x S a b : PTm n) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] point (x+S) S a b ≐ qadd (point x S a b) qone := by
  let A := code (ZT.ofNat x) (⟨a,b⟩ : ZT n)
  let B := code (ZT.ofNat (x+S)) (⟨a,b⟩ : ZT n)
  have rep := qadd_represents (point x S a b) qone A (scale S oneCode) S hS
    (ofGaussian_represents A S hS) (qone_represents_scaled S)
  have e : Γ ⊢[PRAAx] GaussianRootAlgebra.equal (ComplexLogarithmRemainder.add A (scale S oneCode)) B := by
    apply equal_of_values
    · rw [re_add,re_scale]
      dsimp only [A,B,oneCode]
      rw [eval_re_code,eval_re_code,eval_re_code]
      simp only [ZT.toZ_ofNat]
      ipra_simps
      ring
    · rw [im_add,im_scale]
      dsimp only [A,B,oneCode]
      rw [eval_im_code,eval_im_code,eval_im_code]
      simp only [ZT.toZ,ZT.ofNat]
      ipra_simps
      ring
  exact canonical_unique _ _ B S (ofGaussian_canonical B S hS) (qadd_canonical _ _) hS
    (ofGaussian_represents B S hS) (represents_congr (.eqRefl _) e (.eqRefl _) rep)

theorem denominator_at (h x S a b : PTm n) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] kernelDenominator h x S a b ≐ denominator h (point x S a b) :=
  (qmul_associative _ _ _).eqTrans (qmul_congr (.eqRefl _) (qmul_congr (.eqRefl _) (point_plus_one x S a b hS)))

theorem denominator_difference (h z w : PTm n) :
    Γ ⊢[PRAAx] qsub (denominator h z) (denominator h w) ≐ qmul (qsub z w) (slope h z w) := by
  let A := point h one zero zero
  let U := qadd z qone
  let V := qadd w qone
  let δ := qsub z w
  have inner : Γ ⊢[PRAAx] qsub (qmul z U) (qmul w V) ≐ qmul δ (qadd U w) :=
    (product_difference z w U V).eqTrans
      ((qadd_congr (.eqRefl _) ((qmul_congr (.eqRefl _) (sum_difference_cancel_right z w qone)).eqTrans
        (qmul_commutative w δ))).eqTrans (qmul_add δ U w).eqSymm)
  exact (GaussianRationalRoundedPower.multiplication_difference A _ _).eqTrans
    ((qmul_congr (.eqRefl _) inner).eqTrans (commute_nested A δ (qadd U w)))

private theorem mul_sub (g a b : PTm n) :
    Γ ⊢[PRAAx] qmul (qsub a b) g ≐ qsub (qmul a g) (qmul b g) :=
  (qmul_commutative _ _).eqTrans
    ((GaussianRationalRoundedPower.multiplication_difference g a b).eqSymm.eqTrans
      (qsub_congr (qmul_commutative _ _) (qmul_commutative _ _)))

private theorem mul_add (g a b : PTm n) :
    Γ ⊢[PRAAx] qmul (qadd a b) g ≐ qadd (qmul a g) (qmul b g) :=
  (qmul_commutative _ _).eqTrans
    ((qmul_add g a b).eqTrans (qadd_congr (qmul_commutative _ _) (qmul_commutative _ _)))

private theorem negative_congr {a b : PTm n} (e : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] qnegative a ≐ qnegative b := by
  ipra_congr (qnegative (var 0) : PTm 1) with [e]

private theorem negative_left_product (a b : PTm n) :
    Γ ⊢[PRAAx] qmul (qnegative a) b ≐ qnegative (qmul a b) :=
  (qmul_commutative _ _).eqTrans ((negative_right_product b a).eqTrans (negative_congr (qmul_commutative b a)))

private theorem reciprocal_slope (h z w A B : PTm n)
    (ha : Γ ⊢[PRAAx] le one (normNumerator (denominator h z)))
    (hb : Γ ⊢[PRAAx] le one (normNumerator (denominator h w)))
    (hA : Γ ⊢[PRAAx] le one A) (hB : Γ ⊢[PRAAx] le one B)
    (gap : Γ ⊢[PRAAx] lower (qsub z w) A B) :
    let u := reciprocal (denominator h z)
    let v := reciprocal (denominator h w)
    Γ ⊢[PRAAx] qmul (qsub u v) (reciprocal (qsub z w)) ≐
      qnegative (qmul (qmul u (slope h z w)) v) := by
  let δ := qsub z w
  let G := reciprocal δ
  let T := slope h z w
  let D := denominator h z
  let E := denominator h w
  let u := reciprocal D
  let v := reciprocal E
  let endp := qmul (qmul u T) v
  have hδ : Γ ⊢[PRAAx] qmul δ G ≐ qone := reciprocal_identity_of_lower δ A B hA hB gap
  have ngap : Γ ⊢[PRAAx] qsub E D ≐ qmul (qnegative δ) T :=
    (reverse_difference D E).eqTrans ((negative_congr (denominator_difference h z w)).eqTrans
      (negative_left_product δ T).eqSymm)
  have reorder : Γ ⊢[PRAAx] qmul (qmul u (qmul (qnegative δ) T)) v ≐ qmul (qnegative δ) endp :=
    (qmul_congr (commute_nested u (qnegative δ) T) (.eqRefl _)).eqTrans
      (qmul_associative (qnegative δ) (qmul u T) v)
  have sign : Γ ⊢[PRAAx] qmul (qnegative δ) G ≐ qnegative qone :=
    (negative_left_product δ G).eqTrans (negative_congr hδ)
  have ec : Γ ⊢[PRAAx] qmul (qnegative qone) endp ≐ qnegative endp :=
    (qmul_commutative _ _).eqTrans ((negative_right_product endp qone).eqTrans
      (negative_congr (qmul_one_right endp (qmul_canonical _ _))))
  exact (qmul_congr (inverse_difference D E ha hb) (.eqRefl _)).eqTrans
    ((qmul_congr ((qmul_congr (qmul_congr (.eqRefl _) ngap) (.eqRefl _)).eqTrans reorder) (.eqRefl _)).eqTrans
      ((swap_last (qnegative δ) endp G).eqTrans ((qmul_congr sign (.eqRefl _)).eqTrans ec)))

/-- The denominator part of the actual sampled smoothing-kernel
quotient has no pole at the root. Only the two sampled exponential
numerators still need a regular divided-difference comparison. -/
theorem sampled_divided_difference (p y h x S a b X T A B M E : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hT : Γ ⊢[PRAAx] le one T)
    (hM : Γ ⊢[PRAAx] le one M) (hE : Γ ⊢[PRAAx] le one E)
    (hz : Γ ⊢[PRAAx] le one (normNumerator (denominator h (point x S a b))))
    (hw : Γ ⊢[PRAAx] le one (normNumerator (denominator h (point X T A B))))
    (gap : Γ ⊢[PRAAx] lower (qsub (point x S a b) (point X T A B)) M E) :
    let z := point x S a b
    let w := point X T A B
    let u := numerator p y h x S a b
    let v := numerator p y h X T A B
    let dz := reciprocal (denominator h z)
    let dw := reciprocal (denominator h w)
    let g := reciprocal (qsub z w)
    Γ ⊢[PRAAx] qmul (qsub (kernel p y h x S a b) (kernel p y h X T A B)) g ≐
      qadd (qmul (qmul (qsub u v) g) dz) (qmul v (qnegative (qmul (qmul dz (slope h z w)) dw))) := by
  let z := point x S a b
  let w := point X T A B
  let u := numerator p y h x S a b
  let v := numerator p y h X T A B
  let dz := reciprocal (denominator h z)
  let dw := reciprocal (denominator h w)
  let g := reciprocal (qsub z w)
  have at_z : Γ ⊢[PRAAx] kernel p y h x S a b ≐ qmul u dz := by
    change Γ ⊢[PRAAx] qmul u (reciprocal (kernelDenominator h x S a b)) ≐ qmul u dz
    have e := denominator_at (Γ := Γ) h x S a b hS
    ipra_congr (qmul (var 0) (reciprocal (var 1)) : PTm 2) with [.eqRefl u,e]
  have at_w : Γ ⊢[PRAAx] kernel p y h X T A B ≐ qmul v dw := by
    change Γ ⊢[PRAAx] qmul v (reciprocal (kernelDenominator h X T A B)) ≐ qmul v dw
    have e := denominator_at (Γ := Γ) h X T A B hT
    ipra_congr (qmul (var 0) (reciprocal (var 1)) : PTm 2) with [.eqRefl v,e]
  exact (qmul_congr ((qsub_congr at_z at_w).eqTrans (product_difference u v dz dw)) (.eqRefl _)).eqTrans
    ((mul_add g _ _).eqTrans (qadd_congr (swap_last _ _ _)
      ((qmul_associative v (qsub dz dw) g).eqTrans
        (qmul_congr (.eqRefl _) (reciprocal_slope h z w M E hz hw hM hE gap)))))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedKernelDividedDifference
