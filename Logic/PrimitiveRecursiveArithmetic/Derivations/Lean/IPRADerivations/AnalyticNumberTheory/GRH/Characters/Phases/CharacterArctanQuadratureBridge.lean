import IPRADerivations.Analysis.Geometry.GeometricBounds.GaussianRationalFiniteGeometric
import IPRADerivations.Analysis.Trigonometry.Arctangent.Cayley.FiniteTelescopes.GaussianArctangentCayleyExponentialStep

/-!
# Finite series for the literal arctangent quadrature row

At grid abscissa `i/M`, the actual complex row is `2·I/M` times
`1/(1+(i/M)^2)`. Its geometric approximation uses the first `P` powers of
`-(i/M)^2`. The true row minus this approximation is exactly the true row
times the omitted power, giving error at most `2 / (M * (b^2)^P)` when
`b*i ≤ M`.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CharacterArctanQuadratureBridge

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.PhiLower (le_mul_mono)
open ComplexLogarithmRemainder (code eval_re_code eval_im_code normSq normSq_eval scale oneCode)
open GaussianArctangentCayleyStep (increment incrementCode)
open GaussianArctangentCayleyValues (denominator denominator_positive)
open GaussianRationalHorner (canonical_unique ofGaussian ofGaussian_canonical ofGaussian_represents
  positive_product qadd qadd_canonical qadd_represents qmul qmul_canonical qmul_represents represents_congr represents_rescale)
open GaussianRationalMetric (bounded bounded_of_cleared distanceBounded qnegative qnegative_represents
  qsub qsub_represents)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalReciprocal (bound_congr bounded_negative bounded_power bounded_product power qone_represents_scaled)
open GaussianRationalSyntheticDivision (qone qmul_congr qadd_congr qsub_congr qadd_sub_cancel)
open GaussianReciprocalHorner (qadd_commutative qmul_associative qmul_one_right)
open GaussianRootAlgebra (equal_of_values re_mul im_mul re_sub im_sub re_scale im_scale re_neg im_neg)
open GaussianRationalFiniteGeometric (geometricSum)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def realCode (i : PTm n) : PTm n := code (ZT.ofNat i) (ZT.ofNat zero)

def abscissa (M i : PTm n) : PTm n := ofGaussian (realCode i) M
def ratio (M i : PTm n) : PTm n := qnegative (qmul (abscissa M i) (abscissa M i))
def gridWeight (M : PTm n) : PTm n := ofGaussian (incrementCode M) (M*M)
def approximateRow (M i P : PTm n) : PTm n := qmul (gridWeight M) (geometricSum (ratio M i) P)

ipra_subst realCode [ComplexLogarithmRemainder.subst_code, ZT.subst, ZT.ofNat]
ipra_subst abscissa
ipra_subst ratio
ipra_subst gridWeight [incrementCode, ComplexLogarithmRemainder.subst_code, ZT.subst, ZT.ofNat]
ipra_subst approximateRow [GaussianRationalFiniteGeometric.subst_geometricSum]

private theorem factor_read (M i : PTm n) (hM : Γ ⊢[PRAAx] le one M) :
    Γ ⊢[PRAAx] qsub qone (ratio M i) ≐ ofGaussian (realCode (denominator M i)) (M*M) := by
  let x := abscissa M i
  let a := realCode i
  let m2 := M*M
  let d := denominator M i
  have hm2 := positive_product M M hM hM
  have hx := ofGaussian_represents (Γ := Γ) a M hM
  have hneg := qnegative_represents (qmul x x) (ComplexLogarithmRemainder.mul a a) m2
    (qmul_represents x x a a M M hM hM hx hx)
  have hf := qsub_represents qone (ratio M i) (scale m2 oneCode)
    (ComplexLogarithmRemainder.neg (ComplexLogarithmRemainder.mul a a)) m2 hm2
    (qone_represents_scaled m2) hneg
  apply canonical_unique _ _ _ m2 (GaussianRationalMetric.qsub_canonical _ _)
    (ofGaussian_canonical _ _ hm2) hm2 (hrv := ofGaussian_represents _ _ hm2)
  apply represents_congr (.eqRefl _) ?_ (.eqRefl _) hf
  apply equal_of_values <;>
    simp only [re_sub, im_sub, re_neg, im_neg, re_mul, im_mul, re_scale, im_scale,
      oneCode, realCode, eval_re_code, eval_im_code, ZT.toZ_ofNat, a, m2, denominator] <;>
    ipra_simps <;> ring

/-- Exact finite geometric residual with the positive factor written as
`1+(i/M)^2`. -/
theorem geometric_grid_residual (M i P : PTm n) (hM : Γ ⊢[PRAAx] le one M) :
    Γ ⊢[PRAAx] qmul (qadd qone (qmul (abscissa M i) (abscissa M i)))
      (geometricSum (ratio M i) P) ≐ qsub qone (power (ratio M i) P) := by
  let x := abscissa M i
  let a := realCode i
  let m2 := M*M
  let d := denominator M i
  have hm2 := positive_product M M hM hM
  have hx := ofGaussian_represents (Γ := Γ) a M hM
  have hp := qmul_represents x x a a M M hM hM hx hx
  have hsum := qadd_represents qone (qmul x x) (scale m2 oneCode)
    (ComplexLogarithmRemainder.mul a a) m2 hm2 (qone_represents_scaled m2) hp
  have hadd : Γ ⊢[PRAAx] qadd qone (qmul x x) ≐ ofGaussian (realCode d) m2 := by
    apply canonical_unique _ _ _ m2 (qadd_canonical _ _) (ofGaussian_canonical _ _ hm2) hm2
      (hrv := ofGaussian_represents _ _ hm2)
    apply represents_congr (.eqRefl _) ?_ (.eqRefl _) hsum
    apply equal_of_values <;>
      simp only [GaussianRootAlgebra.re_add, GaussianRootAlgebra.im_add, re_mul, im_mul,
        re_scale, im_scale, oneCode, realCode, eval_re_code, eval_im_code, ZT.toZ_ofNat,
        a, d, m2, denominator] <;> ipra_simps <;> ring
  exact (qmul_congr (hadd.eqTrans (factor_read M i hM).eqSymm) (.eqRefl _)).eqTrans
    (GaussianRationalFiniteGeometric.finite _ _)

theorem row_factor (M i : PTm n) (hM : Γ ⊢[PRAAx] le one M) :
    Γ ⊢[PRAAx] qmul (increment M i) (qsub qone (ratio M i)) ≐ gridWeight M := by
  let d := denominator M i
  let m2 := M*M
  have hd := denominator_positive M i hM
  have hm2 := positive_product M M hM hM
  have hdm := positive_product d m2 hd hm2
  have hmul := qmul_represents _ _ (incrementCode M) (realCode d) d m2 hd hm2
    (ofGaussian_represents _ _ hd) (ofGaussian_represents _ _ hm2)
  have hw := represents_rescale (gridWeight M) (incrementCode M) m2 d (ofGaussian_represents _ _ hm2)
  have hc : Γ ⊢[PRAAx] qmul (increment M i) (ofGaussian (realCode d) m2) ≐ gridWeight M := by
    apply canonical_unique _ _ (scale d (incrementCode M)) (d*m2) (qmul_canonical _ _) (ofGaussian_canonical _ _ hm2) hdm
    · apply represents_congr (.eqRefl _) ?_ (.eqRefl _) hmul
      apply equal_of_values <;>
        simp only [re_mul, im_mul, re_scale, im_scale, realCode, incrementCode, eval_re_code,
          eval_im_code, ZT.toZ_ofNat] <;> ipra_simps <;> ring
    · exact represents_congr (.eqRefl _) (GaussianRootAlgebra.equal_refl _) (mul_comm _ _) hw
  exact (qmul_congr (.eqRefl _) (factor_read M i hM)).eqTrans hc

/-- The true row minus the finite geometric approximation is its exact first omitted power. -/
theorem row_residual (M i P : PTm n) (hM : Γ ⊢[PRAAx] le one M) :
    Γ ⊢[PRAAx] qsub (increment M i) (approximateRow M i P) ≐
      qmul (increment M i) (power (ratio M i) P) := by
  let row := increment M i
  let s := geometricSum (ratio M i) P
  let r := qmul row (power (ratio M i) P)
  have hrow := ofGaussian_canonical (Γ := Γ) (incrementCode M) (denominator M i)
    (denominator_positive M i hM)
  have ha : Γ ⊢[PRAAx] approximateRow M i P ≐ qsub row r :=
    (qmul_congr (row_factor M i hM).eqSymm (.eqRefl s)).eqTrans
      ((qmul_associative row (qsub qone (ratio M i)) s).eqTrans
        ((qmul_congr (.eqRefl row) (GaussianRationalFiniteGeometric.finite (ratio M i) P)).eqTrans
          ((GaussianRationalRoundedPower.multiplication_difference row qone
              (power (ratio M i) P)).eqSymm.eqTrans
            (qsub_congr (qmul_one_right row hrow) (.eqRefl r)))))
  have he : Γ ⊢[PRAAx] qadd r (approximateRow M i P) ≐ row :=
    (qadd_congr (.eqRefl r) ha).eqTrans (GaussianRationalLinearProduct.add_sub_right r row hrow)
  exact (qsub_congr (he.eqSymm.eqTrans (qadd_commutative _ _)) (.eqRefl _)).eqTrans
    (qadd_sub_cancel _ _ (qmul_canonical _ _))

private theorem abscissa_bound (M i b : PTm n) (hM : Γ ⊢[PRAAx] le one M)
    (hb : Γ ⊢[PRAAx] le one b) (hi : Γ ⊢[PRAAx] le (b*i) M) :
    Γ ⊢[PRAAx] bounded (abscissa M i) one b := by
  have he : Γ ⊢[PRAAx] normSq (realCode i) ≐ i*i := by
    apply deriveNat
    simp only [normSq_eval, realCode, eval_re_code, eval_im_code, ZT.toZ_ofNat]
    ipra_simps
    ring
  apply bounded_of_cleared _ _ M one b hM hb (ofGaussian_represents _ _ hM)
  exact le_congr ((by ipra_ring : Γ ⊢[PRAAx] (b*i)*(b*i) ≐ (b*b)*(i*i)).eqTrans
    (congrMul (.eqRefl _) he.eqSymm)) (by ipra_ring) (le_mul_mono hi hi)

/-- The actual quadrature increment and the finite series differ by at most
`2 / (M * (b*b)^P)` when the abscissa is at most `1/b`. -/
theorem increment_error (M i b P : PTm n) (hM : Γ ⊢[PRAAx] le one M)
    (hb : Γ ⊢[PRAAx] le one b) (hi : Γ ⊢[PRAAx] le (b*i) M) :
    Γ ⊢[PRAAx] distanceBounded (increment M i) (approximateRow M i P)
      two (M*pw (b*b) P) := by
  let x := abscissa M i
  have hb2 := positive_product b b hb hb
  have hp := GaussianFactorBudget.power_positive (b*b) P hb2
  have hx := abscissa_bound M i b hM hb hi
  have hr : Γ ⊢[PRAAx] bounded (ratio M i) one (b*b) :=
    bounded_negative _ _ _ hb2
      (bound_congr (.eqRefl (qmul x x)) (one_mul one) (.eqRefl _)
        (bounded_product x x one b one b hb hb hx hx))
  have hpw : Γ ⊢[PRAAx] bounded (power (ratio M i) P) one (pw (b*b) P) :=
    bound_congr (.eqRefl _) (GaussianPolynomialPerturbation.one_power P) (.eqRefl _)
      (bounded_power _ _ _ P hb2 hr)
  exact bound_congr (row_residual M i P hM).eqSymm (by ipra_ring) (.eqRefl _)
    (bounded_product (increment M i) (power (ratio M i) P) two M one (pw (b*b) P) hM hp
      (GaussianArctangentCayleyExponentialStep.increment_bound M i hM) hpw)

/-- For the mesh of the partial quadrature at the endpoint `1/b`, every
index in the sampled prefix satisfies the arctangent row bound. -/
theorem reciprocal_grid_error (b N i P : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (hN : Γ ⊢[PRAAx] le one N) (hi : Γ ⊢[PRAAx] le i N) :
    Γ ⊢[PRAAx] distanceBounded (increment (b*N) i) (approximateRow (b*N) i P)
      two ((b*N)*pw (b*b) P) :=
  increment_error (b*N) i b P (positive_product b N hb hN) hb (mul_le_mul_left b hi)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CharacterArctanQuadratureBridge
