import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianPowers.GaussianRationalRoundedPower
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.GaussianRationalSumAlgebra
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.GaussianRationalFiniteSum
import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianPowers.GaussianRationalPowerAlgebra
import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.PolynomialFactors.GaussianRationalLinearProduct
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianRationalLowerBounds

import IPRADerivations.Analysis.RationalArithmetic.Scaling.GaussianRationalDivisionByNatural
import IPRADerivations.Analysis.FiniteOperations.FiniteSums.GaussianUniformFiniteSumBound

/-! # Power moments of a finite rational Gaussian orbit -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.Analysis.GaussianRationalOrbitMoments

open_ipra
open GaussianRationalHorner (canonical qadd qmul qzero ofGaussian)
open GaussianRationalMetric (qsub qnegative bounded qnormSq)
open GaussianRationalReciprocal
  (qone power power_zero power_succ subst_power power_canonical bound_congr bounded_product)
open GaussianRationalSyntheticDivision
  (qmul_zero_right qzero_add qmul_congr qadd_congr qsub_congr qone_canonical)
open GaussianRationalFiniteSum (sum sum_zero sum_succ sum_canonical termsEqual sum_congr_bounded)
open GaussianRationalPowerAlgebra (qmul_commutative power_composition unit_power unit_bounded)
open GaussianRationalRoundedPower (multiplication_difference)
open GaussianRationalCoefficientScaling (qmul_add)
open GaussianRationalSumAlgebra (qadd_swap_tail)
open GaussianRationalLinearProduct (add_sub_right)
open GaussianReciprocalHorner (qmul_one_right qmul_associative)
open GaussianEuclideanDistanceName (fraction)
open GaussianUniformFiniteSumBound (summandsBounded uniform_sum_bound)
open GaussianRationalLowerBounds (lower cancel_bounded_product)
open ComplexLogarithmRemainder (oneCode)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def powerBody : PTm 2 := power (var 1) (var 0)

def powerSum (z m : PTm n) : PTm n := sum powerBody m z

ipra_subst powerSum

private theorem body_at (z i : PTm n) : inst2 powerBody i z = power z i := by
  simp only [powerBody, inst2, subst_power, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]

private def telescopeLaw (z m : PTm n) : Fm PTm n :=
  qmul (powerSum z m) (qsub z qone) ≐ qsub (power z m) qone

ipra_subst telescopeLaw

private theorem telescope_zero (z : PTm n) : Γ ⊢[PRAAx] telescopeLaw z zero := by
  have lhs : Γ ⊢[PRAAx] qmul (powerSum z zero) (qsub z qone) ≐ qzero :=
    (qmul_congr (GaussianRationalFiniteSum.sum_zero (Γ := Γ) powerBody z) (.eqRefl (qsub z qone))).eqTrans
      (GaussianRationalSyntheticDivision.qmul_zero_left (qsub z qone))
  have rhs : Γ ⊢[PRAAx] qsub (power z zero) qone ≐ qzero :=
    (qsub_congr (power_zero z) (.eqRefl _)).eqTrans
      (GaussianCoefficientNormOrder.qsub_self qone)
  exact lhs.eqTrans rhs.eqSymm

private theorem telescope_step (z m : PTm n) (ih : Γ ⊢[PRAAx] telescopeLaw z m) :
    Γ ⊢[PRAAx] telescopeLaw z (succ m) := by
  let p := power z m
  let w := qsub z qone
  have next : Γ ⊢[PRAAx] qmul p w ≐ qsub (power z (succ m)) p :=
    (multiplication_difference p z qone).eqSymm.eqTrans
      (qsub_congr (power_succ z m).eqSymm (qmul_one_right p (power_canonical _ _)))
  have step : Γ ⊢[PRAAx] powerSum z (succ m) ≐ qadd (powerSum z m) p := by
    have step := GaussianRationalFiniteSum.sum_succ (Γ := Γ) powerBody m z
    rw [body_at] at step
    exact step
  have join : Γ ⊢[PRAAx] qadd (qsub p qone) (qsub (power z (succ m)) p) ≐ qsub (power z (succ m)) qone :=
    (qadd_swap_tail p (qnegative qone) (qsub (power z (succ m)) p)).eqTrans
      (qadd_congr (add_sub_right p _ (power_canonical _ _)) (.eqRefl _))
  exact (qmul_congr step (.eqRefl w)).eqTrans
    ((qmul_commutative _ _).eqTrans ((qmul_add _ _ _).eqTrans
      ((qadd_congr ((qmul_commutative _ _).eqTrans ih)
        ((qmul_commutative _ _).eqTrans next)).eqTrans join)))

/-- The exact power sum telescopes using the literal successor of the
Gaussian power program. -/
theorem telescope (z m : PTm n) : Γ ⊢[PRAAx] telescopeLaw z m := by
  have all : Γ ⊢[PRAAx] .all (telescopeLaw (Syn.shift z) (var 0)) := by
    ipra_qfind [subst_telescopeLaw]
    · exact telescope_zero z
    · exact telescope_step _ _ Prf.hyp0
  simpa only [subst_telescopeLaw, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using all.allE m

/-- A bounded wrap defect and positive one-step separation give the
corresponding explicit bound on the full finite power sum. -/
theorem power_sum_bound (z m A D B : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (hB : Γ ⊢[PRAAx] le one B)
    (hsep : Γ ⊢[PRAAx] lower (qsub z qone) one B)
    (hwrap : Γ ⊢[PRAAx] bounded (qsub (power z m) qone) A D) :
    Γ ⊢[PRAAx] bounded (powerSum z m) (A*B) D :=
  cancel_bounded_product _ _ _ _ _ (sum_canonical _ _ _) hD hB hsep
    (bound_congr (telescope z m).eqSymm (.eqRefl _) (.eqRefl _) hwrap)

private theorem power_sum_unit_bound (z l : PTm n) (hz : Γ ⊢[PRAAx] qnormSq z ≐ fraction one one) :
    Γ ⊢[PRAAx] bounded (powerSum z l) l one := by
  have rows : Γ ⊢[PRAAx] summandsBounded powerBody l z one one := by
    refine .allI (.impI ?_)
    let Δ := lt (var 0) (Syn.shift l) :: Γ.map Fm.shift
    have unit : Δ ⊢[PRAAx] qnormSq (Syn.shift z) ≐ fraction one one := by
      simpa only [Syn.shift, GaussianRationalMetric.subst_qnormSq, GaussianEuclideanDistanceName.subst_fraction,
        ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] using (Order.shift_eq hz).wk
    change Δ ⊢[PRAAx] bounded (inst2 powerBody (var 0) (Syn.shift z)) (Syn.shift one) (Syn.shift one)
    have ones : Syn.shift (one : PTm n) = one := by
      simp only [Syn.shift, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
    rw [body_at, ones]
    exact unit_bounded _ (unit_power _ _ unit)
  exact bound_congr (.eqRefl _) (Common.mul_one_right l) (.eqRefl _)
    (uniform_sum_bound powerBody l z one one (le_refl one) rows)

/-- The complete orbit sum can use separation at a powered point.
Multiplying the two telescope identities trades the larger separation
for a short power sum whose norm is bounded by its length. -/
theorem power_sum_bound_at_power (z m l A D B : PTm n)
    (hz : Γ ⊢[PRAAx] qnormSq z ≐ fraction one one) (hD : Γ ⊢[PRAAx] le one D)
    (hB : Γ ⊢[PRAAx] le one B)
    (hsep : Γ ⊢[PRAAx] lower (qsub (power z l) qone) one B)
    (hwrap : Γ ⊢[PRAAx] bounded (qsub (power z m) qone) A D) :
    Γ ⊢[PRAAx] bounded (powerSum z m) (l*A*B) D := by
  let s := powerSum z m
  let t := powerSum z l
  let a := qsub z qone
  let e := qsub (power z m) qone
  have telescope_l : Γ ⊢[PRAAx] qmul t a ≐ qsub (power z l) qone := telescope z l
  have telescope_m : Γ ⊢[PRAAx] qmul s a ≐ e := telescope z m
  have product : Γ ⊢[PRAAx] qmul s (qsub (power z l) qone) ≐ qmul t e :=
    (qmul_congr (.eqRefl s) (telescope_l.eqSymm.eqTrans (qmul_commutative t a))).eqTrans
      ((qmul_associative s a t).eqSymm.eqTrans
        ((qmul_congr telescope_m (.eqRefl t)).eqTrans (qmul_commutative e t)))
  have caps := bounded_product t e l one A D (le_refl one) hD (power_sum_unit_bound z l hz) hwrap
  have transfer : Γ ⊢[PRAAx] bounded (qmul s (qsub (power z l) qone)) (l*A) D :=
    bound_congr product.eqSymm (.eqRefl _) (one_mul D) caps
  exact cancel_bounded_product s _ (l*A) D B (sum_canonical _ _ _) hD hB hsep transfer

def momentBody : PTm 2 := power (power (fstT (var 1)) (var 0)) (sndT (var 1))

/-- The jth moment of successive powers of one rational rotation. -/
def orbitMoment (z m j : PTm n) : PTm n :=
  qmul (ofGaussian oneCode m) (sum momentBody m (pairT z j))

private theorem moment_at (z i j : PTm n) :
    Γ ⊢[PRAAx] inst2 momentBody i (pairT z j) ≐ power (power z j) i := by
  simp only [momentBody, inst2, subst_power, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  have p : Γ ⊢[PRAAx] power (power (fstT (pairT z j)) i) (sndT (pairT z j)) ≐ power (power z i) j := by
    ipra_congr (power (power (var 0) (var 1)) (var 2) : PTm 3) with [fst_pair z j,.eqRefl i,snd_pair z j]
  have commute : Γ ⊢[PRAAx] power z (i*j) ≐ power z (j*i) := by
    ipra_congr (power (var 0) (var 1) : PTm 2) with [.eqRefl z,mul_comm i j]
  exact p.eqTrans ((power_composition z i j).eqTrans (commute.eqTrans (power_composition z j i).eqSymm))

/-- Read the orbit power sum by composing the actual powers in the opposite order. -/
theorem moment_power_sum (z m j : PTm n) : Γ ⊢[PRAAx]
    sum momentBody m (pairT z j) ≐ powerSum (power z j) m := by
  have rows : Γ ⊢[PRAAx] termsEqual momentBody powerBody m (pairT z j) (power z j) := by
    refine .allI (.impI ?_)
    let Δ := lt (var 0) (Syn.shift m) :: Γ.map Fm.shift
    have pairEq : Syn.shift (pairT z j) = pairT (Syn.shift z) (Syn.shift j) := by
      simp only [Syn.shift, subst_pairT]
    have powerEq : Syn.shift (power z j) = power (Syn.shift z) (Syn.shift j) := by
      simp only [Syn.shift, subst_power]
    change Δ ⊢[PRAAx] inst2 momentBody (var 0) (Syn.shift (pairT z j)) ≐
      inst2 powerBody (var 0) (Syn.shift (power z j))
    rw [pairEq, powerEq, body_at]
    exact moment_at _ _ _
  exact GaussianRationalFiniteSum.sum_congr_bounded momentBody powerBody m (pairT z j) (power z j) rows

/-- Bound the normalized orbit moment at its exact finite clock. -/
theorem orbit_moment_bound (z m j A D B : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hD : Γ ⊢[PRAAx] le one D) (hB : Γ ⊢[PRAAx] le one B)
    (hsep : Γ ⊢[PRAAx] lower (qsub (power z j) qone) one B)
    (hwrap : Γ ⊢[PRAAx] bounded (qsub (power (power z j) m) qone) A D) :
    Γ ⊢[PRAAx] bounded (orbitMoment z m j) (A*B) (m*D) := by
  exact GaussianRationalDivisionByNatural.division_bound _ (A*B) D m hm hD
    (bound_congr (moment_power_sum z m j).eqSymm (.eqRefl _) (.eqRefl _)
      (power_sum_bound _ _ _ _ _ hD hB hsep hwrap))

end LeanProofs.IPRA.Analysis.GaussianRationalOrbitMoments
