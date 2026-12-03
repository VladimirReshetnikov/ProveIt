import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianPowers.GaussianRationalRoundedPower
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.GaussianRationalSumAlgebra
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.GaussianRationalFiniteSum
import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianPowers.GaussianRationalPowerAlgebra
import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.PolynomialFactors.GaussianRationalLinearProduct
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianRationalLowerBounds

/-! # Power moments of a finite rational Gaussian orbit -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.Analysis.GaussianRationalOrbitMoments

open_ipra
open GaussianRationalHorner (canonical qadd qmul qzero ofGaussian)
open GaussianRationalMetric (qsub qnegative bounded)
open GaussianRationalReciprocal
  (qone power power_zero power_succ subst_power power_canonical bounded_product bound_congr)
open GaussianRationalSyntheticDivision
  (qmul_zero_right qzero_add qmul_congr qadd_congr qsub_congr qone_canonical)
open GaussianRationalFiniteSum (sum sum_zero sum_succ sum_canonical termsEqual sum_congr_bounded)
open GaussianRationalPowerAlgebra (qmul_commutative power_composition)
open GaussianRationalRoundedPower (multiplication_difference)
open GaussianRationalCoefficientScaling (qmul_add)
open GaussianRationalSumAlgebra (qadd_swap_tail)
open GaussianRationalLinearProduct (add_sub_right)
open GaussianReciprocalHorner (qmul_one_right)
open GaussianRationalLowerBounds (lower cancel_bounded_product)
open ComplexLogarithmRemainder (oneCode normSq_one)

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

/-- Bound the normalized orbit moment at its exact finite clock. -/
theorem orbit_moment_bound (z m j A D B : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hD : Γ ⊢[PRAAx] le one D) (hB : Γ ⊢[PRAAx] le one B)
    (hsep : Γ ⊢[PRAAx] lower (qsub (power z j) qone) one B)
    (hwrap : Γ ⊢[PRAAx] bounded (qsub (power (power z j) m) qone) A D) :
    Γ ⊢[PRAAx] bounded (orbitMoment z m j) (A*B) (m*D) := by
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
  have exactSum : Γ ⊢[PRAAx] sum momentBody m (pairT z j) ≐ powerSum (power z j) m :=
    GaussianRationalFiniteSum.sum_congr_bounded momentBody powerBody m (pairT z j) (power z j) rows
  have factor : Γ ⊢[PRAAx] bounded (ofGaussian oneCode m) one m :=
    GaussianRationalMetric.bounded_of_same_denominator hm (GaussianRationalHorner.ofGaussian_represents _ _ hm)
      (le_congr (normSq_one (Γ := Γ)).eqSymm (one_mul one).eqSymm (le_refl one))
  have total := bounded_product _ _ one m (A*B) D hm hD factor
    (bound_congr exactSum.eqSymm (.eqRefl _) (.eqRefl _)
      (power_sum_bound _ _ _ _ _ hD hB hsep hwrap))
  exact bound_congr (.eqRefl _) (one_mul _) (.eqRefl _) total

end LeanProofs.IPRA.Analysis.GaussianRationalOrbitMoments
