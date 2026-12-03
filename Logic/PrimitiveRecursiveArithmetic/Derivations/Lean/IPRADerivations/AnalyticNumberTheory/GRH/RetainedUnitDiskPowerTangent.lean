import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianPowers.GaussianRationalPowerDifference
import IPRADerivations.Analysis.Names.Arithmetic.GaussianNameArithmetic
import IPRADerivations.Analysis.RationalArithmetic.Scaling.GaussianRationalNaturalScale
import IPRADerivations.Analysis.Polynomials.Coefficients.GaussianRationalCoefficientScaling

/-! # Finite first-order power remainder for the exterior pole primitive -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedUnitDiskPowerTangent

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qadd qmul qzero canonical positive_product)
open GaussianRationalMetric (qsub bounded distanceBounded)
open GaussianRationalReciprocal (qone power power_zero power_succ power_canonical
  bounded_product bound_congr bounded_product_one_left)
open GaussianRationalPowerDifference (product_difference unit_disk_power_difference bounded_sum_same)
open GaussianRationalNaturalScale (natScale natScale_add natScale_one_canonical natScale_congr natScale_product)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr qsub_congr)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianReciprocalHorner (qmul_one_right qmul_associative)
open GaussianRationalCoefficientScaling (qmul_add)
open GaussianNameArithmetic (sum_difference)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

def tangent (u v k : PTm n) : PTm n :=
  qmul (qsub v u) (natScale (succ k) (power u k))

def remainder (u v k : PTm n) : PTm n :=
  qsub (qsub (power v (succ k)) (power u (succ k))) (tangent u v k)

ipra_subst tangent
ipra_subst remainder

private theorem mul_sub (c a b : PTm n) :
    Γ ⊢[PRAAx] qsub (qmul c a) (qmul c b) ≐ qmul c (qsub a b) :=
  GaussianRationalRoundedPower.multiplication_difference c a b

private theorem tangent_succ (u v k : PTm n) :
    Γ ⊢[PRAAx] tangent u v (succ k) ≐ qadd
      (qmul (qsub v u) (power u (succ k))) (qmul u (tangent u v k)) := by
  let δ := qsub v u
  let t := power u k
  let z := power u (succ k)
  have ds : Γ ⊢[PRAAx] natScale (succ (succ k)) z ≐ qadd z (natScale (succ k) z) :=
    (natScale_congr (succ_eq_add_one (succ k)) (.eqRefl z)).eqTrans
      ((natScale_add (succ k) one z).eqTrans
        ((GaussianReciprocalHorner.qadd_commutative _ _).eqTrans
          (qadd_congr (natScale_one_canonical z (power_canonical u (succ k))) (.eqRefl _))))
  have commute : Γ ⊢[PRAAx] qmul δ (natScale (succ k) z) ≐ qmul u (qmul δ (natScale (succ k) t)) := by
    have e : Γ ⊢[PRAAx] natScale (succ k) z ≐ qmul u (natScale (succ k) t) :=
      (natScale_congr (.eqRefl _) ((power_succ u k).eqTrans (qmul_commutative _ _))).eqTrans
        (natScale_product (succ k) u t).eqSymm
    exact (qmul_congr (.eqRefl δ) e).eqTrans ((qmul_associative δ u _).eqSymm.eqTrans
      ((qmul_congr (qmul_commutative δ u) (.eqRefl _)).eqTrans (qmul_associative u δ _)))
  exact (qmul_congr (.eqRefl δ) ds).eqTrans
    ((qmul_add δ _ _).eqTrans (qadd_congr (.eqRefl _) commute))

/-- Exact first-order remainder recurrence with one higher power. -/
theorem remainder_succ (u v k : PTm n) :
    Γ ⊢[PRAAx] remainder u v (succ k) ≐
      qadd (qmul (qsub v u) (qsub (power v (succ k)) (power u (succ k))))
        (qmul u (remainder u v k)) := by
  let a := power v (succ k)
  let b := power u (succ k)
  let δ := qsub v u
  let e := qsub a b
  have d : Γ ⊢[PRAAx] qsub (power v (succ (succ k))) (power u (succ (succ k))) ≐
      qadd (qmul δ a) (qmul u e) :=
    (qsub_congr ((power_succ v (succ k)).eqTrans (qmul_commutative a v))
      ((power_succ u (succ k)).eqTrans (qmul_commutative b u))).eqTrans (product_difference v u a b)
  exact (qsub_congr d (tangent_succ u v k)).eqTrans
    ((sum_difference (qmul δ a) (qmul δ b) (qmul u e) (qmul u (tangent u v k))).eqTrans
      (qadd_congr (mul_sub δ a b) (mul_sub u e (tangent u v k))))

private theorem remainder_zero (u v : PTm n)
    (hu : Γ ⊢[PRAAx] canonical u) (hv : Γ ⊢[PRAAx] canonical v) :
    Γ ⊢[PRAAx] remainder u v zero ≐ qzero := by
  have pu (x : PTm n) (h : Γ ⊢[PRAAx] canonical x) : Γ ⊢[PRAAx] power x one ≐ x :=
    (power_succ x zero).eqTrans ((qmul_congr (power_zero x) (.eqRefl x)).eqTrans
      ((qmul_commutative qone x).eqTrans (qmul_one_right x h)))
  have d : Γ ⊢[PRAAx] tangent u v zero ≐ qsub v u :=
    (qmul_congr (.eqRefl _) ((natScale_congr (.eqRefl one) (power_zero u)).eqTrans
      (natScale_one_canonical qone GaussianRationalSyntheticDivision.qone_canonical))).eqTrans
      (qmul_one_right _ (GaussianRationalMetric.qsub_canonical v u))
  exact (qsub_congr (qsub_congr (pu v hv) (pu u hu)) d).eqTrans
    (GaussianCoefficientNormOrder.qsub_self _)

def law (u v k A D : PTm n) : Fm PTm n :=
  bounded (remainder u v k) ((succ k)*(succ k)*(A*A)) (D*D)

ipra_subst law

private theorem step (u v k A D : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (hu : Γ ⊢[PRAAx] bounded u one one) (hv : Γ ⊢[PRAAx] bounded v one one)
    (h : Γ ⊢[PRAAx] distanceBounded v u A D) (ih : Γ ⊢[PRAAx] law u v k A D) :
    Γ ⊢[PRAAx] law u v (succ k) A D := by
  let C := (succ k)*(succ k)*(A*A)
  let E := D*D
  have de := positive_product _ _ hD hD
  have diff := unit_disk_power_difference v u A D (succ k) hD hv hu h
  have product := bounded_product _ _ _ _ _ _ hD hD h diff
  have old : Γ ⊢[PRAAx] bounded (qmul u (remainder u v k)) C E :=
    bound_congr (.eqRefl _) (one_mul _) (.eqRefl _) (bounded_product_one_left de hu ih)
  have both := bounded_sum_same _ _ _ _ _ de product old
  apply bound_congr (remainder_succ u v k).eqSymm (.eqRefl _) (.eqRefl _)
    (GaussianCoefficientNameBounds.bounded_radius_mono_same de ?_ both)
  dsimp only [C]
  ipra_le (𝔞 (succ k)+1)*𝔞 A^2

/-- The finite power increment differs from its tangent by at most
the squared degree times the squared actual Gaussian displacement. -/
theorem power_tangent_bound (u v k A D : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (huc : Γ ⊢[PRAAx] canonical u) (hvc : Γ ⊢[PRAAx] canonical v)
    (hu : Γ ⊢[PRAAx] bounded u one one) (hv : Γ ⊢[PRAAx] bounded v one one)
    (h : Γ ⊢[PRAAx] distanceBounded v u A D) :
    Γ ⊢[PRAAx] law u v k A D := by
  have all : Γ ⊢[PRAAx] .all (law (Syn.shift u) (Syn.shift v) (var 0) (Syn.shift A) (Syn.shift D)) := by
    ipra_qfind [subst_law]
    · have d := positive_product _ _ hD hD
      have z : Γ ⊢[PRAAx] bounded qzero zero (D*D) :=
        bound_congr (GaussianCoefficientNormOrder.qsub_self qzero) (.eqRefl _) (.eqRefl _)
          (GaussianRationalPowerDifference.distance_refl_zero qzero (D*D) d)
      exact bound_congr (remainder_zero u v huc hvc).eqSymm (.eqRefl _) (.eqRefl _)
        (GaussianCoefficientNameBounds.bounded_radius_mono_same d (zero_le _) z)
    · exact step _ _ _ _ _ (Order.shift_one_le hD).wk
        (by simpa only [Syn.shift,one,ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero] using
          (GaussianRationalMetric.shift_bounded_one hu).wk)
        (by simpa only [Syn.shift,one,ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero] using
          (GaussianRationalMetric.shift_bounded_one hv).wk)
        (GaussianRationalMetric.shift_distanceBounded h).wk Prf.hyp0
  simpa only [subst_law,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] using all.allE k

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedUnitDiskPowerTangent
