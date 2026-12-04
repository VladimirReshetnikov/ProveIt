import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Poisson.CountedDiskPoissonGeometricError
import IPRADerivations.Analysis.Polynomials.RootFinding.Descent.Monic.GaussianMonicResidualRadius

/-! # A uniform norm bound for the finite Cauchy kernel -/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskCauchyKernel

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qadd qmul qzero subst_qmul)
open GaussianRationalSyntheticDivision (qadd_congr)
open GaussianRationalMetric (bounded qnormSq subst_bounded)
open GaussianEuclideanDistanceName (fraction)
open GaussianRationalOrbitMoments (powerBody powerSum subst_powerSum)
open GaussianRationalReciprocal (qone power power_zero power_succ subst_power
  bound_congr qone_bounded bounded_sum bounded_product_one_right)
open LeanProofs.IPRA (shiftBody inst2_shiftBody)
open GaussianRationalFiniteSum (sum sum_shift_first
  multiplyBody multiply_body_at sum_multiply sum_congr_bounded)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalConjugation (point point_bound subst_point)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem power_at (z j : PTm n) : inst2 powerBody j z = power z j := by
  simp only [powerBody, inst2, subst_power, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]

/-- Read the original power prefix as one plus the argument times the preceding prefix. -/
theorem power_sum_step (z m : PTm n) : Γ ⊢[PRAAx]
    powerSum z (succ m) ≐ qadd qone (qmul z (powerSum z m)) := by
  have tail : Γ ⊢[PRAAx] sum (shiftBody powerBody) m z ≐ sum (multiplyBody powerBody) m (pairT z z) := by
    refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
    let Δ := lt (var 0) (Syn.shift m) :: Γ.map Fm.shift
    let Z := Syn.shift z
    have lhs : Δ ⊢[PRAAx] inst2 (shiftBody powerBody) (var 0) Z ≐
        qmul Z (power Z (var 0)) := by
      simpa only [inst2_shiftBody, power_at] using
        (power_succ (Γ := Δ) Z (var 0)).eqTrans (qmul_commutative _ _)
    have rhs : Δ ⊢[PRAAx] inst2 (multiplyBody powerBody) (var 0) (pairT Z Z) ≐
        qmul Z (power Z (var 0)) := by
      simpa only [power_at] using multiply_body_at (Γ := Δ) powerBody Z (var 0) Z
    simpa only [Δ,Z,Syn.shift,subst_pairT] using lhs.eqTrans rhs.eqSymm
  exact (sum_shift_first powerBody m z).eqTrans
    (qadd_congr (by simpa only [power_at] using power_zero (Γ := Γ) z)
      (tail.eqTrans (sum_multiply powerBody z m z)))

private theorem bound_step (z m : PTm n) (hz : Γ ⊢[PRAAx] bounded z (num 14) (num 15))
    (hm : Γ ⊢[PRAAx] bounded (powerSum z m) (num 15) one) :
    Γ ⊢[PRAAx] bounded (powerSum z (succ m)) (num 15) one := by
  have hD : Γ ⊢[PRAAx] le one (num 15) := Common.one_le_succ (num 14)
  have product := bounded_product_one_right hD hz hm
  have scaled := bounded_sum _ _ one one (num 14*num 15) (num 15) (le_refl one) hD qone_bounded product
  have atRadius : Γ ⊢[PRAAx] bounded (qadd qone (qmul z (powerSum z m))) (num 15) one :=
    GaussianCoefficientNameBounds.bounded_radius_mono _ _ _ _ _
      (GaussianRationalHorner.positive_product _ _ (le_refl one) hD) (le_refl one)
      (le_congr (by ipra_ring) (by ipra_ring) (le_refl (num 225))) scaled
  exact bound_congr (power_sum_step z m).eqSymm (.eqRefl _) (.eqRefl _) atRadius

/-- Every finite kernel prefix has norm at most fifteen on the original inward radius. -/
theorem prefix_bound (z m : PTm n) (hz : Γ ⊢[PRAAx] bounded z (num 14) (num 15)) :
    Γ ⊢[PRAAx] bounded (powerSum z m) (num 15) one := by
  have hShift : Γ.map Fm.shift ⊢[PRAAx] bounded (Syn.shift z) (num 14) (num 15) := by
    simpa only [Fm.shift,Syn.shift,subst_bounded,PTm.subst_num] using hz.shift
  have all : Γ ⊢[PRAAx] .all (bounded (powerSum (Syn.shift z) (var 0)) (num 15) one) := by
    ipra_qfind (le_QF _ _) [subst_bounded,subst_powerSum,PTm.subst_num]
    · exact bound_congr (GaussianRationalFiniteSum.sum_zero _ _).eqSymm (.eqRefl _) (.eqRefl _)
        (GaussianMonicResidualRadius.zero_bounded _ _ (le_refl one))
    · exact bound_step _ _ hShift.wk Prf.hyp0
  ipra_simpa_inst [subst_bounded,subst_powerSum,PTm.subst_num,PTm.subst_succ,PTm.subst_zero] using all.allE m

def weight (w z m : PTm n) : PTm n := powerSum (qmul w (point z)) m
ipra_subst weight

theorem weight_bound (w z m : PTm n) (hw : Γ ⊢[PRAAx] bounded w (num 14) (num 15))
    (hz : Γ ⊢[PRAAx] qnormSq z ≐ fraction one one) :
    Γ ⊢[PRAAx] bounded (weight w z m) (num 15) one := by
  have product := bounded_product_one_right (Common.one_le_succ (num 14)) hw
    (point_bound z one one (le_refl one) (GaussianRationalPowerAlgebra.unit_bounded z hz))
  exact prefix_bound _ m (bound_congr (.eqRefl _) (Common.mul_one_right _) (.eqRefl _) product)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskCauchyKernel
