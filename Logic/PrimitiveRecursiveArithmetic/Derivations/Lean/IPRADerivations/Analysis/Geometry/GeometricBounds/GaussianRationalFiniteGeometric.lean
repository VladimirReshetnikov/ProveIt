import IPRADerivations.Analysis.Polynomials.Coefficients.GaussianRationalCoefficientScaling
import IPRADerivations.Analysis.Polynomials.RootFinding.Reconstruction.RootProducts.GaussianReconstructionRoots
import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianPowers.GaussianRationalRoundedPower
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.GaussianRationalFiniteSum

/-!
# The finite geometric series of Gaussian rationals

The sum starts at exponent zero and satisfies the exact residual identity
`(1-y) * S_N = 1-y^N` for every numerical ratio code, including zero.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianRationalFiniteGeometric

open_ipra
open GaussianRationalHorner (qadd qmul qzero)
open GaussianRationalMetric (qsub)
open GaussianRationalReciprocal (power power_succ power_zero power_canonical)
open GaussianRationalSyntheticDivision (qone qmul_congr qadd_congr qsub_congr)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianReciprocalHorner (qmul_one_right)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def body : PTm 2 := power (var 1) (var 0)

def geometricSum (y N : PTm n) : PTm n := GaussianRationalFiniteSum.sum body N y
ipra_subst geometricSum

@[simp] theorem body_at (y i : PTm n) : inst2 body i y = power y i := by
  simp only [body, inst2, GaussianRationalReciprocal.subst_power, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]

private theorem row (y i : PTm n) :
    Γ ⊢[PRAAx] qmul (qsub qone y) (power y i) ≐ qsub (power y i) (power y (succ i)) :=
  (qmul_commutative (qsub qone y) (power y i)).eqTrans
    ((GaussianRationalRoundedPower.multiplication_difference (power y i) qone y).eqSymm.eqTrans
      (qsub_congr (qmul_one_right _ (power_canonical y i)) (power_succ y i).eqSymm))

private def law (y N : PTm n) : Fm PTm n :=
  qmul (qsub qone y) (geometricSum y N) ≐ qsub qone (power y N)
ipra_subst law

private theorem zero_case (y : PTm n) : Γ ⊢[PRAAx] law y zero := by
  have hl : Γ ⊢[PRAAx] qmul (qsub qone y) (geometricSum y zero) ≐ qzero :=
    (qmul_congr (.eqRefl _) (GaussianRationalFiniteSum.sum_zero body y)).eqTrans
      (GaussianRationalSyntheticDivision.qmul_zero_right _)
  have hr := (qsub_congr (.eqRefl qone) (power_zero (Γ := Γ) y)).eqTrans
    (GaussianCoefficientNormOrder.qsub_self qone)
  exact hl.eqTrans hr.eqSymm

private theorem step (y N : PTm n) (ih : Γ ⊢[PRAAx] law y N) :
    Γ ⊢[PRAAx] law y (succ N) := by
  have hs : Γ ⊢[PRAAx] geometricSum y (succ N) ≐ qadd (geometricSum y N) (power y N) := by
    simpa only [geometricSum, body_at] using GaussianRationalFiniteSum.sum_succ (Γ := Γ) body N y
  exact (qmul_congr (.eqRefl _) hs).eqTrans
    ((GaussianRationalCoefficientScaling.qmul_add (qsub qone y) (geometricSum y N) (power y N)).eqTrans
      ((qadd_congr ih (row y N)).eqTrans (GaussianReconstructionRoots.difference_chain _ _ _)))

theorem finite (y N : PTm n) :
    Γ ⊢[PRAAx] qmul (qsub qone y) (geometricSum y N) ≐ qsub qone (power y N) := by
  have h : Γ ⊢[PRAAx] .all (law (Syn.shift y) (var 0)) := by
    ipra_qfind [subst_law]
    · exact zero_case y
    · exact step (Syn.shift y) (var 0) Prf.hyp0
  change Γ ⊢[PRAAx] law y N
  ipra_simpa_inst [subst_law] using h.allE N

end LeanProofs.IPRA.Analysis.GaussianRationalFiniteGeometric
