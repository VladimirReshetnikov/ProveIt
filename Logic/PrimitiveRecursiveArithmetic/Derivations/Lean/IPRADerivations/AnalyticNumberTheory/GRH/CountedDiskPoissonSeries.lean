import IPRADerivations.Analysis.Trigonometry.Cyclic.ExponentialRoots.GaussianRationalOrbitMoments
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianRationalConjugation
import IPRADerivations.Analysis.Names.Arithmetic.GaussianNameArithmetic
import IPRADerivations.AnalyticNumberTheory.BlockChain

/-! # Finite Fourier approximation of the rational Poisson kernel

The symmetric geometric sum and its rational target are programs in
iPRA. The finite error comes from the single omitted geometric power
and its conjugate.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskPoissonSeries

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qadd qmul qzero)
open GaussianRationalMetric (qsub bounded distanceBounded)
open GaussianRationalSyntheticDivision (qadd_congr qsub_congr qmul_congr)
open GaussianRationalReciprocal
  (qone reciprocal power bound_congr bounded_power bounded_product_one_left)
open GaussianRationalLowerBounds (lower reciprocal_identity_of_lower)
open GaussianRationalOrbitMoments (powerBody powerSum telescope)
open GaussianRationalConjugation (point point_bound point_sub)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalRoundedPower (multiplication_difference)
open GaussianRationalPowerDifference (bounded_sum_same)
open GaussianReciprocalHorner (qmul_associative qmul_one_right)
open GaussianNameArithmetic (sum_difference sum_difference_cancel_right)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Code for the geometric target `1/(1-z)`. -/
def geometricValue (z : PTm n) : PTm n := qmul (reciprocal (qsub z qone)) (qsub qzero qone)

private def symmetricValue (a : PTm n) : PTm n := qsub (qadd a (point a)) qone

/-- Rational form `1/(1-z)+1/(1-conj(z))-1` of the Poisson kernel. -/
def kernelValue (z : PTm n) : PTm n := symmetricValue (geometricValue z)

/-- Both halves of the finite Fourier sum have degrees below `m`. -/
def finiteValue (z m : PTm n) : PTm n := symmetricValue (powerSum z m)

/-- Isolate the first omitted power before estimating any distances. -/
theorem geometric_error_identity (z m B : PTm n) (hB : Γ ⊢[PRAAx] le one B)
    (hgap : Γ ⊢[PRAAx] lower (qsub z qone) one B) :
    Γ ⊢[PRAAx] qsub (powerSum z m) (geometricValue z) ≐
      qmul (reciprocal (qsub z qone)) (power z m) := by
  let d := qsub z qone
  let r := reciprocal d
  let s := powerSum z m
  let p := power z m
  have inv : Γ ⊢[PRAAx] qmul r d ≐ qone :=
    (qmul_commutative r d).eqTrans (reciprocal_identity_of_lower d one B (le_refl one) hB hgap)
  have telescoped : Γ ⊢[PRAAx] qmul d s ≐ qsub p qone :=
    (qmul_commutative d s).eqTrans (telescope z m)
  have canceled : Γ ⊢[PRAAx] qmul r (qmul d s) ≐ s :=
    (qmul_associative r d s).eqSymm.eqTrans
      ((qmul_congr inv (.eqRefl s)).eqTrans ((qmul_commutative qone s).eqTrans
        (qmul_one_right s (GaussianRationalFiniteSum.sum_canonical powerBody m z))))
  have sumValue : Γ ⊢[PRAAx] s ≐ qmul r (qsub p qone) :=
    canceled.eqSymm.eqTrans (qmul_congr (.eqRefl r) telescoped)
  have inner : Γ ⊢[PRAAx] qsub (qsub p qone) (qsub qzero qone) ≐ p :=
    (sum_difference_cancel_right p qzero (GaussianRationalMetric.qnegative qone)).eqTrans
      (GaussianRationalReconstruction.qsub_zero_right p (GaussianRationalReciprocal.power_canonical z m))
  exact (qsub_congr sumValue (.eqRefl _)).eqTrans
    ((multiplication_difference r _ _).eqTrans (qmul_congr (.eqRefl r) inner))

private theorem symmetric_error (a b : PTm n) :
    Γ ⊢[PRAAx] qsub (symmetricValue a) (symmetricValue b) ≐
      qadd (qsub a b) (point (qsub a b)) := by
  change Γ ⊢[PRAAx] qsub (qadd (qadd a (point a)) (GaussianRationalMetric.qnegative qone))
      (qadd (qadd b (point b)) (GaussianRationalMetric.qnegative qone)) ≐ _
  exact (sum_difference_cancel_right _ _ _).eqTrans
    ((sum_difference a b (point a) (point b)).eqTrans
      (qadd_congr (.eqRefl _) (point_sub a b).eqSymm))

/-- If `|z| ≤ A/D` and `|1-z| ≥ 1/B`, the symmetric sum has
error at most `2 B (A/D)^m`. Both constants concern the actual
rational reciprocal and finite orbit power programs. -/
theorem finite_error (z m A D B : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (hB : Γ ⊢[PRAAx] le one B) (hz : Γ ⊢[PRAAx] bounded z A D)
    (hgap : Γ ⊢[PRAAx] lower (qsub z qone) one B) :
    Γ ⊢[PRAAx] distanceBounded (finiteValue z m) (kernelValue z)
      (two*(B*pw A m)) (pw D m) := by
  have hDm : Γ ⊢[PRAAx] le one (pw D m) := BlockChain.one_le_pw' hD m
  have tail : Γ ⊢[PRAAx] bounded (qsub (powerSum z m) (geometricValue z)) (B*pw A m) (pw D m) :=
    bound_congr (geometric_error_identity z m B hB hgap).eqSymm (.eqRefl _) (.eqRefl _)
      (bounded_product_one_left hDm
        (GaussianRationalLowerBounds.inverse_bound (qsub z qone) one B (le_refl one) hB hgap)
        (bounded_power z A D m hD hz))
  exact bound_congr (symmetric_error (powerSum z m) (geometricValue z)).eqSymm
    (by ipra_ring) (.eqRefl _)
    (bounded_sum_same _ _ _ _ _ hDm tail (point_bound _ _ _ hDm tail))

theorem actual_finite_poisson_series_error_closed :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 5
      ((le one (var 1) ⋏ le one (var 0) ⋏ bounded (var 4) (var 2) (var 1) ⋏
        lower (qsub (var 4) qone) one (var 0)) ⟶
        distanceBounded (finiteValue (var 4) (var 3)) (kernelValue (var 4))
          (two*(var 0*pw (var 2) (var 3))) (pw (var 1) (var 3))) :=
  closeUniv 5 (.impI (finite_error _ _ _ _ _ Prf.hyp0.andE₁ Prf.hyp0.andE₂.andE₁
    Prf.hyp0.andE₂.andE₂.andE₁ Prf.hyp0.andE₂.andE₂.andE₂))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskPoissonSeries
