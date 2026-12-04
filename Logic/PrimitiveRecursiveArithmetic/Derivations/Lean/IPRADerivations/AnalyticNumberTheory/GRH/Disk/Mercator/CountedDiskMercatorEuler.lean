import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Mercator.CountedDiskMercatorPolynomial
import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Poisson.CountedDiskPoissonSeries
import IPRADerivations.Analysis.Polynomials.Taylor.GaussianRational.GaussianRationalPolynomialEulerSlope
import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianPowers.GaussianRationalParityPower

/-! # The finite Mercator Euler derivative is the literal alternating geometric sum -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskMercatorEuler

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianRationalHorner (qadd qmul qzero evaluate ofGaussian ofGaussian_canonical ofGaussian_represents
  positive_product represents_congr canonical_unique qmul_canonical)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr qzero_add qmul_zero_left)
open GaussianRationalNaturalScale (natScale natScale_canonical natScale_represents)
open GaussianRationalMetric (qnegative qsub subst_qnegative)
open GaussianRationalSyntheticDivision (qone)
open GaussianReciprocalHorner (qmul_associative)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalReciprocal (power)
open GaussianRationalParityPower (weighted_negative_power)
open GaussianRationalEulerCoefficients (euler euler_entry_exponent euler_length euler_constant parityPoint subst_euler)
open GaussianRationalPolynomialEulerSlope (euler_slope)
open GaussianRationalFirstOrderPolynomial (slope)
open GaussianRationalCoefficientScaling (qmul_add)
open GaussianRationalOrbitMoments (powerSum powerBody subst_powerSum telescope)
open GaussianRationalFiniteSum (sum subst_sum)
open GaussianRationalPowerExpansion (termBody term_body_at)
open GaussianBivariatePowerExpansion (evaluate_power_sum)
open GaussianFiniteLogarithmPolynomial (polynomial polynomial_positive_coefficient coefficient
  coefficient_represents signNumerator subst_polynomial)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem weighted_coefficient (j : PTm n) : Γ ⊢[PRAAx] natScale (succ j) (coefficient j) ≐ parityPoint j := by
  let a := signNumerator j
  let D := succ j
  have hD : Γ ⊢[PRAAx] le one D := Common.one_le_succ j
  have original := natScale_represents D (coefficient j) a D hD (coefficient_represents j)
  have target := GaussianRationalHorner.represents_rescale (Γ := Γ) (parityPoint j) a one D
    (ofGaussian_represents _ _ (le_refl one))
  exact canonical_unique _ _ (ComplexLogarithmRemainder.scale D a) D
    (natScale_canonical _ _) (ofGaussian_canonical _ _ (le_refl one)) hD original
    (represents_congr (.eqRefl _) (GaussianRootAlgebra.equal_refl _) (one_mul D) target)

theorem weighted_entry (d j : PTm n) (hj : Γ ⊢[PRAAx] lt j d) : Γ ⊢[PRAAx]
    entry (euler (polynomial d) d) (monus d (succ j)) ≐ parityPoint j :=
  (euler_entry_exponent _ _ _ hj).eqTrans
    ((GaussianRationalNaturalScale.natScale_congr (.eqRefl _) (polynomial_positive_coefficient d j hj)).eqTrans
      (weighted_coefficient j))

private def prefixLaw (d w m : PTm n) : Fm PTm n := le m d ⟶
  sum termBody (succ m) (GaussianRationalPowerExpansion.data (euler (polynomial d) d) d w) ≐
    qmul (powerSum (qnegative w) m) w

ipra_subst prefixLaw

private theorem prefix_zero (d w : PTm n) : Γ ⊢[PRAAx] prefixLaw d w zero := by
  refine .impI ?_
  let Δ := le zero d :: Γ
  let C := euler (polynomial d) d
  let X := GaussianRationalPowerExpansion.data C d w
  have head : Δ ⊢[PRAAx] GaussianBalancedRadiusSyntax.coefficient C d zero ≐ qzero :=
    (entry_congr (.eqRefl C) (monus_zero d)).eqTrans (euler_constant _ _)
  have row := (term_body_at (Γ := Δ) C d w zero).eqTrans
    ((qmul_congr head (.eqRefl _)).eqTrans (qmul_zero_left _))
  exact (GaussianRationalFiniteSum.sum_succ termBody zero X).eqTrans
    ((qadd_congr (GaussianRationalFiniteSum.sum_zero _ _) row).eqTrans
      ((qzero_add _ (ofGaussian_canonical _ _ (le_refl one))).eqTrans
        ((qmul_congr (GaussianRationalFiniteSum.sum_zero powerBody (qnegative w)) (.eqRefl _)).eqTrans
          (qmul_zero_left _)).eqSymm))

private theorem right_distributes (a b w : PTm n) : Γ ⊢[PRAAx]
    qadd (qmul a w) (qmul b w) ≐ qmul (qadd a b) w :=
  (qadd_congr (qmul_commutative a w) (qmul_commutative b w)).eqTrans
    ((qmul_add w a b).eqSymm.eqTrans (qmul_commutative w (qadd a b)))

private theorem prefix_succ (d w m : PTm n) (ih : Γ ⊢[PRAAx] prefixLaw d w m) :
    Γ ⊢[PRAAx] prefixLaw d w (succ m) := by
  refine .impI ?_
  let Δ := le (succ m) d :: Γ
  let C := euler (polynomial d) d
  let X := GaussianRationalPowerExpansion.data C d w
  let z := qnegative w
  have hm : Δ ⊢[PRAAx] lt m d := Prf.hyp0
  have before := ih.wk.impE (le_of_lt hm)
  have row := (term_body_at (Γ := Δ) C d w (succ m)).eqTrans
    ((qmul_congr (weighted_entry d m hm) (.eqRefl _)).eqTrans (weighted_negative_power w m).eqSymm)
  have p : inst2 powerBody m z = power z m := by
    simp [powerBody, inst2]
  have after : Δ ⊢[PRAAx] powerSum z (succ m) ≐ qadd (powerSum z m) (power z m) := by
    simpa only [powerSum, p] using GaussianRationalFiniteSum.sum_succ (Γ := Δ) powerBody m z
  exact (GaussianRationalFiniteSum.sum_succ termBody (succ m) X).eqTrans
    ((qadd_congr before row).eqTrans
      ((right_distributes (powerSum z m) (power z m) w).eqTrans (qmul_congr after.eqSymm (.eqRefl _))))

/-- The actual synthetic slope times the input is a finite geometric
sum with the original alternating signs and the exact declared cutoff. -/
theorem euler_value (d w : PTm n) : Γ ⊢[PRAAx]
    qmul w (slope (polynomial d) w d) ≐ qmul (powerSum (qnegative w) d) w := by
  have all : Γ ⊢[PRAAx] .all (prefixLaw (Syn.shift d) (Syn.shift w) (var 0)) := by
    ipra_qfind (⟨le_QF _ _, trivial⟩) [subst_prefixLaw]
    · exact prefix_zero d w
    · exact prefix_succ _ _ _ Prf.hyp0
  have gate : Γ ⊢[PRAAx] prefixLaw d w d := by
    simpa only [subst_prefixLaw, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using all.allE d
  exact (euler_slope (polynomial d) d w).eqSymm.eqTrans
    ((evaluate_power_sum _ _ _ (euler_length _ _)).eqTrans (.impE gate (le_refl _)))

/-- The actual finite geometric residual of the Euler derivative.
The original polynomial, truncation and synthetic slope are unchanged. -/
theorem euler_residual (d w : PTm n) : Γ ⊢[PRAAx]
    qmul (qsub (qnegative w) qone) (qmul w (slope (polynomial d) w d)) ≐
      qmul (qsub (power (qnegative w) d) qone) w := by
  let z := qnegative w
  let a := qsub z qone
  let b := powerSum z d
  exact (qmul_congr (.eqRefl a) (euler_value d w)).eqTrans
    ((qmul_associative a b w).eqSymm.eqTrans
      (qmul_congr ((qmul_commutative a b).eqTrans (telescope z d)) (.eqRefl w)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskMercatorEuler
