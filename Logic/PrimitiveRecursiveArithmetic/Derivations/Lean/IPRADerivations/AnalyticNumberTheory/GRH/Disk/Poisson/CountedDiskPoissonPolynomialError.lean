import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Poisson.CountedDiskPoissonPolynomialMean
import IPRADerivations.Analysis.Polynomials.RootFinding.Adequacy.GaussianRootAdequacySchedule
import IPRADerivations.Analysis.Polynomials.Coefficients.Norms.GaussianInitialCoefficientBound

/-! # The paid polynomial Poisson mean on one actual circle -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskPoissonPolynomialError

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalHorner (evaluate qmul)
open GaussianRationalMetric (bounded distanceBounded subst_bounded)
open GaussianRationalMetric (subst_distanceBounded)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianRationalRoundedPower (distance_mul_left)
open GaussianRationalRiemannRefinement (termsDistance sum_distance)
open GaussianRationalPowerExpansion (termBody term_body_at)
open GaussianBivariatePowerExpansion (powerSum evaluate_power_sum)
open GaussianBalancedRadiusSyntax (coefficient unit subst_unit unit_positive)
open GaussianInitialCoefficientBound (coefficient_bound initialBound subst_initialBound)
open GaussianRootSchedule (binaryLength)
open GaussianRootAdequacySchedule (binary_power_budget)
open CountedDiskPoissonKernelMean
  (commonMean common_mean_error query subst_query meanSamples meanCount subst_meanSamples subst_meanCount)
open CountedDiskPoissonPolynomialMean (polynomialMean mean_by_degree degreeBody degreeData degree_at subst_degreeData)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def coefficientBudget (C d : PTm n) : PTm n := succ d*initialBound C (succ d)
ipra_subst coefficientBudget

/-- Pay the coefficient magnitudes and the number of evaluated degrees
at one common orbit precision. -/
def precision (C d k : PTm n) : PTm n := k+binaryLength (coefficientBudget C d)
ipra_subst precision

def paidMean (C d v k : PTm n) : PTm n :=
  polynomialMean C (meanSamples d (precision C d k)) v (meanCount d (precision C d k))

private theorem coefficient_norm (C d i : PTm n) :
    Γ ⊢[PRAAx] bounded (coefficient C d i) (initialBound C (succ d)) one :=
  GaussianMonicResidualRadius.bounded_of_l1 _ _
    (coefficient_bound C (succ d) (monus d i) (Order.lt_succ_of_le (Common.monus_le_self d i)))

/-- The actual kernel-weighted polynomial fold reproduces the original
Horner value with the requested dyadic accuracy. -/
theorem paid_polynomial_mean (C d v k : PTm n)
    (hC : Γ ⊢[PRAAx] length C ≐ succ d) (hv : Γ ⊢[PRAAx] bounded v (num 12) one) :
    Γ ⊢[PRAAx] distanceBounded (paidMean C d v k) (evaluate C (query v)) one (unit k) := by
  let K := precision C d k
  let S := meanSamples d K
  let m := meanCount d K
  let x := degreeData C d S v m
  let y := GaussianRationalPowerExpansion.data C d (query v)
  let B := initialBound C (succ d)
  have rows : Γ ⊢[PRAAx] termsDistance degreeBody termBody (succ d) x y B (unit K) := by
    refine .allI (.impI ?_)
    let Δ := lt (var 0) (Syn.shift (succ d)) :: Γ.map Fm.shift
    let A := Syn.shift C
    let D := Syn.shift d
    let V := Syn.shift v
    let r := Syn.shift K
    let T := meanSamples D r
    let N := meanCount D r
    let U := initialBound A (succ D)
    let j : PTm (n+1) := var 0
    have slot : Δ ⊢[PRAAx] lt j (succ D) := by
      simpa only [Δ, D, j, Syn.shift, ConciseIPRA.PTm.subst_succ] using (Prf.hyp0 : Δ ⊢[PRAAx] lt j (Syn.shift (succ d)))
    have vb : Δ ⊢[PRAAx] bounded V (num 12) one := by
      simpa only [V, Fm.shift, Syn.shift, subst_bounded, PTm.subst_num,
        ConciseIPRA.PTm.subst_zero, ConciseIPRA.PTm.subst_succ] using hv.shift.wk
    have err := common_mean_error V j D r vb (Order.le_of_lt_succ slot)
    have weighted := distance_mul_left (le_refl one) (unit_positive r) (coefficient_norm A D j) err
    have lhs := degree_at (Γ := Δ) A D T V N j
    have rhs := term_body_at (Γ := Δ) A D (query V) j
    have paid := distance_congr lhs.eqSymm rhs.eqSymm (Common.mul_one_right U) (one_mul _) weighted
    simpa only [Δ, x, y, S, m, B, A, D, V, r, T, N, U, j, Syn.shift, subst_degreeData, subst_meanSamples,
      subst_meanCount, subst_query, subst_unit, subst_initialBound, GaussianRationalPowerExpansion.subst_data,
      ConciseIPRA.PTm.subst_succ] using paid
  have bound := sum_distance degreeBody termBody (succ d) x y B (unit K) (unit_positive K) rows
  have read := distance_congr (mean_by_degree C d S v m hC).eqSymm
    (evaluate_power_sum C d (query v) hC).eqSymm (.eqRefl _) (.eqRefl _) bound
  exact distance_radius_mono _ _ _ _ _ _ (unit_positive K) (unit_positive k)
    (le_congr (.eqRefl _) (one_mul _).eqSymm (binary_power_budget (coefficientBudget C d) k)) read

theorem actual_paid_polynomial_mean_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 4
    ((length (var 3) ≐ succ (var 2) ⋏ bounded (var 1) (num 12) one) ⟶
      distanceBounded (paidMean (var 3) (var 2) (var 1) (var 0))
        (evaluate (var 3) (query (var 1))) one (unit (var 0))) :=
  closeUniv 4 (.impI (paid_polynomial_mean _ _ _ _ Prf.hyp0.andE₁ Prf.hyp0.andE₂))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskPoissonPolynomialError
