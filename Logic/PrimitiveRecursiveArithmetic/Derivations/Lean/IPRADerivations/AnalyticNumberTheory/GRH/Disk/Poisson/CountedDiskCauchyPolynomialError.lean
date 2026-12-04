import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Poisson.CountedDiskCauchyPolynomialMean
import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Poisson.CountedDiskPoissonPolynomialError

/-! # The paid evaluation by the actual finite Cauchy fold -/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskCauchyPolynomialError

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalHorner (evaluate qmul)
open GaussianRationalMetric (bounded distanceBounded subst_bounded)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianRationalRoundedPower (distance_mul_left)
open GaussianRationalRiemannRefinement (termsDistance sum_distance)
open GaussianRationalPowerExpansion (termBody term_body_at)
open GaussianBivariatePowerExpansion (evaluate_power_sum)
open GaussianBalancedRadiusSyntax (coefficient unit subst_unit unit_positive)
open GaussianInitialCoefficientBound (coefficient_bound initialBound subst_initialBound)
open GaussianRootSchedule (binaryLength binary_length_correct subst_binaryLength)
open GaussianRootAdequacySchedule (binary_power_budget)
open CountedDiskPoissonGeometricError (samples sampleCount paid_geometric_mean subst_samples subst_sampleCount)
open CountedDiskPoissonPolynomialError (coefficientBudget precision)
open CountedDiskCauchyPolynomialMean
  (polynomialMean mean_by_degree degreeBody degreeData degree_at subst_degreeData moment_geometric)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def depth (d : PTm n) : PTm n := binaryLength (succ d)
def orbitPrecision (d k : PTm n) : PTm n :=
  CountedDiskPoissonGeometricError.precision (depth d) (succ d) k

ipra_subst depth
ipra_subst orbitPrecision [CountedDiskPoissonGeometricError.precision]

def paidMean (C d w k : PTm n) : PTm n :=
  let a := depth d
  let r := precision C d k
  polynomialMean C (samples a (orbitPrecision d r)) (pairT w (succ d)) (sampleCount a)

private theorem coefficient_norm (C d i : PTm n) : Γ ⊢[PRAAx]
    bounded (coefficient C d i) (initialBound C (succ d)) one :=
  GaussianMonicResidualRadius.bounded_of_l1 _ _
    (coefficient_bound C (succ d) (monus d i) (Order.lt_succ_of_le (Common.monus_le_self d i)))

/-- Every mode of the original polynomial is reproduced on one exact
rational orbit with the requested error. -/
theorem paid_polynomial_mean (C d w k : PTm n)
    (hC : Γ ⊢[PRAAx] length C ≐ succ d) (hw : Γ ⊢[PRAAx] bounded w one one) :
    Γ ⊢[PRAAx] distanceBounded (paidMean C d w k) (evaluate C w) one (unit k) := by
  let a := depth d
  let r := precision C d k
  let S := samples a (orbitPrecision d r)
  let m := sampleCount a
  let v := pairT w (succ d)
  let x := degreeData C d S v m
  let y := GaussianRationalPowerExpansion.data C d w
  let B := initialBound C (succ d)
  have rows : Γ ⊢[PRAAx] termsDistance degreeBody termBody (succ d) x y B (unit r) := by
    refine .allI (.impI ?_)
    let Δ := lt (var 0) (Syn.shift (succ d)) :: Γ.map Fm.shift
    let A := Syn.shift C
    let D := Syn.shift d
    let W := Syn.shift w
    let R := Syn.shift r
    let P := depth D
    let T := samples P (orbitPrecision D R)
    let N := sampleCount P
    let U := initialBound A (succ D)
    let j : PTm (n+1) := var 0
    have slot : Δ ⊢[PRAAx] lt j (succ D) := by
      simpa only [Δ,D,j,Syn.shift,PTm.subst_succ] using (Prf.hyp0 : Δ ⊢[PRAAx] lt j (Syn.shift (succ d)))
    have wb : Δ ⊢[PRAAx] bounded W one one := by
      simpa only [W,Fm.shift,Syn.shift,subst_bounded,PTm.subst_zero,PTm.subst_succ] using hw.shift.wk
    have count : Δ ⊢[PRAAx] le (succ D) N :=
      le_trans (binary_length_correct _).andE₁
        (pw_le_pw_exp (Common.one_le_succ one) (le_succ_self P))
    have err := paid_geometric_mean P W j (succ D) R wb slot count
    have read := moment_geometric (Γ := Δ) P (orbitPrecision D R) W j (succ D)
    have err' := distance_congr read.eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _) err
    have weighted := distance_mul_left (le_refl one) (unit_positive R) (coefficient_norm A D j) err'
    have lhs := degree_at (Γ := Δ) A D T (pairT W (succ D)) N j
    have rhs := term_body_at (Γ := Δ) A D W j
    have paid := distance_congr lhs.eqSymm rhs.eqSymm (Common.mul_one_right U) (one_mul _) weighted
    simpa only [Δ,x,y,a,r,S,m,v,B,A,D,W,R,P,T,N,U,j,Syn.shift,subst_pairT,subst_degreeData,
      subst_samples,subst_sampleCount,subst_depth,subst_orbitPrecision,subst_unit,subst_initialBound,
      GaussianRationalPowerExpansion.subst_data,PTm.subst_succ] using paid
  have bound := sum_distance degreeBody termBody (succ d) x y B (unit r) (unit_positive r) rows
  have read := distance_congr (mean_by_degree C d S v m hC).eqSymm
    (evaluate_power_sum C d w hC).eqSymm (.eqRefl _) (.eqRefl _) bound
  exact distance_radius_mono _ _ _ _ _ _ (unit_positive r) (unit_positive k)
    (le_congr (.eqRefl _) (one_mul _).eqSymm (binary_power_budget (coefficientBudget C d) k)) read

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskCauchyPolynomialError
