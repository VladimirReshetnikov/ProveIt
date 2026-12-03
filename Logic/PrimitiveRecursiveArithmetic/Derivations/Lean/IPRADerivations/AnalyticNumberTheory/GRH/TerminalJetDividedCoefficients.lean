import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Factorial-cleared finite convolution for jet residues

The derivative coordinate at a multi-index is its factorial times the
ordinary coefficient. In these coordinates the product is an integer
weighted finite convolution. The weights have an explicit degree bound,
and a coefficient ring map preserves the same finite formula.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalJetDividedCoefficients

open scoped BigOperators

noncomputable section

variable {σ R S : Type*} [Fintype σ] [DecidableEq σ] [CommSemiring R] [CommSemiring S]

/-- The product of the factorials in the actual derivative multi-index. -/
def indexFactorial (d : σ →₀ ℕ) : ℕ := ∏ j : σ, (d j).factorial

/-- The integer Leibniz coefficient for one antidiagonal term. -/
def jetLeibnizWeight (d a : σ →₀ ℕ) : ℕ := ∏ j : σ, (d j).choose (a j)

/-- The factorial-cleared coordinate of an actual multivariate power series. -/
def dividedJetCoefficient (F : MvPowerSeries σ R) (d : σ →₀ ℕ) : R :=
  (indexFactorial d : R) * F.coeff d

omit [DecidableEq σ] in
private theorem factorial_convolution_factor {d a b : σ →₀ ℕ} (h : a+b=d) :
    jetLeibnizWeight d a * indexFactorial a * indexFactorial b = indexFactorial d := by
  unfold jetLeibnizWeight indexFactorial
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  have hsum : a j + b j = d j := by simpa only [Finsupp.add_apply] using congrArg (fun e : σ →₀ ℕ => e j) h
  rw [← hsum]
  simpa using Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right (a j) (b j))

/-- The exact finite factorial-cleared product uses only the two prefixes
below the requested degree with explicitly bounded integer weights. -/
theorem dividedJetCoefficient_mul (F G : MvPowerSeries σ R) (d : σ →₀ ℕ) :
    dividedJetCoefficient (F*G) d =
      ∑ ab ∈ Finset.antidiagonal d,
        (jetLeibnizWeight d ab.1 : R) * dividedJetCoefficient F ab.1 * dividedJetCoefficient G ab.2 := by
  classical
  unfold dividedJetCoefficient
  rw [MvPowerSeries.coeff_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ab hab
  rw [← factorial_convolution_factor (Finset.mem_antidiagonal.mp hab), Nat.cast_mul, Nat.cast_mul]
  ac_rfl

omit [DecidableEq σ] in
/-- The integer weight of each finite summand fits in the explicit
power-of-two degree budget. -/
theorem jetLeibnizWeight_le (d a : σ →₀ ℕ) :
    jetLeibnizWeight d a ≤ 2 ^ d.degree := by
  unfold jetLeibnizWeight
  calc
    _ ≤ ∏ j : σ, 2 ^ d j := Finset.prod_le_prod' fun j _ => Nat.choose_le_two_pow _ _
    _ = _ := by
      rw [Finset.prod_pow_eq_pow_sum]
      congr 1
      symm
      unfold Finsupp.degree
      exact Finsupp.sum_fintype d (fun _ j => j) (fun _ => rfl)

/-- A residue ring map may be applied directly to the finite convolution
of the factorial-cleared input coefficients. -/
theorem map_dividedJetCoefficient_mul (φ : R →+* S) (F G : MvPowerSeries σ R) (d : σ →₀ ℕ) :
    φ (dividedJetCoefficient (F*G) d) =
      ∑ ab ∈ Finset.antidiagonal d, (jetLeibnizWeight d ab.1 : S) *
        φ (dividedJetCoefficient F ab.1) * φ (dividedJetCoefficient G ab.2) := by
  classical
  simp only [dividedJetCoefficient_mul, map_sum, map_mul, map_natCast]

end

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalJetDividedCoefficients
