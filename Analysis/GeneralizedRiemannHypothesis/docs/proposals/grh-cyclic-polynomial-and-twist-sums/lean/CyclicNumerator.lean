import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! A Horner form of the vector resolvent numerator. No inverse or eigenvalue
hypothesis is required. At a terminal index the residual vector b_N vanishes. -/
open Module
namespace SphericalDefect

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- Adding the next coefficient on the right of a monic polynomial. -/
def prefixValue (a : ℕ → F) (z : F) : ℕ → F
  | 0 => 1
  | j+1 => z * prefixValue a z j + a (j+1)

/-- Vector divided difference evaluated in Horner order. -/
def numerator (b : ℕ → V) (z : F) : ℕ → V
  | 0 => 0
  | j+1 => z • numerator b z j + b j

theorem telescope (U : End F V) (a : ℕ → F) (b : ℕ → V) (x : V)
    (first : b 0 = x)
    (step : ∀ j, U (b j) = b (j+1) - a (j+1) • x)
    (z : F) (j : ℕ) :
    z • numerator b z j - U (numerator b z j) = prefixValue a z j • x - b j := by
  induction j with
  | zero => simp [numerator, prefixValue, first]
  | succ j ih =>
    simp only [numerator, prefixValue, map_add, map_smul, step]
    rw [sub_eq_iff_eq_add] at ih
    rw [ih]
    module

/-- The normalized averages of the prefix vectors telescope into the
difference of the two scalar Hecke polynomials. -/
theorem averagedNumerator
    (a : ℕ → F) (b : ℕ → V) (L : V →ₗ[F] F) (q z : F) (N : ℕ)
    (mean0 : L (b 0) = 1)
    (mean : ∀ i, i ≤ N → (q^N - 1) * L (b i) = (q^(N-i) - 1) * a i)
    (j : ℕ) (hj : j ≤ N) :
    (q^N - 1) * (z * L (numerator b z j) + L (b j)) =
      q^(N-j) * prefixValue a (q*z) j - prefixValue a z j := by
  induction j with
  | zero => simp [numerator, prefixValue, mean0]
  | succ j ih =>
    have hj' : j ≤ N := Nat.le_of_succ_le hj
    have powers : q^(N-j) = q^(N-(j+1)) * q := by
      rw [← pow_succ]; congr 1; omega
    have h := ih hj'
    rw [powers] at h
    simp only [numerator, prefixValue, map_add, map_smul, smul_eq_mul]
    linear_combination z * h + mean (j+1) hj

/-- Scalar resolvent identity in cross-multiplied form. The argument needs
only a left inverse of zI-U, and the terminal vector is allowed to vanish. -/
theorem scalarResolvent
    (U R : End F V) (a : ℕ → F) (b : ℕ → V) (x : V) (L : V →ₗ[F] F) (q z : F) (N : ℕ)
    (inverse : ∀ v, R (z • v - U v) = v)
    (first : b 0 = x) (last : b N = 0) (normalized : L x = 1)
    (step : ∀ j, U (b j) = b (j+1) - a (j+1) • x)
    (mean : ∀ i, i ≤ N → (q^N - 1) * L (b i) = (q^(N-i) - 1) * a i) :
    prefixValue a (q*z) N =
      (1 + (q^N - 1) * z * L (R x)) * prefixValue a z N := by
  have h1 := congrArg R (telescope U a b x first step z N)
  rw [inverse, last, sub_zero, map_smul] at h1
  have h2 := averagedNumerator a b L q z N (first ▸ normalized) mean N le_rfl
  rw [last, h1, map_zero, add_zero, map_smul, smul_eq_mul, Nat.sub_self,
    pow_zero, one_mul] at h2
  linear_combination -h2

end SphericalDefect

#print axioms SphericalDefect.telescope

#print axioms SphericalDefect.averagedNumerator

#print axioms SphericalDefect.scalarResolvent
