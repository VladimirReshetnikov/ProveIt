import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
Algebraic identities for the primary factors in Green's Hall class functions.
The implementation uses finite sums in a commutative ring. Its parameters may
also belong to a ring with a square-zero element.  The Gaussian recurrence is
the count obtained by projecting a subspace modulo a fixed line.
-/

namespace GreenKernel

open Finset

variable {R : Type*} [CommRing R]

/-- Gaussian coefficients. For a vector space over a field with Q elements,
a j-space containing a specified line contributes one (j-1)-space downstairs.
Every j-space downstairs has Q^j possible lifts disjoint from the line. -/
def gaussian (Q : R) : ℕ → ℕ → R
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | r + 1, j + 1 => Q ^ (j + 1) * gaussian Q r (j + 1) + gaussian Q r j

@[simp] theorem gaussian_zero (Q : R) (r : ℕ) : gaussian Q r 0 = 1 := by
  cases r <;> rfl

theorem gaussian_of_lt (Q : R) {r j : ℕ} (h : r < j) : gaussian Q r j = 0 := by
  induction r generalizing j with
  | zero => cases j <;> simp_all [gaussian]
  | succ r ih =>
    cases j with
    | zero => omega
    | succ j => simp [gaussian, ih (show r < j by omega), ih (show r < j + 1 by omega)]

/-- The Möbius value of a semisimple primary module of length j. -/
def weight (Q : R) : ℕ → R
  | 0 => 1
  | j + 1 => -(Q ^ j) * weight Q j

/-- The cross term is the cardinality of Hom between two copies of the
isotypic simple module of respective multiplicities a and b. -/
theorem weight_add (Q : R) (a b : ℕ) :
    weight Q (a + b) = weight Q a * weight Q b * Q ^ (a * b) := by
  induction b with
  | zero => simp [weight]
  | succ b ih =>
    rw [Nat.add_succ, weight, weight, ih, pow_add, Nat.mul_succ, pow_add]
    ring

def moment (Q z : R) (r : ℕ) : R :=
  ∑ j ∈ range (r + 1), gaussian Q r j * weight Q j * z ^ j

theorem moment_succ (Q z : R) (r : ℕ) :
    moment Q z (r + 1) = (1 - z) * moment Q (Q*z) r := by
  let t (j : ℕ) := gaussian Q r j * weight Q j * (Q * z) ^ j
  have ha (j : ℕ) :
      gaussian Q (r+1) (j+1) * weight Q (j+1) * z^(j+1) =
        t (j+1) - z * t j := by
    simp only [gaussian, weight, t, mul_pow, pow_succ]
    ring
  have hshift : (∑ j ∈ range (r+1), t (j+1)) + t 0 =
        ∑ j ∈ range (r+1), t j := by
    rw [← sum_range_succ', sum_range_succ]
    simp [t, gaussian_of_lt]
  have hzero : t 0 = 1 := by simp [t, weight]
  change (∑ j ∈ range ((r+1)+1), gaussian Q (r+1) j * weight Q j * z^j) =
    (1-z) * ∑ j ∈ range (r+1), t j
  rw [sum_range_succ', sum_congr rfl (fun j _ => ha j), sum_sub_distrib, ← mul_sum]
  simp only [gaussian_zero, weight, pow_zero, mul_one]
  rw [hzero] at hshift
  linear_combination hshift

/-- Signed Gaussian binomial identity; works also in complex dual numbers. -/
theorem moment_eq_prod (Q z : R) (r : ℕ) :
    moment Q z r = ∏ j ∈ range r, (1 - Q^j * z) := by
  induction r generalizing z with
  | zero => simp [moment, weight]
  | succ r ih =>
    rw [moment_succ, ih, prod_range_succ']
    simp only [pow_zero, one_mul, pow_succ, mul_assoc]
    exact mul_comm _ _

/-- Successor form at a square-zero mark.  It extracts the coefficient of the
mark without constructing a polynomial ring, including in characteristic two. -/
theorem marked_moment (Q e x : R) (he : e*e=0) (r : ℕ) :
    moment Q (1+e*x) (r+1) = -e*x * ∏ j ∈ range r, (1-Q^(j+1)) := by
  rw [moment_eq_prod, prod_range_succ']
  simp only [pow_zero, one_mul, sub_add_cancel_left]
  induction r with
  | zero => simp
  | succ r ih =>
    rw [prod_range_succ, prod_range_succ]
    have h : -(e*x) * (1-Q^(r+1) * (1+e*x)) = -(e*x) * (1-Q^(r+1)) := by
      linear_combination (Q^(r+1) * x^2) * he
    linear_combination (1-Q^(r+1))*ih +
      (∏ j ∈ range r, (1-Q^(j+1) * (1+e*x))) * h

/-- Two distinct nonempty primary factors annihilate one another. -/
theorem mixed_moment (Q₁ Q₂ e x y : R) (he : e*e=0) (r s : ℕ) :
    moment Q₁ (1+e*x) (r+1) * moment Q₂ (1+e*y) (s+1) = 0 := by
  rw [marked_moment Q₁ e x he, marked_moment Q₂ e y he]
  linear_combination (x*y*(∏ j ∈ range r, (1-Q₁^(j+1))) *
    (∏ j ∈ range s, (1-Q₂^(j+1)))) * he

/-- The prime-to-characteristic part of the general linear group order. -/
def flagFactor (Q : R) (r : ℕ) : R :=
  ∏ i ∈ range r, (Q^(i+1) - 1)

private theorem flag_succ (Q : R) (n : ℕ) :
    flagFactor Q (n+1) = flagFactor Q n * (Q^(n+1)-1) := prod_range_succ ..

private theorem gaussian_self (Q : R) (r : ℕ) : gaussian Q r r = 1 := by
  induction r with
  | zero => rfl
  | succ r ih => simp [gaussian, gaussian_of_lt, ih]

/-- The Grassmannian count multiplied by the two block factors is the factor
in the total rank.  This is the cancellation in evaluating a homogeneous
Hall product at the identity; no division hypothesis on Q is needed here. -/
theorem grassmann_flag (Q : R) (a b : ℕ) :
    gaussian Q (a+b) a * flagFactor Q a * flagFactor Q b = flagFactor Q (a+b) := by
  induction a generalizing b with
  | zero => simp [flagFactor]
  | succ a iha =>
    induction b with
    | zero => simp [gaussian_self, flagFactor]
    | succ b ihb =>
      let m := a+b+1
      have ha : gaussian Q m a * flagFactor Q a * flagFactor Q (b+1) = flagFactor Q m := by
        simpa [m, Nat.add_assoc] using iha (b+1)
      have hb : gaussian Q m (a+1) * flagFactor Q (a+1) * flagFactor Q b = flagFactor Q m := by
        simpa [m, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ihb
      have hsum : a+1+(b+1) = m+1 := by dsimp [m]; omega
      rw [hsum, gaussian, flag_succ Q m]
      have hpow : Q^(m+1) = Q^(a+1)*Q^(b+1) := by rw [← pow_add, hsum]
      rw [hpow, flag_succ Q a, flag_succ Q b]
      rw [flag_succ Q a] at hb
      rw [flag_succ Q b] at ha
      linear_combination (Q^(a+1)*(Q^(b+1)-1))*hb + (Q^(a+1)-1)*ha

#print axioms grassmann_flag
#print axioms moment_eq_prod
#print axioms weight_add
#print axioms marked_moment
#print axioms mixed_moment

end GreenKernel
