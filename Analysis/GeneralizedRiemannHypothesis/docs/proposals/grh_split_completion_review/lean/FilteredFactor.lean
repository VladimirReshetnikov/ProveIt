import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.Equiv

/-!
# Total-degree bounds inherited by univariate polynomial factors

The extra univariate variable is counted with weight one, just like every
coefficient variable.  If a polynomial has total degree at most its degree in
that extra variable, the same is true of every nonzero factor.

This is the degree inequality actually needed by `KillingPolynomials.lean`.
It is weaker than a homogeneity statement and requires no field extension,
minimal polynomial, integrally closed ring, or monicity hypothesis.
-/

namespace GRHReview

open MvPolynomial Polynomial

variable {R σ : Type*} [CommRing R] [IsDomain R]

/-- Flatten a polynomial whose coefficients are multivariate polynomials by
treating its univariate variable as one additional multivariate variable. -/
noncomputable def flatten : (MvPolynomial σ R)[X] ≃ₐ[R]
    MvPolynomial (Option σ) R := (optionEquivLeft R σ).symm

omit [IsDomain R] in
lemma natDegree_le_totalDegree_flatten (p : (MvPolynomial σ R)[X]) :
    p.natDegree ≤ (flatten p).totalDegree := by
  simpa [flatten, ← natDegree_optionEquivLeft] using
    degreeOf_le_totalDegree (flatten p) none

/-- A factor of a polynomial whose total degree is bounded by its degree in
the distinguished variable has that same bound (in fact, equality). -/
theorem totalDegree_flatten_eq_natDegree_of_dvd
    {p f : (MvPolynomial σ R)[X]} (hf : f ≠ 0) (hpf : p ∣ f)
    (hdeg : (flatten f).totalDegree ≤ f.natDegree) :
    (flatten p).totalDegree = p.natDegree := by
  obtain ⟨q, rfl⟩ := hpf
  have hp : p ≠ 0 := left_ne_zero_of_mul hf
  have hq : q ≠ 0 := right_ne_zero_of_mul hf
  rw [map_mul, totalDegree_mul_of_isDomain
    (by simpa using hp) (by simpa using hq), natDegree_mul hp hq] at hdeg
  apply le_antisymm _ (natDegree_le_totalDegree_flatten p)
  exact Nat.le_of_add_le_add_right
    ((Nat.add_le_add_left (natDegree_le_totalDegree_flatten q) _).trans hdeg)

/-- Every coefficient satisfies the sharper weighted bound: the coefficient
of `T^i` has total degree at most `deg p - i`. -/
theorem coeff_totalDegree_add_le_of_dvd
    {p f : (MvPolynomial σ R)[X]} (hf : f ≠ 0) (hpf : p ∣ f)
    (hdeg : (flatten f).totalDegree ≤ f.natDegree)
    {i : ℕ} (hi : i ≤ p.natDegree) :
    (p.coeff i).totalDegree + i ≤ p.natDegree := by
  have hpdeg := totalDegree_flatten_eq_natDegree_of_dvd hf hpf hdeg
  have := totalDegree_coeff_optionEquivLeft_add_le R σ
    (p := flatten p) (i := i) (hpdeg ▸ hi)
  simpa only [flatten, AlgEquiv.apply_symm_apply] using this.trans_eq hpdeg

/-- The constant-coefficient case used in the GRH source. -/
theorem coeff_zero_totalDegree_le_of_dvd
    {p f : (MvPolynomial σ R)[X]} (hf : f ≠ 0) (hpf : p ∣ f)
    (hdeg : (flatten f).totalDegree ≤ f.natDegree) :
    (p.coeff 0).totalDegree ≤ p.natDegree := by
  simpa using coeff_totalDegree_add_le_of_dvd hf hpf hdeg (i := 0) (Nat.zero_le _)

#print axioms coeff_zero_totalDegree_le_of_dvd

end GRHReview
