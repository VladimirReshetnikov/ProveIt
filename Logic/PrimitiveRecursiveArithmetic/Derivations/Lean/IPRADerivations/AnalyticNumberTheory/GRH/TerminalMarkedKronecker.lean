import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Defs

/-!
# Read the marked coefficients after the Kronecker substitution

A common radix greater than every entry of every exponent vector
preserves the coefficients and the independence of the marked
polynomials. This is the standard-model coefficient comparison for
the numerical exponents used by TerminalFillingKronecker.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalMarkedKronecker

open scoped BigOperators

/-- The additive map on monomial exponents used for the substitution. -/
def exponent {N : ℕ} (b : ℕ) : (Fin N →₀ ℕ) →+ ℕ where
  toFun d := ∑ i : Fin N, d i * b ^ (i : ℕ)
  map_zero' := by simp
  map_add' a c := by simp [add_mul, Finset.sum_add_distrib]

private theorem digits_sum (b : ℕ) {N : ℕ} (f : Fin N → ℕ) :
    Nat.ofDigits b (List.ofFn f) = ∑ i : Fin N, f i * b ^ (i : ℕ) := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [List.ofFn_succ, Nat.ofDigits_cons, ih, Fin.sum_univ_succ]
      simp only [Fin.val_zero,pow_zero,mul_one,Fin.val_succ,Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [pow_succ]
      ac_rfl

theorem exponent_injOn {N b : ℕ} (hb : 1 < b) :
    Set.InjOn (exponent (N := N) b) {d | ∀ i : Fin N, d i < b} := by
  intro a ha c hc h
  have hList : List.ofFn a = List.ofFn c := by
    apply Nat.ofDigits_inj_of_len_eq hb (by simp)
    · intro x hx
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
      exact ha i
    · intro x hx
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
      exact hc i
    · simpa only [digits_sum,exponent,AddMonoidHom.coe_mk,ZeroHom.coe_mk] using h
  ext i
  exact congrFun (List.ofFn_injective hList) i

/-- Send a variable with index i to the univariate power X^(b^i). -/
noncomputable def specialize {R : Type*} [CommSemiring R] {N : ℕ} (b : ℕ) :
    MvPolynomial (Fin N) R →+* Polynomial R :=
  (Polynomial.toFinsuppIso R).symm.toRingHom.comp
    (AddMonoidAlgebra.mapDomainRingHom R (exponent b))

/-- Every supported exponent of the polynomial has digits below b. -/
def digitsBound {R : Type*} [CommSemiring R] {N : ℕ} (b : ℕ)
    (P : MvPolynomial (Fin N) R) : Prop :=
  ∀ d ∈ P.support, ∀ i : Fin N, d i < b

theorem coeff_specialize {R : Type*} [CommSemiring R] {N b : ℕ} (hb : 1 < b)
    {P : MvPolynomial (Fin N) R} (hP : digitsBound b P)
    {d : Fin N →₀ ℕ} (hd : ∀ i : Fin N, d i < b) :
    (specialize b P).coeff (exponent b d) = P.coeff d := by
  change (Finsupp.mapDomain (exponent b) (AddMonoidAlgebra.coeff P)) (exponent b d) = (AddMonoidAlgebra.coeff P) d
  exact Finsupp.mapDomain_apply' {a : Fin N →₀ ℕ | ∀ i : Fin N, a i < b} (AddMonoidAlgebra.coeff P)
    (fun _ ha => hP _ ha) (exponent_injOn hb) hd

/-- Two bounded polynomials with the same specialization have the same original coefficients. -/
theorem specialize_injOn {R : Type*} [CommSemiring R] {N b : ℕ} (hb : 1 < b) :
    Set.InjOn (specialize (R := R) (N := N) b) {P | digitsBound b P} := by
  intro P hP Q hQ h
  ext d
  by_cases hd : ∀ i : Fin N, d i < b
  · rw [← coeff_specialize hb hP hd, ← coeff_specialize hb hQ hd, h]
  · rw [MvPolynomial.notMem_support_iff.mp (fun hm => hd (hP d hm)),
        MvPolynomial.notMem_support_iff.mp (fun hm => hd (hQ d hm))]

theorem specialize_monomial {R : Type*} [CommSemiring R] {N : ℕ} (b : ℕ)
    (d : Fin N →₀ ℕ) (a : R) :
    specialize b (MvPolynomial.monomial d a) = Polynomial.monomial (exponent b d) a := by
  apply (Polynomial.toFinsuppIso R).injective
  change AddMonoidAlgebra.mapDomain (exponent b) (AddMonoidAlgebra.single d a) =
    (Polynomial.monomial (exponent b d) a).toFinsupp
  rw [AddMonoidAlgebra.mapDomain_single, Polynomial.toFinsupp_monomial]

@[simp] theorem specialize_X {R : Type*} [CommSemiring R] {N : ℕ} (b : ℕ) (i : Fin N) :
    specialize (R := R) b (MvPolynomial.X i) = Polynomial.X ^ (b ^ (i : ℕ)) := by
  rw [MvPolynomial.X, specialize_monomial, Polynomial.X_pow_eq_monomial]
  congr 1
  classical
  simp [exponent, Finsupp.single_apply]

private theorem specialize_smul {R : Type*} [CommSemiring R] {N : ℕ} (b : ℕ)
    (a : R) (P : MvPolynomial (Fin N) R) :
    specialize b (a • P) = a • specialize b P := by
  rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.C_apply, specialize_monomial, map_zero,
    Polynomial.monomial_zero_left, Polynomial.C_mul']

/-- The finite list of original marked polynomials remains independent after specialization. -/
theorem linearIndependent_specialize {R ι : Type*} [CommSemiring R] [Fintype ι] {N b : ℕ}
    (hb : 1 < b) {P : ι → MvPolynomial (Fin N) R}
    (hP : ∀ i, digitsBound b (P i)) (hLI : LinearIndependent R P) :
    LinearIndependent R (fun i => specialize b (P i)) := by
  classical
  rw [Fintype.linearIndependent_iffₛ] at hLI ⊢
  have bounded (c : ι → R) : digitsBound b (∑ i, c i • P i) := by
    intro d hd
    by_contra h
    apply (MvPolynomial.mem_support_iff.mp hd)
    rw [MvPolynomial.coeff_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hz : (P i).coeff d = 0 :=
      MvPolynomial.notMem_support_iff.mp (fun hm => h (hP i d hm))
    simp [MvPolynomial.coeff_smul,hz]
  intro c e he
  apply hLI c e
  apply specialize_injOn hb (bounded c) (bounded e)
  simpa only [map_sum,specialize_smul] using he

theorem exponent_lt {N b : ℕ} (hb : 1 < b) {d : Fin N →₀ ℕ}
    (hd : ∀ i : Fin N, d i < b) : exponent b d < b ^ N := by
  have h := Nat.ofDigits_lt_base_pow_length hb (l := List.ofFn d) (by
    intro x hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    exact hd i)
  simpa only [digits_sum,List.length_ofFn,exponent,AddMonoidHom.coe_mk,ZeroHom.coe_mk] using h

theorem coeff_specialize_outside {R : Type*} [CommSemiring R] {N b : ℕ}
    (hb : 1 < b) {P : MvPolynomial (Fin N) R} (hP : digitsBound b P) {j : ℕ}
    (hj : b ^ N ≤ j) : (specialize b P).coeff j = 0 := by
  classical
  change Finsupp.mapDomain (exponent b) (AddMonoidAlgebra.coeff P) j = 0
  by_contra hn
  obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support (Finsupp.mem_support_iff.mpr hn))
  exact (Nat.not_lt_of_le hj) (exponent_lt hb (hP d hd))

/-- The literal coefficient vectors, cut off at the common radix power, are independent. -/
theorem linearIndependent_coefficient_vectors {R ι : Type*} [CommSemiring R] [Fintype ι]
    {N b : ℕ} (hb : 1 < b) {P : ι → MvPolynomial (Fin N) R}
    (hP : ∀ i, digitsBound b (P i)) (hLI : LinearIndependent R P) :
    LinearIndependent R (fun (i : ι) (j : Fin (b ^ N)) => (specialize b (P i)).coeff j) := by
  classical
  have independent := linearIndependent_specialize hb hP hLI
  rw [Fintype.linearIndependent_iffₛ] at independent ⊢
  intro a c h
  apply independent a c
  ext j
  by_cases hj : j < b ^ N
  · simpa only [Finset.sum_apply,Pi.smul_apply,Polynomial.finsetSum_coeff,Polynomial.coeff_smul]
      using congrFun h ⟨j,hj⟩
  · simp only [Polynomial.finsetSum_coeff,Polynomial.coeff_smul,
      coeff_specialize_outside hb (hP _) (Nat.le_of_not_gt hj),smul_zero,Finset.sum_const_zero]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalMarkedKronecker
