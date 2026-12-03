import New.UpperBound.ElementaryDivisors.TwistingData
import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Ordered linear factors of the actual edge letter matrices

The selected column multiplicities specify the source monomial.
The native symmetric power reads its target coefficient in that
ordered factor product, with the original row/column orientation.
-/

noncomputable section

namespace New

open Matrix MvPolynomial
open scoped BigOperators

set_option autoImplicit false

variable {K : Type} [CommRing K] {d n : ℕ}

/-- The actual source term has one factor per occurrence of the input
column. The output coefficient uses the original row index. -/
theorem symPowMatrix_eq_ordered_coeff (A : Matrix (Fin d) (Fin d) K)
    (α β : Monomials (Fin d) n) (columns : Fin n → Fin d)
    (hColumns : ∀ c : Fin d, (∑ i : Fin n, if columns i = c then 1 else 0) = β.val c) :
    symPowMatrix n A α β =
      (∏ i : Fin n, ∑ r : Fin d, C (A r (columns i)) * X r).coeff α.val := by
  classical
  let linear (c : Fin d) : MvPolynomial (Fin d) K := ∑ r : Fin d, C (A r c) * X r
  have grouped : (∏ i : Fin n, linear (columns i)) = ∏ c : Fin d, linear c ^ β.val c := by
    calc
      _ = ∏ c : Fin d, ∏ i ∈ (Finset.univ.filter fun i : Fin n => columns i = c), linear c :=
        (Finset.prod_fiberwise' (Finset.univ : Finset (Fin n)) columns linear).symm
      _ = _ := by
        apply Finset.prod_congr rfl
        intro c _
        have cardinal : (Finset.univ.filter fun i : Fin n => columns i = c).card = β.val c := by
          rw [← hColumns c, ← Finset.sum_filter]
          simp
        rw [Finset.prod_const, cardinal]
  have substituted : linSubst A (monomial β.val (1 : K)) = ∏ c : Fin d, linear c ^ β.val c := by
    simp [linear, linSubst, monomial_eq, Finsupp.prod_fintype, smul_eq_C_mul]
  change (linSubst A (monomial β.val (1 : K))).coeff α.val =
    (∏ i : Fin n, linear (columns i)).coeff α.val
  rw [substituted, grouped]

namespace FrobeniusCycle

variable {N : ℕ} [NeZero N] {W R : Type} [CommRing W] [IsLocalRing W] [CommRing R]

/-- The actual letter representation is the product over its original
Frobenius letters of these exact ordered polynomial coefficients. -/
theorem letterRep_eq_ordered_coeffs (T : FrobeniusCycle N W R) (g : GL (Fin d) W)
    (α β : Exponents N d n) (columns : ZMod N → Fin n → Fin d)
    (hColumns : ∀ (s : ZMod N) (c : Fin d),
      (∑ i : Fin n, if columns s i = c then 1 else 0) = (β s).val c) :
    T.letterRep n g α β =
      ∏ s : ZMod N, (∏ i : Fin n, ∑ r : Fin d,
        C (T.letterMatrix s g r (columns s i)) * X r).coeff (α s).val := by
  change (∏ s : ZMod N, symPowMatrix n (T.letterMatrix s g) (α s) (β s)) = _
  refine Finset.prod_congr rfl fun s _ => ?_
  exact symPowMatrix_eq_ordered_coeff (T.letterMatrix s g) (α s) (β s) (columns s) (hColumns s)

end FrobeniusCycle

end New

end
