import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.FieldTheory.Finite.Basic

/-! Leading degree of a primitive scalar-equivariant function on a curvilinear group.

A primitive leading form gives the univariate polynomial identity below by setting
its second variable to 1 *after* taking the homogeneous piece in the polynomial ring.
The assertion is a polynomial identity, where the scalar test is an equality of functions.
-/

namespace Curvilinear

open Polynomial FiniteField

/-- The first surviving coefficient in a composition is independent of all higher
coordinate terms. Here the outer variable represents total degree along the ray
of slope z. The coefficient ring may itself be a polynomial ring. -/
theorem ray_leading_coeff {A : Type*} [CommSemiring A] (i : ℕ) (c z : A)
    (H U : A[X]) :
    (((X ^ i * (C c + X * H)).comp (X * (C z + X * U))).coeff i) = z ^ i * c := by
  simp only [mul_comp, pow_comp, X_comp, add_comp, C_comp, mul_pow, mul_assoc]
  rw [coeff_X_pow_mul']
  simp [coeff_zero_eq_eval_zero]

/-- Substituting (Tz,T) into the primitive identity gives a congruence along a
ray. The total-degree-i term forces additivity of the leading monomial. -/
theorem add_monomial_of_ray {A : Type*} [CommRing A] [IsDomain A] {i d : ℕ}
    (hi : i < d) (c z : A) (hc : c ≠ 0) (H U V W : A[X])
    (h : let f := X ^ i * (C c + X * H)
         X ^ d ∣ f.comp (X * (C (z + 1) + X * U)) -
           f.comp (X * (C z + X * V)) - f.comp (X * (C 1 + X * W))) :
    (z+1)^i = z^i+1 := by
  have hcoef := (X_pow_dvd_iff.mp h) i hi
  simp only [coeff_sub, ray_leading_coeff, one_pow, one_mul] at hcoef
  apply mul_right_cancel₀ hc
  rw [add_mul, one_mul]
  exact sub_eq_iff_eq_add.mp (sub_eq_zero.mp hcoef) |>.trans (add_comm _ _)

/-- On the scalar-action ray, higher terms in [a](T) do not affect the leading weight. -/
theorem scalar_monomial_of_ray {A : Type*} [CommRing A] [IsDomain A] {i d : ℕ}
    (hi : i < d) (c a : A) (hc : c ≠ 0) (H U : A[X])
    (h : let f := X ^ i * (C c + X * H)
         X ^ d ∣ f.comp (X * (C a + X * U)) - C a * f) :
    a ^ i = a := by
  have hcoef := (X_pow_dvd_iff.mp h) i hi
  apply mul_right_cancel₀ hc
  apply sub_eq_zero.mp
  simp only [coeff_sub, coeff_C_mul, ray_leading_coeff] at hcoef
  simpa [coeff_X_pow_mul', coeff_zero_eq_eval_zero] using hcoef

variable {P F : Type*} [Field P] [Fintype P] [Field F] [Fintype F] [Algebra P F]
  {p : ℕ} [Fact p.Prime] [CharP F p]

omit [Fintype F] in
/-- An additive leading monomial must have prime-power degree. -/
theorem primePower_of_primitive_leading {i : ℕ} (hi : 0 < i)
    (h : (X + 1 : F[X]) ^ i = X ^ i + 1) :
    i = p ^ multiplicity p i := by
  apply Choose.eq_pow_multiplicity_of_choose_modEq_zero_nat hi
  intro j hj
  obtain ⟨hpos, hlt⟩ := Finset.mem_Icc.mp hj
  have hji : i ≠ j := by omega
  have hjz : j ≠ 0 := by omega
  have hOne : (1 : F[X]).coeff j = 0 := by
    rw [← C_1, coeff_C]
    simp [hjz]
  have hc := congrArg (fun g : F[X] => g.coeff j) h
  have hz : (i.choose j : F) = 0 := by
    simpa [coeff_X_add_one_pow, coeff_X_pow, hji, Ne.symm hji, hOne, hjz] using hc
  exact Nat.modEq_zero_iff_dvd.mpr ((CharP.cast_eq_zero_iff F p _).mp hz)

/-- Full scalar equivariance forces a power of the residue-field cardinality.
The auxiliary prime field P is given with its cardinality explicitly. -/
theorem residuePower_of_primitive_leading {i : ℕ} (hi : 0 < i) (hP : Fintype.card P = p)
    (hadd : (X + 1 : F[X]) ^ i = X ^ i + 1) (hscalar : ∀ a : F, a ^ i = a) :
    ∃ m : ℕ, i = Fintype.card F ^ m := by
  have hdegree := primePower_of_primitive_leading (p := p) hi hadd
  have hid : frobeniusAlgHom P F ^ multiplicity p i = 1 := by
    apply DFunLike.ext
    intro a
    simpa only [AlgHom.coe_pow, coe_frobeniusAlgHom, pow_iterate, AlgHom.one_apply,
      hP, ← hdegree] using hscalar a
  have hdiv : Module.finrank P F ∣ multiplicity p i := by
    rw [← orderOf_frobeniusAlgHom P F]
    exact orderOf_dvd_iff_pow_eq_one.mpr hid
  obtain ⟨m, hm⟩ := hdiv
  refine ⟨m, ?_⟩
  calc
    i = p ^ multiplicity p i := hdegree
    _ = (Fintype.card P ^ Module.finrank P F) ^ m := by rw [hP, hm, pow_mul]
    _ = Fintype.card F ^ m := by rw [← Module.card_eq_pow_finrank]

/-- For a fixed first coefficient c and tail H, the graded addition test and the
scalar-equivariance tests on truncated rays imply that the order is a q-power. -/
theorem residuePower_of_truncated_rays {i d : ℕ} (hi : 0 < i) (hid : i < d)
    (hP : Fintype.card P = p) (c : F) (hc : c ≠ 0) (H : F[X])
    (U V W : (F[X])[X]) (sc : F → F[X])
    (ha : let f : (F[X])[X] := X ^ i * (C (C c) + X * H.map C)
          X ^ d ∣ f.comp (X * (C (X + 1) + X * U)) -
            f.comp (X * (C X + X * V)) - f.comp (X * (C 1 + X * W)))
    (hs : ∀ a : F, let f : F[X] := X ^ i * (C c + X * H)
          X ^ d ∣ f.comp (X * (C a + X * sc a)) - C a * f) :
    ∃ m : ℕ, i = Fintype.card F ^ m := by
  apply residuePower_of_primitive_leading hi hP
  · exact add_monomial_of_ray hid (C c) X (C_ne_zero.mpr hc) (H.map C) U V W ha
  · intro a
    exact scalar_monomial_of_ray hid c a hc H (sc a) (hs a)

end Curvilinear

#print axioms Curvilinear.ray_leading_coeff
#print axioms Curvilinear.add_monomial_of_ray
#print axioms Curvilinear.scalar_monomial_of_ray
#print axioms Curvilinear.primePower_of_primitive_leading
#print axioms Curvilinear.residuePower_of_primitive_leading

#print axioms Curvilinear.residuePower_of_truncated_rays
