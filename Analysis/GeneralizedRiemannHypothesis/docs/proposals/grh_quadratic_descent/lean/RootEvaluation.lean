import QuadraticChart

/-!
# Evaluating the correction at a matrix root

Evaluation can take values in a noncommutative star-ring. An ordinary ring
map from a commutative ring has commuting values, so conjugating all its
values is again a ring map. This reduces adjoint compatibility at an arbitrary
element to two checks on an adjoined root and its coefficient ring.
-/

namespace QuadraticChart

open AdjoinRoot

variable {R C A : Type*} [CommRing R] [CommRing C] [Ring A]

/-- Evaluate an adjoined root directly in an associative ring. Coefficients
must commute with the chosen root; they need not be central in the target. -/
noncomputable def valueAt {P : Polynomial R} (i : R →+* A) (b : A)
    (hi : ∀ a, Commute (i a) b) (hb : P.eval₂ i b = 0) : AdjoinRoot P →+* A := by
  apply Ideal.Quotient.lift _ (Polynomial.eval₂RingHom' i b hi)
  intro g hg
  obtain ⟨w, rfl⟩ := Ideal.mem_span_singleton.1 hg
  rw [map_mul]
  change P.eval₂ i b * _ = 0
  rw [hb, zero_mul]

@[simp] theorem valueAt_root {P : Polynomial R} (i : R →+* A) (b : A)
    (hi : ∀ a, Commute (i a) b) (hb : P.eval₂ i b = 0) :
    valueAt i b hi hb (root P) = b := by
  change Polynomial.X.eval₂ i b = b
  simp only [Polynomial.eval₂_X]

@[simp] theorem valueAt_of {P : Polynomial R} (i : R →+* A) (b : A)
    (hi : ∀ a, Commute (i a) b) (hb : P.eval₂ i b = 0) (a : R) :
    valueAt i b hi hb (of P a) = i a := by
  change (Polynomial.C a).eval₂ i b = i a
  simp only [Polynomial.eval₂_C]

variable [StarRing A]

/-- Apply the target involution to every value of a map from a commutative ring. -/
def starValues (f : C →+* A) : C →+* A where
  toFun a := star (f a)
  map_one' := by simp
  map_mul' a b := by rw [mul_comm a b, map_mul, star_mul]
  map_zero' := by simp
  map_add' a b := by rw [map_add, star_add]

/-- Intertwining on all coefficients and the root suffices for the whole algebra. -/
theorem eval_equivariant {P : Polynomial R} (f : AdjoinRoot P →+* A)
    (r : AdjoinRoot P →+* AdjoinRoot P)
    (hbase : ∀ a, f (r (of P a)) = star (f (of P a)))
    (hroot : f (r (root P)) = star (f (root P))) :
    ∀ z, f (r z) = star (f z) := by
  have hr : f.comp r = starValues f :=
    AdjoinRoot.ringHom_ext (RingHom.ext hbase) hroot
  exact fun z => RingHom.congr_fun hr z

/-- In the unitary chart the matrix root identity implies equivariance
on every element of the quotient. -/
theorem eval_twist (m s : R) (e : R →+* R) (hm : e m = m) (hs : e s = s)
    (f : AdjoinRoot (q m s) →+* A)
    (hbase : ∀ a, f (of (q m s) (e a)) = star (f (of (q m s) a)))
    (hroot : f (of (q m s) m) * f (of (q m s) s) - f (root (q m s)) =
      star (f (root (q m s)))) :
    ∀ z, f (twist m s e hm hs z) = star (f z) := by
  apply eval_equivariant f
  · simpa only [twist_scalar] using hbase
  · simpa only [twist_root, map_sub, map_mul] using hroot

/-- In the stationary chart of a monic coefficient polynomial, a
self-adjoint root is enough. The hypotheses specify its action on generators. -/
theorem eval_fixed_root {P : Polynomial R} (f : AdjoinRoot P →+* A)
    (e : R →+* R) (r : AdjoinRoot P →+* AdjoinRoot P)
    (hrbase : ∀ a, r (of P a) = of P (e a)) (hrroot : r (root P) = root P)
    (hbase : ∀ a, f (of P (e a)) = star (f (of P a)))
    (hroot : star (f (root P)) = f (root P)) :
    ∀ z, f (r z) = star (f z) := by
  apply eval_equivariant f
  · simpa only [hrbase] using hbase
  · rw [hrroot, hroot]

/-- Transfer either of the two correction equations along an equivariant
evaluation, preserving the indicated order of the factors in a matrix ring. -/
theorem eval_corrections (f : C →+* A) (r : C →+* C)
    (h : ∀ z, f (r z) = star (f z)) (d g : C) :
    (d * r g = g → f d * star (f g) = f g) ∧
    (g * d * r g = 1 → f g * f d * star (f g) = 1) := by
  constructor <;> intro heq <;> simpa only [map_mul, map_one, h] using congrArg f heq

/-- Apply the unitary correction to a matrix root using its unitary equation
and its assigned value of the coefficient `s`. The commutation of the scalar
with the matrix follows automatically from the source of `f`. -/
theorem unitary_evaluation (m s : R) (e : R →+* R) (hm : e m = m) (hs : e s = s)
    (f : AdjoinRoot (q m s) →+* A)
    (hbase : ∀ a, f (of (q m s) (e a)) = star (f (of (q m s) a)))
    (u : Aˣ) (hu : (u : A) = 1 + f (of (q m s) m) * f (root (q m s)))
    (hb : star (f (root (q m s))) * (u : A) = -f (root (q m s)))
    (hvalue : f (of (q m s) s) = (f (root (q m s)))^2 * (↑u⁻¹ : A))
    (g : AdjoinRoot (q m s))
    (hg : (1 + of (q m s) m * root (q m s)) * twist m s e hm hs g = g) :
    (u : A) * star (f g) = f g := by
  have hmb : Commute (f (of (q m s) m)) (f (root (q m s))) :=
    (Commute.all _ _).map f
  have hroot := (specialize_star hmb u hu (by simpa only [← hu] using hb)).2.1
  rw [← hvalue] at hroot
  have h := eval_twist m s e hm hs f hbase hroot
  simpa only [map_add, map_mul, map_one, ← hu] using
    (eval_corrections f _ h _ g).1 hg

/-- The evaluation itself can be constructed directly in the matrix ring. -/
theorem exists_unitary_evaluation (m s : R) (e : R →+* R) (hm : e m = m) (hs : e s = s)
    (i : R →+* A) (b : A) (hi : ∀ a, Commute (i a) b)
    (he : ∀ a, i (e a) = star (i a)) (u : Aˣ) (hu : (u : A) = 1 + i m * b)
    (hb : star b * (u : A) = -b) (hsb : i s = b^2 * (↑u⁻¹ : A)) :
    ∃ f : AdjoinRoot (q m s) →+* A, (∀ a, f (of (q m s) a) = i a) ∧
      f (root (q m s)) = b ∧ ∀ g, (1 + of (q m s) m * root (q m s)) *
        twist m s e hm hs g = g → (u : A) * star (f g) = f g := by
  have hroot : (q m s).eval₂ i b = 0 := by
    have eq : (q m s).eval₂ i b = (b^2 - i m * i s * b - i s) := by
      change Polynomial.eval₂RingHom' i b hi (q m s) = _
      simp only [q, map_sub, map_mul, map_pow, Polynomial.eval₂RingHom'_apply,
        Polynomial.eval₂_X, Polynomial.eval₂_C]
    rw [eq, hsb]
    exact (specialize_noncomm (hi m) u hu).1
  let f := valueAt i b hi hroot
  refine ⟨f, valueAt_of i b hi hroot, valueAt_root i b hi hroot, fun g hg => ?_⟩
  exact unitary_evaluation m s e hm hs f (by simpa [f] using he) u
    (by simpa [f] using hu) (by simpa [f] using hb) (by simpa [f] using hsb) g hg

#print axioms eval_equivariant
#print axioms eval_twist
#print axioms eval_fixed_root
#print axioms eval_corrections
#print axioms unitary_evaluation
#print axioms exists_unitary_evaluation

end QuadraticChart
