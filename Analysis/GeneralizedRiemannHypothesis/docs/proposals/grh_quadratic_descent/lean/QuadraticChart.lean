import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Algebra.Group.Commute.Units
import Mathlib.Algebra.Ring.Commute
import Mathlib.Algebra.Star.Basic
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# A quadratic algebra for the unitary correction

The coefficient automorphism `e` may be the identity or an involution of the
scalar ring. The construction uses integral polynomial identities and therefore
also applies to characteristic two and rings with zero divisors.
-/

namespace QuadraticChart

open Polynomial AdjoinRoot

variable {R : Type*} [CommRing R]

/-- The universal monic equation for the unitary correction. -/
noncomputable def q (m s : R) : R[X] := X ^ 2 - C (m * s) * X - C s

theorem monic_q (m s : R) : (q m s).Monic := by
  rw [q, sub_sub]
  exact monic_X_pow_sub degree_linear_lt

theorem natDegree_q [Nontrivial R] (m s : R) : (q m s).natDegree = 2 := by
  rw [q, sub_sub, natDegree_sub_eq_left_of_natDegree_lt, natDegree_X_pow]
  rw [natDegree_X_pow]
  exact natDegree_linear_le.trans_lt one_lt_two

/-- A rank-two free model over any nontrivial coefficient ring. -/
noncomputable def quadraticBasis [Nontrivial R] (m s : R) :
    Module.Basis (Fin 2) R (AdjoinRoot (q m s)) :=
  (powerBasisAux' (monic_q m s)).reindex (finCongr (natDegree_q m s))

theorem eval_q {A : Type*} [CommRing A] (m s : R) (i : R →+* A) (x : A) :
    (q m s).eval₂ i x = x^2 - i m * i s * x - i s := by
  simp only [q, eval₂_sub, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C, map_mul]

theorem reflected (m s x : R) :
    (m * s - x)^2 - m * s * (m * s - x) - s =
      x^2 - m * s * x - s := by ring

theorem product_defect (m s x : R) :
    (1 + m*x) * (1 + m*(m*s-x)) - 1 =
      -m^2 * (x^2 - m*s*x - s) := by ring

/-- Extend a coefficient endomorphism fixing the parameters via the second root. -/
noncomputable def twist (m s : R) (e : R →+* R) (hm : e m = m) (hs : e s = s) :
    AdjoinRoot (q m s) →+* AdjoinRoot (q m s) :=
  let i := of (q m s)
  let x := root (q m s)
  lift (i.comp e) (i m * i s - x) (by
    have hx := eval₂_root (q m s)
    have hrel : x ^ 2 - i m * i s * x - i s = 0 := by
      simpa only [eval_q] using hx
    simpa only [eval_q, RingHom.comp_apply, hm, hs, reflected] using hrel)

@[simp] theorem twist_root (m s : R) (e : R →+* R) (hm : e m = m) (hs : e s = s) :
    twist m s e hm hs (root (q m s)) =
      of (q m s) m * of (q m s) s - root (q m s) := by simp [twist]

@[simp] theorem twist_scalar (m s : R) (e : R →+* R) (hm : e m = m) (hs : e s = s)
    (r : R) : twist m s e hm hs (of (q m s) r) = of (q m s) (e r) := by
  simp [twist]

theorem twist_involutive (m s : R) (e : R →+* R) (hm : e m = m) (hs : e s = s)
    (he : Function.Involutive e) : Function.Involutive (twist m s e hm hs) := by
  have h : (twist m s e hm hs).comp (twist m s e hm hs) = RingHom.id _ := by
    apply AdjoinRoot.ringHom_ext
    · exact RingHom.ext fun r => by simp [he r]
    · simp [hm, hs]
  exact fun z => RingHom.congr_fun h z

theorem norm_one (m s : R) (e : R →+* R) (hm : e m = m) (hs : e s = s) :
    let x := root (q m s)
    let a := of (q m s) m
    (1 + a*x) * twist m s e hm hs (1 + a*x) = 1 := by
  dsimp only
  let i := of (q m s)
  let x := root (q m s)
  have hx : x ^ 2 - i m * i s * x - i s = 0 := by
    simpa only [eval_q] using eval₂_root (q m s)
  simp only [map_add, map_one, map_mul, twist_scalar, hm, twist_root]
  exact sub_eq_zero.mp ((product_defect (i m) (i s) x).trans (by rw [hx, mul_zero]))

/-- Evaluation at an actual element. The explicit inverse is part of the data.
No cancellation of `m` is used. -/
theorem specialize (m b w : R) (hw : (1 + m*b)*w = 1) :
    let s := b^2*w
    b^2 - m*s*b - s = 0 ∧ m*s-b = -b*w := by
  dsimp only
  constructor
  · linear_combination -b^2 * hw
  · linear_combination b * hw

/-- Lift a second coefficient endomorphism, this time fixing the root. -/
noncomputable def coeffMap (m s : R) (t : R →+* R) (hm : t m = m) (hs : t s = s) :
    AdjoinRoot (q m s) →+* AdjoinRoot (q m s) :=
  lift ((of (q m s)).comp t) (root (q m s)) (by
    simpa only [eval_q, RingHom.comp_apply, hm, hs] using eval₂_root (q m s))

@[simp] theorem coeffMap_root (m s : R) (t : R →+* R) (hm : t m = m) (hs : t s = s) :
    coeffMap m s t hm hs (root (q m s)) = root (q m s) := by simp [coeffMap]

@[simp] theorem coeffMap_scalar (m s : R) (t : R →+* R) (hm : t m = m) (hs : t s = s)
    (r : R) : coeffMap m s t hm hs (of (q m s) r) = of (q m s) (t r) := by simp [coeffMap]

/-- Commuting actions on coefficients still commute after the two distinct lifts. -/
theorem actions_commute (m s : R) (t e : R →+* R) (htm : t m = m) (hts : t s = s)
    (hem : e m = m) (hes : e s = s) (h : Function.Commute t e) :
    Function.Commute (coeffMap m s t htm hts) (twist m s e hem hes) := by
  have heq : (coeffMap m s t htm hts).comp (twist m s e hem hes) =
      (twist m s e hem hes).comp (coeffMap m s t htm hts) := by
    apply AdjoinRoot.ringHom_ext
    · exact RingHom.ext fun r => by simp [h r]
    · simp [htm, hts]
  exact fun z => RingHom.congr_fun heq z

/-- Specialize in a possibly noncommutative target, including matrices.
Only the scalar parameter has to commute with the matrix `b`. -/
theorem specialize_noncomm {A : Type*} [Ring A] {m b : A} (hmb : Commute m b)
    (u : Aˣ) (hu : (u : A) = 1 + m*b) :
    let w : A := ↑u⁻¹
    let s := b^2*w
    b^2 - m*s*b - s = 0 ∧ m*s-b = -b*w := by
  let w : A := ↑u⁻¹
  change b^2 - m*(b^2*w)*b - b^2*w = 0 ∧ m*(b^2*w)-b = -b*w
  have hbw : Commute b w := by
    apply Commute.units_inv_right
    rw [hu]
    exact (Commute.one_right _).add_right (hmb.symm.mul_right (Commute.refl _))
  have hw : (1 + m*b)*w = 1 := by rw [← hu]; exact u.mul_inv
  have hstep : (m*b)*w = 1-w := by
    rwa [add_mul, one_mul, add_comm, ← eq_sub_iff_add_eq] at hw
  have heq : m*(b^2*w) = b-b*w := calc
    m*(b^2*w) = ((m*b)*b)*w := by noncomm_ring
    _ = ((b*m)*b)*w := by rw [hmb.eq]
    _ = b*((m*b)*w) := by noncomm_ring
    _ = b-b*w := by rw [hstep, mul_sub, mul_one]
  rw [heq]
  constructor
  · rw [sub_mul, mul_assoc b w b, ← hbw.eq, ← mul_assoc b b w, ← pow_two]
    noncomm_ring
  · noncomm_ring

/-- When the target has an involution, the unitary root equation identifies
the reflected root with the adjoint, and `s` with the self-adjoint `-b b*`. -/
theorem specialize_star {A : Type*} [Ring A] [StarRing A] {m b : A} (hmb : Commute m b)
    (u : Aˣ) (hu : (u : A) = 1 + m*b) (hb : star b * (1+m*b) = -b) :
    let w : A := ↑u⁻¹
    let s := b^2*w
    b^2 - m*s*b - s = 0 ∧ m*s-b = star b ∧ s = -(b * star b) ∧ star s = s := by
  let w : A := ↑u⁻¹
  change b^2-m*(b^2*w)*b-b^2*w = 0 ∧ m*(b^2*w)-b = star b ∧
    b^2*w = -(b*star b) ∧ star (b^2*w) = b^2*w
  have hstar : star b = -b*w := calc
    star b = (star b * (u : A))*w := by simp [w, mul_assoc]
    _ = -b*w := by rw [hu, hb]
  obtain ⟨hquad,href⟩ := specialize_noncomm hmb u hu
  have hs : b^2*w = -(b*star b) := by
    rw [hstar]
    noncomm_ring
  exact ⟨hquad, href.trans hstar.symm, hs, by rw [hs]; simp⟩

#print axioms quadraticBasis
#print axioms twist_involutive
#print axioms actions_commute
#print axioms norm_one
#print axioms specialize
#print axioms specialize_noncomm
#print axioms specialize_star

end QuadraticChart
