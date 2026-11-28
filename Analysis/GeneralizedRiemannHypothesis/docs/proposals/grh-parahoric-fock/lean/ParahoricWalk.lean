import Mathlib.Algebra.Module.BigOperators
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Counting measure of a two-subgroup walk. No irreducible representation or Haar measure is
needed. The operator statement allows an arbitrary module and arbitrary vector-valued functions. -/
namespace ParahoricWalk
open Finset
variable {P H X F : Type*} [Group P] [Group H] [MulAction P X] [MulAction H X]
  [Fintype P] [Fintype H] [Fintype X] [DecidableEq X] [Field F]

variable (P H F) in
/-- Multiplicity with which the two uniform subgroup moves land at z. -/
def weight (x z : X) : F := ∑ p : P, ∑ h : H, if p • (h • x) = z then 1 else 0

variable (H F) in
omit [Fintype X] in
theorem invariant (p₀ : P) (x z : X) :
    weight P H F x (p₀ • z) = weight P H F x z := by
  unfold weight
  rw [← Equiv.sum_comp (Equiv.mulLeft p₀) (fun p : P ↦
    ∑ h : H, if p • (h • x) = p₀ • z then (1 : F) else 0)]
  simp only [Equiv.coe_mulLeft, mul_smul, smul_left_cancel_iff]

variable (P H F) in
omit [Fintype X] in
theorem returnWeight (x : X) (hfix : ∀ p : P, p • x = x) :
    weight P H F x x = (Fintype.card P : F) * ∑ h : H, (if h • x = x then 1 else 0) := by
  have cancel (p : P) (h : H) : p • (h • x) = x ↔ h • x = x := by
    conv_lhs => rhs; rw [← hfix p]
    exact (MulAction.injective p).eq_iff
  simp [weight, cancel]

variable (P H F) in
theorem totalWeight (x : X) :
    ∑ z, weight P H F x z = (Fintype.card P : F) * (Fintype.card H : F) := by
  unfold weight
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := (univ : Finset X)) (t := (univ : Finset H))]
  simp

/-- A row with two orbits is uniquely determined by its total and its diagonal. -/
theorem row_from_mass {k : X → F} (x : X) (a b : F)
    (horbit : ∀ u ≠ x, ∀ z ≠ x, k u = k z) (hdiag : k x = a)
    (hv : (Fintype.card X : F) - 1 ≠ 0)
    (hmass : ∑ z, k z = a + ((Fintype.card X : F) - 1) * b) (z : X) :
    k z = (if z = x then a - b else 0) + b := by
  by_cases hz : z = x
  · simpa [hz] using hdiag
  have hrow (u : X) : k u = (if u = x then a - k z else 0) + k z := by
    by_cases hu : u = x
    · simpa [hu] using hdiag
    · simpa [hu] using horbit u hu z hz
  have hsum := Finset.sum_congr (s₁ := univ) rfl (fun u _ ↦ hrow u)
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  have hzero : ((Fintype.card X : F) - 1) * (k z - b) = 0 := by
    linear_combination hmass - hsum
  simpa [hz] using sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left hv)

variable {V : Type*} [AddCommGroup V] [Module F V]
variable (F) in
theorem sum_walk (x : X) (f : X → V) :
    ∑ p : P, ∑ h : H, f (p • (h • x)) = ∑ z, weight P H F x z • f z := by
  simp only [weight, Finset.sum_smul]
  rw [Finset.sum_comm (s := (univ : Finset X)) (t := (univ : Finset P))]
  simp_rw [Finset.sum_comm (s := (univ : Finset X)) (t := (univ : Finset H))]
  simp [ite_smul]

/-- The unnormalized group walk in any module, specified by its return weight a and the row
sum. The off-base coefficient b is uniquely determined even with unequal subgroup sizes. -/
theorem apply_walk (x : X) (f : X → V) (a b : F)
    (hfix : ∀ p : P, p • x = x)
    (htrans : ∀ u ≠ x, ∀ z ≠ x, ∃ p : P, p • u = z)
    (hv : (Fintype.card X : F) - 1 ≠ 0)
    (hreturn : (Fintype.card P : F) * (∑ h : H, if h • x = x then 1 else 0) = a)
    (hmass : (Fintype.card P : F) * (Fintype.card H : F) =
      a + ((Fintype.card X : F) - 1) * b) :
    ∑ p : P, ∑ h : H, f (p • (h • x)) = (a - b) • f x + b • ∑ z, f z := by
  have horbit (u : X) (hu : u ≠ x) (z : X) (hz : z ≠ x) :
      weight P H F x u = weight P H F x z := by
    obtain ⟨p, rfl⟩ := htrans u hu z hz
    exact (invariant H F p x u).symm
  have hrow := row_from_mass x a b horbit ((returnWeight P H F x hfix).trans hreturn) hv
    ((totalWeight P H F x).trans hmass)
  rw [sum_walk F]
  simp_rw [hrow, add_smul]
  rw [Finset.sum_add_distrib, ← Finset.smul_sum]
  simp [ite_smul]

/-- The two weights after multiplying the probability walk by d², where d=q*s and s=q^(n-2). -/
theorem projective_parameters (q s v : F) (hv : v * (q - 1) = q * q * s - 1) :
    q * s + (v - 1) * ((q - 1) * s) = (q * s) * (q * s) := by
  linear_combination s * hv

/-- Write d=q*s, with s=q^(n-2), and v=#X. The projective point count and the
index d of the stabilizer inside H give the exact unnormalized Hecke relation.
The first scalar on the left converts both group averages to Hecke sums. -/
theorem projective_walk (x : X) (f : X → V) (q s : F)
    (hfix : ∀ p : P, p • x = x)
    (htrans : ∀ u ≠ x, ∀ z ≠ x, ∃ p : P, p • u = z)
    (hcard : (Fintype.card X : F) * (q - 1) = q * q * s - 1)
    (hv : (Fintype.card X : F) - 1 ≠ 0) (hv₀ : (Fintype.card X : F) ≠ 0)
    (hindex : (q * s) * (∑ h : H, if h • x = x then (1 : F) else 0) = Fintype.card H)
    (hd : q * s ≠ 0)
    (hm : (Fintype.card P : F) * (Fintype.card H : F) ≠ 0) :
    (((q * s)^2 / ((Fintype.card P : F) * (Fintype.card H : F))) •
      (∑ p : P, ∑ h : H, f (p • (h • x)))) =
      s • (f x + (q * q * s - 1) • ((Fintype.card X : F)⁻¹ • ∑ z, f z)) := by
  let m : F := (Fintype.card P : F) * (Fintype.card H : F)
  let d := q * s
  let w := m / d^2
  have hw : w * d^2 = m := div_mul_cancel₀ _ (pow_ne_zero _ hd)
  have hscale : (d^2 / m) * w = 1 := by
    dsimp [w]
    field_simp [show m ≠ 0 from hm, show d ≠ 0 from hd]
  have hreturn : (Fintype.card P : F) * (∑ h : H, if h • x = x then (1 : F) else 0) =
      w * d := by
    apply mul_right_cancel₀ hd
    calc
      _ = (Fintype.card P : F) * (d * (∑ h : H, if h • x = x then (1 : F) else 0)) := by ring
      _ = m := by rw [show d * _ = _ from hindex]
      _ = _ := by rw [← hw]; ring
  have hmass : m = w * d + ((Fintype.card X : F) - 1) * (w * ((q - 1) * s)) := by
    calc
      m = w * d^2 := hw.symm
      _ = w * (q*s + ((Fintype.card X : F) - 1) * ((q - 1)*s)) := by
        rw [projective_parameters q s _ hcard, pow_two]
      _ = _ := by dsimp [d]; ring
  rw [apply_walk x f (w*d) (w*((q-1)*s)) hfix htrans hv hreturn hmass]
  simp only [smul_add, smul_smul]
  congr 1
  · congr 1
    change d^2 / m * (w*d - w*((q-1)*s)) = s
    calc
      _ = (d^2 / m * w) * s := by dsimp [d]; ring
      _ = s := by rw [hscale, one_mul]
  · congr 1
    change d^2 / m * (w * ((q - 1) * s)) = s * ((q*q*s-1) * (Fintype.card X : F)⁻¹)
    rw [← hcard, ← mul_assoc (d^2 / m), hscale, one_mul]
    field_simp [hv₀]

end ParahoricWalk

#print axioms ParahoricWalk.projective_walk
