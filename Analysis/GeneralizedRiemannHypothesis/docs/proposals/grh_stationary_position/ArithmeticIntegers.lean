import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
Two reusable algebraic steps of the integer-witness argument.
The equally spaced denominator formula is proved. The eigenvector and its normalized coordinate are explicit hypotheses.
-/
noncomputable section

open Finset Polynomial Matrix
open scoped Matrix
namespace VoronoiWitness

/-- Interpolation at integral nodes, when the scale clears each evaluation denominator. -/
theorem scaled_interpolation
    {ι : Type*} [Fintype ι] [DecidableEq ι] (z v k : ι → ℤ)
    (hz : Function.Injective z) (D : ℤ)
    (hk : ∀ i, D = k i * ∏ j ∈ univ.erase i, (z i - z j))
    {f : ℚ[X]} (hd : f.degree < Fintype.card ι)
    (hv : ∀ i, f.eval (z i : ℚ) = (v i : ℚ)) :
    ∃ q : ℤ[X], q.map (Int.castRingHom ℚ) = C (D : ℚ) * f := by
  let x : ι → ℚ := fun i => z i
  have hx : Function.Injective x := by
    intro i j h
    apply hz
    change (z i : ℚ) = (z j : ℚ) at h
    exact_mod_cast h
  have hf : f = Lagrange.interpolate univ x (fun i => (v i : ℚ)) :=
    Lagrange.eq_interpolate_of_eval_eq _ hx.injOn (by simpa using hd) (fun i _ => hv i)
  refine ⟨∑ i, C (k i * v i) * ∏ j ∈ univ.erase i, (X - C (z j)), ?_⟩
  rw [hf, Lagrange.interpolate_eq_sum, mul_sum]
  simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_prod,
    Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, map_mul]
  apply sum_congr rfl
  intro i _
  have hD : (D : ℚ) = (k i : ℚ) * ∏ j ∈ univ.erase i, (x i - x j) := by
    dsimp [x]
    exact_mod_cast hk i
  have hden : (∏ j ∈ univ.erase i, (x i - x j)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun j hj => sub_ne_zero.mpr (fun h => (mem_erase.mp hj).1 (hx h).symm)
  have he : (k i : ℚ) * v i = D * (v i / ∏ j ∈ univ.erase i, (x i - x j)) := by
    rw [hD]
    field_simp
  rw [← mul_assoc, ← Polynomial.C_mul, ← Polynomial.C_mul]
  change C ((k i : ℚ) * v i) * _ = C _ * _
  rw [he]
  rfl

private def den (D i : ℕ) : ℤ :=
  ∏ j ∈ range (D+1), if j = i then 1 else (i : ℤ) - j

private theorem den_eq (D i : ℕ) (hi : i ≤ D) :
    den D i = (-1 : ℤ)^(D-i) * (i.factorial : ℤ) * ((D-i).factorial : ℤ) := by
  induction D generalizing i with
  | zero =>
    obtain rfl : i = 0 := Nat.eq_zero_of_le_zero hi
    simp [den]
  | succ D ih =>
    cases i with
    | zero =>
      have h : den (D+1) 0 = den D 0 * (-(D+1) : ℤ) := by
        simp [den, prod_range_succ]
      rw [h, ih 0 (Nat.zero_le D)]
      simp [pow_succ, Nat.factorial_succ, mul_comm, mul_left_comm]
      ring
    | succ i =>
      have h : den (D+1) (i+1) = den D i * ((i+1 : ℕ) : ℤ) := by
        rw [den, prod_range_succ']
        simp [den, add_sub_add_right_eq_sub]
      rw [h, ih i (Nat.le_of_succ_le_succ hi)]
      simp [Nat.factorial_succ, mul_assoc, mul_left_comm, mul_comm]

private theorem den_on_fin {D : ℕ} (i : Fin (D+1)) :
    den D i = ∏ j ∈ univ.erase i, ((i.val : ℤ) - j.val) := by
  rw [den, ← Fin.prod_univ_eq_prod_range]
  rw [← prod_erase_mul _ _ (mem_univ i)]
  simp only [ite_true, mul_one]
  apply prod_congr rfl
  intro j hj
  rw [ite_eq_right (fun heq => (mem_erase.mp hj).1 (Fin.ext heq))]

/-- D! clears every coefficient of a rational polynomial of degree at most D
whose values at 0, ..., D are integers. -/
theorem factorial_interpolation (D : ℕ) {f : ℚ[X]} (hd : f.natDegree ≤ D)
    (hv : ∀ i : Fin (D+1), ∃ a : ℤ, f.eval (i.val : ℚ) = a) :
    ∃ q : ℤ[X], q.map (Int.castRingHom ℚ) = C (D.factorial : ℚ) * f := by
  choose v hv using hv
  let k (i : Fin (D+1)) : ℤ := (-1 : ℤ)^(D-i.val) * (D.choose i.val : ℤ)
  have hk (i : Fin (D+1)) :
      (D.factorial : ℤ) = k i * ∏ j ∈ univ.erase i, ((i.val : ℤ) - j.val) := by
    rw [← den_on_fin, den_eq _ _ (by omega)]
    have hfac := Nat.choose_mul_factorial_mul_factorial (n := D) (k := i.val) (by omega)
    dsimp [k]
    calc
      (D.factorial : ℤ) = (D.choose i.val : ℤ) * i.val.factorial * (D-i.val).factorial := by
        exact_mod_cast hfac.symm
      _ = _ := by
        have hs : (-1 : ℤ)^(D-i.val) * (-1)^(D-i.val) = 1 := by
          rw [← mul_pow]; simp
        calc
          _ = ((D.choose i.val : ℤ) * i.val.factorial * (D-i.val).factorial) *
              ((-1 : ℤ)^(D-i.val) * (-1)^(D-i.val)) := by rw [hs, mul_one]
          _ = _ := by ring
  have hz : Function.Injective (fun i : Fin (D+1) => (i.val : ℤ)) := fun i j h =>
    Fin.ext (by change (i.val : ℤ) = (j.val : ℤ) at h; exact_mod_cast h)
  have hdeg : f.degree < Fintype.card (Fin (D+1)) :=
    f.degree_le_natDegree.trans_lt (Nat.cast_lt.mpr (by simpa using Nat.lt_succ_of_le hd))
  simpa using scaled_interpolation _ v k hz _ hk hdeg (fun i => by simpa using hv i)

/-- An eigenvector with a coordinate equal to one works over any commutative ring. -/
theorem eigenvalue_dvd_charpoly_constant {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι R) (u : R) (v : ι → R) (i : ι) (hi : v i = 1)
    (hv : M *ᵥ v = u • v) : u ∣ M.charpoly.coeff 0 := by
  apply Polynomial.IsRoot.dvd_coeff_zero
  change M.charpoly.eval u = 0
  rw [Matrix.eval_charpoly]
  apply Matrix.det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors (v := v) (i := i)
  · rw [Matrix.sub_mulVec, hv, sub_eq_zero]
    ext j
    simp [Matrix.scalar, Matrix.mulVec_diagonal, Pi.smul_apply]
  · simp [hi]

end VoronoiWitness
