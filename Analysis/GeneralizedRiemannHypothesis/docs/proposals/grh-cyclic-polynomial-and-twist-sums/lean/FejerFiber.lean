import Mathlib.Analysis.Fourier.ZMod

/-! Finite Fourier calculation for the proposed uniformity on residue classes. -/
open Finset ZMod Complex AddChar

namespace FejerFiber

theorem sum_mode {N : ℕ} [NeZero N] (t : ZMod N) :
    (∑ j : ZMod N, stdAddChar (t * j)) = if t = 0 then (N : ℂ) else 0 := by
  split_ifs with h
  · simp [h, ZMod.card]
  · exact sum_eq_zero_of_ne_one (isPrimitive_stdAddChar N h)

/-- Energies on one fibre. Index the fibre by ZMod N, absorb the base point into
the phases c, and use pairwise distinct residues f for all the short modes. -/
theorem fiber_energy {N : ℕ} [NeZero N] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → ZMod N) (hf : Function.Injective f) (c : ι → ℂ) :
    (∑ j : ZMod N, (∑ p, c p * stdAddChar (f p * j)) *
                       (∑ q, star (c q) * stdAddChar (-(f q * j)))) =
      (N : ℂ) * ∑ p, c p * star (c p) := by
  classical
  have hprod (p q : ι) (j : ZMod N) :
      (c p * stdAddChar (f p * j)) * (star (c q) * stdAddChar (-(f q * j))) =
      (c p * star (c q)) * stdAddChar ((f p - f q) * j) := by
    rw [sub_mul, sub_eq_add_neg, map_add_eq_mul]
    ac_rfl
  simp_rw [Finset.sum_mul, Finset.mul_sum, hprod]
  rw [Finset.sum_comm]
  apply Eq.trans (Finset.sum_congr rfl fun p _ => Finset.sum_comm)
  simp_rw [← Finset.mul_sum, sum_mode]
  simp [sub_eq_zero, hf.eq_iff, mul_comm]
  rw [Finset.mul_sum]

/-- At a point where every Fourier phase has real part at least 1/2, the
squared norm of their sum is at least a quarter of the squared mode count. -/
theorem interval_lower {ι : Type*} [Fintype ι] (c : ι → ℂ)
    (hc : ∀ i, (1 : ℝ) / 2 ≤ (c i).re) :
    ((Fintype.card ι : ℝ) / 2)^2 ≤ ‖∑ i, c i‖ ^ 2 := by
  have h : (Fintype.card ι : ℝ) / 2 ≤ (∑ i, c i).re := by
    simpa [Complex.re_sum, div_eq_mul_inv] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hc i)
  exact pow_le_pow_left₀ (by positivity) (h.trans (Complex.re_le_norm _)) _

/-- On a residue fibre longer than the mode interval, every expansion with
unit phases has the same squared mass. -/
theorem short_modes_mass {N M : ℕ} [NeZero N] (hMN : M ≤ N)
    (c : Fin M → Circle) :
    (∑ j : ZMod N, ‖∑ p : Fin M, (c p : ℂ) *
        stdAddChar ((p.val : ZMod N) * j)‖ ^ 2) = (N : ℝ) * M := by
  let f (p : Fin M) : ZMod N := p.val
  have hf : Function.Injective f := by
    intro p q h
    apply Fin.ext
    simpa [Nat.mod_eq_of_lt (p.isLt.trans_le hMN), Nat.mod_eq_of_lt (q.isLt.trans_le hMN)]
      using (ZMod.natCast_eq_natCast_iff' _ _ _).1 h
  have hneg (t : ZMod N) : stdAddChar (-t) = star (stdAddChar t) := by
    rw [stdAddChar_apply, map_neg_eq_inv, Circle.coe_inv_eq_conj]
    rfl
  have h := fiber_energy f hf (fun p => (c p : ℂ))
  simp_rw [hneg, ← star_mul', ← star_sum, Complex.star_def, Complex.mul_conj'] at h
  simpa [f, ← Complex.ofReal_pow] using congrArg Complex.re h

/-- Concretely specialize the arc estimate to the kernel modes on the
interval. The product inequality admits 6HM ≤ B, hence covers B=16HM. -/
theorem short_interval_bound {B M v : ℕ} [NeZero B]
    (hs : 6 * M * v ≤ B) :
    ((M : ℝ) / 2)^2 ≤ ‖∑ p : Fin M, stdAddChar (((p.val * v : ℕ) : ZMod B))‖ ^ 2 := by
  simpa using (interval_lower (fun p : Fin M => stdAddChar (((p.val * v : ℕ) : ZMod B))) (by
    intro p
    have hnat : 6 * (p.val * v) ≤ B := by
      calc 6 * (p.val * v) ≤ 6 * (M * v) := by gcongr; exact p.isLt.le
           _ = 6 * M * v := by ring
           _ ≤ B := hs
    have hreal : 6 * ((p.val * v : ℕ) : ℝ) ≤ B := by exact_mod_cast hnat
    have hBp : 0 < (B : ℝ) := by exact_mod_cast NeZero.pos B
    let t : ℝ := 2 * Real.pi * (p.val * v : ℕ) / B
    have ht : t ≤ Real.pi / 3 := by
      dsimp [t]
      apply (div_le_iff₀ hBp).2
      nlinarith [mul_le_mul_of_nonneg_left hreal Real.pi_pos.le]
    rw [stdAddChar_apply, toCircle_natCast]
    have hangle : (2 * (Real.pi : ℂ) * I * ((p.val * v : ℕ) : ℂ) / (B : ℂ)) = (t : ℂ) * I := by
      dsimp [t]; push_cast; ring
    rw [hangle, Complex.exp_mul_I]
    simp only [add_re, mul_re, I_re, I_im, mul_zero, mul_one, Complex.sin_ofReal_im,
      sub_zero, Complex.cos_ofReal_re, add_zero]
    rw [← Real.cos_pi_div_three]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by dsimp [t]; positivity)
      (by linarith [Real.pi_pos]) ht))

/-- Unnormalized Fejér mass on the explicit residue fibre b + D j of Z/B.
Division by BM turns the right-hand side into 1/D when B=D*N. -/
theorem residue_mass {B D N M : ℕ} [NeZero B] [NeZero N] (hprod : B = D * N)
    (hMN : M ≤ N) (b : ℕ) :
    (∑ j : ZMod N, ‖∑ p : Fin M, stdAddChar (((p.val * (b + D * j.val) : ℕ) : ZMod B))‖ ^ 2) =
      (N : ℝ) * M := by
  let c (p : Fin M) : Circle := toCircle (((p.val * b : ℕ) : ZMod B))
  have hBp : (B : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne B
  have hNp : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hd : (B : ℂ) = D * N := by exact_mod_cast hprod
  have hterm (p : Fin M) (j : ZMod N) :
      stdAddChar (((p.val * (b + D * j.val) : ℕ) : ZMod B)) =
        (c p : ℂ) * stdAddChar ((p.val : ZMod N) * j) := by
    have hj : (p.val : ZMod N) * j = ((p.val * j.val : ℕ) : ZMod N) := by simp
    rw [hj, stdAddChar_apply, stdAddChar_apply]
    simp only [c, toCircle_natCast]
    rw [← Complex.exp_add]
    congr 1
    push_cast
    field_simp
    rw [hd]; ring
  simp_rw [hterm]
  exact short_modes_mass hMN c

#print axioms residue_mass

#print axioms short_interval_bound

#print axioms short_modes_mass
#print axioms fiber_energy
#print axioms interval_lower
end FejerFiber
