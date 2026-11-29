import Mathlib.Analysis.Normed.Field.Ultra
import Mathlib.Data.Fintype.Lattice
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Complex.Basic

open Finset
namespace Weber

/-- Any point on a finite orbit of the Weber correspondence has integral coordinate. -/
private lemma orbit_integral {K I : Type*} [NormedField K] [IsUltrametricDist K] [Finite I]
    (f : I → I) {x : I → K} {a b : K} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1)
    (hx : ∀ i, x i ≠ 0) (step : ∀ i, x i / x (f i) - x (f i) = a + b / x i)
    (i : I) : ‖x i‖ ≤ 1 := by
  classical
  by_contra! hi
  obtain ⟨j, hj, hmin⟩ := Set.exists_min_image {j | 1 < ‖x j‖} (fun j ↦ ‖x j‖)
    (Set.toFinite _) ⟨i, hi⟩
  change 1 < ‖x j‖ at hj
  have hdiff : ‖x j / x (f j) - x (f j)‖ ≤ 1 := by
    rw [step]
    exact (IsUltrametricDist.norm_add_le_max ..).trans <| max_le ha (by
      rw [norm_div]; exact (div_le_one (norm_pos_iff.mpr (hx j))).2 (hb.trans hj.le))
  have heq : ‖x j / x (f j)‖ = ‖x (f j)‖ := by
    by_contra h
    rw [sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm
      (by simpa using h), norm_neg, max_le_iff] at hdiff
    have hprod := mul_le_mul hdiff.1 hdiff.2 (norm_nonneg _) zero_le_one
    rw [← norm_mul, div_mul_cancel₀ _ (hx _), one_mul] at hprod
    exact hj.not_ge hprod
  rw [norm_div, div_eq_iff (norm_ne_zero_iff.mpr (hx _))] at heq
  have hnext : 1 < ‖x (f j)‖ := by nlinarith [norm_nonneg (x (f j))]
  have hle := hmin (f j) hnext
  nlinarith [mul_pos (sub_pos.mpr hnext) (sub_pos.mpr hnext)]

/-- The involution reversing an edge and inverting its endpoints bounds the second summand.
The absolute value of every edge ratio of a periodic orbit is one. -/
theorem norm_div_eq_one {K I : Type*} [NormedField K] [IsUltrametricDist K] [Fintype I]
    (f : Equiv.Perm I) {x : I → K} {a b : K} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1)
    (hb0 : b ≠ 0) (hx : ∀ i, x i ≠ 0)
    (step : ∀ i, x i / x (f i) - x (f i) = a + b / x i)
    (i : I) : ‖x i / x (f i)‖ = 1 := by
  have h₁ := orbit_integral f ha hb hx step
  have h₂ := orbit_integral (x := fun j ↦ b / x j) f.symm ha hb
    (fun j ↦ div_ne_zero hb0 (hx j)) (fun j ↦ by
      have h := step (f.symm j)
      rw [f.apply_symm_apply] at h
      field_simp [hx, hb0] at h ⊢
      linear_combination h)
  have hle (j) : ‖x j‖ ≤ ‖x (f j)‖ := by
    have h : ‖x j / x (f j)‖ ≤ 1 := by
      rw [sub_eq_iff_eq_add.mp (step j)]
      exact (IsUltrametricDist.norm_add_le_max ..).trans <| max_le
        ((IsUltrametricDist.norm_add_le_max ..).trans (max_le ha (h₂ j))) (h₁ _)
    rwa [norm_div, div_le_one (norm_pos_iff.mpr (hx _))] at h
  have hsum : ∑ j, ‖x j‖ = ∑ j, ‖x (f j)‖ := (Equiv.sum_comp f fun j ↦ ‖x j‖).symm
  rw [norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.mpr (hx _))]
  exact (sum_eq_sum_iff_of_le (fun j _ ↦ hle j)).mp hsum i (mem_univ i)

end Weber

namespace NormalizedCM
private noncomputable def U (w : ℂ) : ℂ := 16 / (w*(w-1))

theorem rationalEdge {w v : ℂ} (hw : w ≠ 0) (hv : v ≠ 0)
    (hw1 : w ≠ 1) (hv1 : v ≠ 1) (step : v^2 = 16*w*(w-1)*(1-v)) :
    U w / U v - U v = 48 + 4096/U w ∧ U w / U v = -(16*(v-1)^2/v) := by
  constructor <;> dsimp [U] <;> field_simp [hw, hv, sub_ne_zero.mpr hw1, sub_ne_zero.mpr hv1]
  · linear_combination 16 * (v^2-16*v*w*(w-1)-2*v+1) * step
  · linear_combination step
end NormalizedCM

namespace LandenHarness
theorem mappedNorm {K I : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K] [Fintype I]
    [Group I] (ι : ℂ →+* K) (A w : I → ℂ) (g j : I) (wne : ∀ i, w i ≠ 0)
    (edge_eq : ∀ i, w (g*i)^2 = 16*w i*(w i-1)*(1-w (g*i)))
    (discr : ∀ i, w i*(A i^4-64) = 16*(w i-1)^2) :
    ‖ι (A j)^4-64‖ = 1 := by
  let f := Equiv.mulLeft g
  have h0 (i) : w i ≠ 0 := wne i
  have step (i) : w (f i)^2 = 16*w i*(w i-1)*(1-w (f i)) := edge_eq i
  have h1 (i) : w i ≠ 1 := by
    intro h
    simpa [h] using step (f.symm i)
  have edges (i) := NormalizedCM.rationalEdge (h0 i) (h0 _) (h1 i) (h1 _) (step i)
  let x (i : I) := ι (NormalizedCM.U (w i))
  have hx (i) : x i ≠ 0 := (map_ne_zero ι).mpr
    (div_ne_zero (by norm_num) (mul_ne_zero (h0 i) (sub_ne_zero.mpr (h1 i))))
  have unit := Weber.norm_div_eq_one f (IsUltrametricDist.norm_natCast_le_one K 48)
    (IsUltrametricDist.norm_natCast_le_one K 4096) (by norm_num) hx
    (fun i ↦ by simpa [x,map_ofNat] using congrArg ι (edges i).1) (f.symm j)
  have ratio := (edges (f.symm j)).2
  rw [f.apply_symm_apply] at ratio unit
  have hd := discr j
  have hdisc : 16*(w j-1)^2/w j = (A j)^4-64 :=
    (div_eq_iff (h0 j)).2 (hd.symm.trans (mul_comm ..))
  rw [norm_sub_rev (ι (A j)^4) 64]
  simpa [x, ← map_div₀, ratio, hdisc, map_ofNat] using unit
end LandenHarness
#print axioms LandenHarness.mappedNorm
