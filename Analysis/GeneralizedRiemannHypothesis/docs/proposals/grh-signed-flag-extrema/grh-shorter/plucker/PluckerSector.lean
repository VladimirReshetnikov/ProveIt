import Lib.General.LinearAlgebra.MinorProducts
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A Plücker-weight estimate for the discrete-series open-orbit integral. -/
namespace PluckerSector
open Matrix Finset
variable {ι : Type} [Fintype ι] [LinearOrder ι] {k : ℕ}

noncomputable def mass (X : Matrix ι (Fin k) ℂ) (S : Set.powersetCard ι k) : ℝ :=
  ‖(X.submatrix (New.enumSubset S) id).det‖ ^ 2

noncomputable def wt (d : ι → ℝ) (S : Set.powersetCard ι k) : ℝ :=
  ∏ j : Fin k, d (New.enumSubset S j)

private theorem det_row_scale (A : Matrix (Fin k) (Fin k) ℂ) (d : Fin k → ℂ) :
    (diagonal d * A).det = (∏ i, d i) * A.det := by
  simp [det_mul]

/-- Cauchy--Binet for arbitrary complex diagonal weights. The same real
Plücker masses apply to both the positive diagonal and the signed pencil. -/
theorem weighted_gram_complex (X : Matrix ι (Fin k) ℂ) (d : ι → ℂ) :
    (Xᴴ * (diagonal d * X)).det =
    ∑ S : Set.powersetCard ι k, (∏ a : Fin k, d (New.enumSubset S a)) * (mass X S : ℂ) := by
  classical
  rw [New.det_mul_eq_sum_minors]
  refine sum_congr rfl fun S _ => ?_
  have hrow :
      (diagonal d * X).submatrix (New.enumSubset S) id =
      diagonal (fun a => d (New.enumSubset S a)) * X.submatrix (New.enumSubset S) id := by
    ext a b
    simp [submatrix_apply, diagonal_mul]
  rw [hrow, det_row_scale, ← conjTranspose_submatrix, det_conjTranspose]
  simp [mass, mul_assoc, Complex.mul_conj']

theorem weighted_gram (X : Matrix ι (Fin k) ℂ) (d : ι → ℝ) :
    (Xᴴ * (diagonal (fun i => (d i : ℂ)) * X)).det =
    ((∑ S : Set.powersetCard ι k, wt d S * mass X S : ℝ) : ℂ) := by
  simpa [wt, Complex.ofReal_prod] using weighted_gram_complex X (fun i => (d i : ℂ))

theorem mass_sum (X : Matrix ι (Fin k) ℂ) (hX : Xᴴ * X = 1) :
    ∑ S : Set.powersetCard ι k, mass X S = 1 := by
  apply Complex.ofReal_injective
  have hone : diagonal (fun _ : ι => (1 : ℂ)) = 1 := rfl
  simpa [wt, hX, hone] using (weighted_gram X (fun _ => 1)).symm

/-- The distinguished minor has mass p. Every other row choice has weight at
least R times its weight; the relative gain is at least p + R (1-p). -/
theorem sector (X : Matrix ι (Fin k) ℂ) (hX : Xᴴ * X = 1)
    (d : ι → ℝ) (S : Set.powersetCard ι k) (R : ℝ)
    (hgap : ∀ T ≠ S, R * wt d S ≤ wt d T) :
    wt d S * (mass X S + R * (1 - mass X S)) ≤
    ((Xᴴ * (diagonal (fun i => (d i : ℂ)) * X)).det).re := by
  classical
  rw [weighted_gram, Complex.ofReal_re]
  have hsplit := Finset.sum_erase_add (s := (Finset.univ : Finset (Set.powersetCard ι k)))
    (f := fun T => mass X T) (Finset.mem_univ S)
  have hrest : ∑ T ∈ (Finset.univ.erase S), mass X T = 1 - mass X S := by
    rw [mass_sum X hX] at hsplit
    linarith
  rw [← Finset.sum_erase_add (s := Finset.univ) (f := fun T => wt d T * mass X T)
    (Finset.mem_univ S)]
  have hb : ∑ T ∈ (Finset.univ.erase S), (R * wt d S) * mass X T ≤
      ∑ T ∈ (Finset.univ.erase S), wt d T * mass X T := by
    exact Finset.sum_le_sum fun T hT => mul_le_mul_of_nonneg_right
      (hgap T (Finset.mem_erase.mp hT).1) (sq_nonneg _)
  rw [← Finset.mul_sum, hrest] at hb
  linarith only [hb, (show wt d S * (mass X S + R * (1 - mass X S)) =
    wt d S * mass X S + R * wt d S * (1 - mass X S) by ring)]


omit [Fintype ι] in
private theorem wt_eq_prod (d : ι → ℝ) (S : Set.powersetCard ι k) :
    wt d S = ∏ i ∈ S.val, d i := by
  classical
  apply Finset.prod_bij (fun a _ => New.enumSubset S a)
  · exact fun a _ => (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem S _).mp ⟨a, rfl⟩
  · exact fun _ _ _ _ h => (Set.powersetCard.ofFinEmbEquiv.symm S).injective h
  · intro b hb
    obtain ⟨a, ha⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem S b).mpr hb
    exact ⟨a, Finset.mem_univ _, ha⟩
  · simp

omit [Fintype ι] in
/-- A gap between the deleted and inserted rows gives the whole product gap,
uniformly over every distinct row choice of the same cardinality. -/
theorem row_gap {d : ι → ℝ} (hd : ∀ i, 0 ≤ d i) {S T : Set.powersetCard ι k}
    (hne : T ≠ S) {a R : ℝ} (ha : 0 ≤ a) (hR : 1 ≤ R)
    (hin : ∀ i ∈ S.val, d i ≤ a) (hout : ∀ i ∉ S.val, R * a ≤ d i) :
    R * wt d S ≤ wt d T := by
  classical
  let s := S.val
  let t := T.val
  have he : s.card = t.card := S.property.trans T.property.symm
  have hc := Finset.card_sdiff_comm he
  have hnon : (s \ t).Nonempty :=
    Finset.sdiff_nonempty.mpr fun hs => hne (Subtype.ext (eq_of_subset_of_card_le hs he.ge).symm)
  have hlow : ∏ i ∈ s \ t, d i ≤ a ^ (s \ t).card := by
    simpa using Finset.prod_le_prod₀ (s := s \ t) (g := fun _ => a)
      (fun i _ => hd i) fun i hi => hin i (Finset.mem_sdiff.mp hi).1
  have hhigh : (R * a) ^ (t \ s).card ≤ ∏ i ∈ t \ s, d i := by
    simpa using Finset.prod_le_prod₀ (s := t \ s) (f := fun _ => R * a)
      (fun _ _ => mul_nonneg (zero_le_one.trans hR) ha)
      fun i hi => hout i (Finset.mem_sdiff.mp hi).2
  have hdiff : R * (∏ i ∈ s \ t, d i) ≤ ∏ i ∈ t \ s, d i :=
    calc
      _ ≤ R * a ^ (s \ t).card := mul_le_mul_of_nonneg_left hlow (zero_le_one.trans hR)
      _ ≤ R ^ (s \ t).card * a ^ (s \ t).card :=
        mul_le_mul_of_nonneg_right (le_self_pow₀ hR (card_pos.mpr hnon).ne') (pow_nonneg ha _)
      _ = (R * a) ^ (t \ s).card := by rw [mul_pow, hc]
      _ ≤ _ := hhigh
  have split (v w : Finset ι) :
      ∏ i ∈ v, d i = (∏ i ∈ v \ w, d i) * ∏ i ∈ v ∩ w, d i :=
    by simpa only [Finset.sdiff_union_inter] using Finset.prod_union (f := d) (Finset.disjoint_sdiff_inter v w)
  rw [wt_eq_prod, wt_eq_prod]
  change R * (∏ i ∈ s, d i) ≤ ∏ i ∈ t, d i
  rw [split s t, split t s, Finset.inter_comm t s, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hdiff (prod_nonneg fun i _ => hd i)

theorem sector_of_row_gap (X : Matrix ι (Fin k) ℂ) (hX : Xᴴ * X = 1)
    {d : ι → ℝ} (hd : ∀ i, 0 ≤ d i) (S : Set.powersetCard ι k) {a R : ℝ}
    (ha : 0 ≤ a) (hR : 1 ≤ R) (hin : ∀ i ∈ S.val, d i ≤ a)
    (hout : ∀ i ∉ S.val, R * a ≤ d i) :
    wt d S * (mass X S + R * (1 - mass X S)) ≤
    ((Xᴴ * (diagonal (fun i => (d i : ℂ)) * X)).det).re :=
  sector X hX d S R fun _ h => row_gap hd h ha hR hin hout

/-- The determinant of the signed-coordinate pencil is the probability
generating polynomial for the number of selected negative rows. -/
theorem colored_gram (X : Matrix ι (Fin k) ℂ) (neg : ι → Prop) [DecidablePred neg] (z : ℂ) :
    (Xᴴ * (diagonal (fun i => if neg i then z else 1) * X)).det =
    ∑ S : Set.powersetCard ι k,
      z ^ (Finset.univ.filter (fun j : Fin k => neg (New.enumSubset S j))).card * (mass X S : ℂ) := by
  classical
  rw [weighted_gram_complex]
  simp [Finset.prod_ite]

/-- On the unit circle the sum of all the other terms has strictly smaller
norm than the majority term. This is the Rouché inequality. -/
theorem majority_dominance (X : Matrix ι (Fin k) ℂ) (hX : Xᴴ * X = 1)
    (S : Set.powersetCard ι k) (hp : 1 / 2 < mass X S)
    (m : Set.powersetCard ι k → ℕ) (z : ℂ) (hz : ‖z‖ = 1) :
    ‖∑ T ∈ Finset.univ.erase S, z ^ (m T) * (mass X T : ℂ)‖ <
    ‖z ^ (m S) * (mass X S : ℂ)‖ := by
  classical
  let f (T : Set.powersetCard ι k) := z ^ (m T) * (mass X T : ℂ)
  have hf (T : Set.powersetCard ι k) : ‖f T‖ = mass X T := by
    have hm : 0 ≤ mass X T := sq_nonneg _
    simp [f, hz, Real.norm_eq_abs, abs_of_nonneg hm]
  have hsum := Finset.sum_erase_add (s := (Finset.univ : Finset (Set.powersetCard ι k)))
    (f := fun T => mass X T) (Finset.mem_univ S)
  rw [mass_sum X hX] at hsum
  calc
    _ ≤ ∑ T ∈ Finset.univ.erase S, ‖f T‖ := norm_sum_le _ _
    _ = ∑ T ∈ Finset.univ.erase S, mass X T := by simp [hf]
    _ < mass X S := by linarith
    _ = ‖f S‖ := (hf S).symm

#print axioms weighted_gram_complex
#print axioms colored_gram
#print axioms majority_dominance

#print axioms sector_of_row_gap

#print axioms weighted_gram
#print axioms mass_sum
#print axioms sector

end PluckerSector
