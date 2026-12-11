import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import EnclosingTetrahedron.Certificates
import EnclosingTetrahedron.Normalization

/-!
# Tilted Stars, Directional Contact Estimates, and Initial Localization

This module formalizes Sections 3–5 of `report.tex`:
- **Section 3**: Four tilted supporting stars `starTet α K i`, volume lower bound eq. (4),
  averaged width inequality eq. (5) (`star_avg_bound`), and individual degree bound eq. (6)
  (`degree_lower_bound` at `α = 0`).
- **Section 4**: **Lemma 3** (`intercept_ineq`, `intercept_prod_le`), extremal product bound
  (`prod_ge_extremal`), 3-variable AM–GM concavity interpolation (`geomMean3_concave_interp`),
  **Lemma 4** (`uniform_centroid_bound`, `centroid_tet_subset`, `directional_centroid_bound`).
- **Section 5**: Opposite supporting tetrahedron `oppTet`, master mixed-volume comparison eq. (6)
  (`master_comparison`), **Lemma 5** (`F_b0_antitone`), and initial localization
  (`initial_bounds`: `r ≤ R_val → l_val < L_param K ≤ R_val ∧ b_val < B_param K < B0_val`).
-/

open MeasureTheory Filter Topology Set
open scoped RealInnerProductSpace Pointwise

namespace EnclosingTetrahedron

noncomputable section

/-! ### Section 3: Four tilted supporting stars -/

/-- The four normals of the `i`-th tilted supporting star with parameter `α`. -/
def starNormal (α : ℝ) (i : Fin 4) : Fin 4 → Rd 3
  | 0 => -(vertP i 0) • EuclideanSpace.single 0 (1 : ℝ) + α • vertP i
  | 1 => -(vertP i 1) • EuclideanSpace.single 1 (1 : ℝ) + α • vertP i
  | 2 => -(vertP i 2) • EuclideanSpace.single 2 (1 : ℝ) + α • vertP i
  | 3 => (1 - 3 * α) • vertP i

/-- Supporting offset `h_{ij} = h_K(n_{ij})` of the `i`-th tilted star. -/
def starOffset (α : ℝ) (K : Set (Rd 3)) (i j : Fin 4) : ℝ :=
  supportFun K (starNormal α i j)

/-- Total intercept sum `H_i = ∑_j h_{ij}` of the `i`-th tilted star. -/
def starH (α : ℝ) (K : Set (Rd 3)) (i : Fin 4) : ℝ :=
  ∑ j : Fin 4, starOffset α K i j

/-- The `i`-th tilted supporting star tetrahedron `T_i = { x | ∀ j, ⟪n_{ij}, x⟫ ≤ h_{ij} }`. -/
def starTet (α : ℝ) (K : Set (Rd 3)) (i : Fin 4) : Set (Rd 3) :=
  { x | ∀ j : Fin 4, ⟪starNormal α i j, x⟫ ≤ starOffset α K i j }

lemma sum_starNormal (α : ℝ) (i : Fin 4) : ∑ j : Fin 4, starNormal α i j = 0 := by
  ext k
  fin_cases i <;> fin_cases k <;>
  · simp [Fin.sum_univ_four, starNormal, vertP]
    ring

lemma starNormal_det (α : ℝ) (i : Fin 4) :
    (Matrix.of fun r c : Fin 3 => starNormal α i r.castSucc c).det = -(1 - 3 * α) := by
  fin_cases i <;>
  · rw [Matrix.det_fin_three]
    simp [starNormal, vertP]
    ring

/-- The vertex obtained from `vertP i` by keeping coordinate `j` and flipping the other two. -/
private def flipVert (i : Fin 4) (j : Fin 3) : Fin 4 :=
  match i, j with
  | 0, 0 => 1 | 0, 1 => 2 | 0, 2 => 3
  | 1, 0 => 0 | 1, 1 => 3 | 1, 2 => 2
  | 2, 0 => 3 | 2, 1 => 0 | 2, 2 => 1
  | 3, 0 => 2 | 3, 1 => 1 | 3, 2 => 0

private lemma starNormal_decomp (α : ℝ) (i : Fin 4) (j : Fin 3) :
    starNormal α i j.castSucc =
      (1 - 2 * α) • (-(vertP i j) • EuclideanSpace.single j (1 : ℝ)) +
      α • (-vertP (flipVert i j)) := by
  ext k
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
  · simp [starNormal, flipVert, vertP]
    try ring

/-- Every tilted star `T_i` (`0 ≤ α < 1/3`) contains `K`, is a tetrahedron of volume
`H_i^3 / (6 * (1 - 3α))`, and satisfies `H_i^3 ≥ 432 * (1 - 3α)` when `minEnclosingVol K = 72`. -/
theorem starTet_props {K : Set (Rd 3)} (hKcomp : IsCompact K) (hPK : P_tet ⊆ K)
    (hmin : minEnclosingVol K = 72) {α : ℝ} (_hα0 : 0 ≤ α) (hα1 : α < 1 / 3) (i : Fin 4) :
    IsTetrahedron (starTet α K i) ∧ K ⊆ starTet α K i ∧
    0 < starH α K i ∧
    (volume (starTet α K i)).toReal = (starH α K i) ^ 3 / (6 * (1 - 3 * α)) ∧
    432 * (1 - 3 * α) ≤ (starH α K i) ^ 3 := by
  have h13 : 0 < 1 - 3 * α := by linarith
  have hKsub : K ⊆ starTet α K i := fun x hx j => inner_le_supportFun hKcomp hx (starNormal α i j)
  -- `starH α K i > 0` because `0 ∈ interior P_tet ⊆ K` and `starNormal α i 3 = (1 - 3α) • vertP i`.
  have hH_pos : 0 < starH α K i := by
    have h0K : (0 : Rd 3) ∈ K := hPK zero_mem_P_tet
    have hnn : ∀ j : Fin 4, 0 ≤ starOffset α K i j := fun j => by
      have := inner_le_supportFun hKcomp h0K (starNormal α i j)
      simpa [starOffset] using this
    have h3 : 0 < starOffset α K i 3 := by
      have := inner_le_supportFun hKcomp (hPK (vertP_mem_P_tet i)) (starNormal α i 3)
      simp only [starOffset, starNormal, inner_smul_left, RCLike.conj_to_real, vertP_inner_self] at this ⊢
      linarith
    have hsum : starH α K i = starOffset α K i 0 + starOffset α K i 1 +
        starOffset α K i 2 + starOffset α K i 3 := by simp [starH, Fin.sum_univ_four, add_assoc]
    linarith [hnn 0, hnn 1, hnn 2]
  have hdet_ne : (Matrix.of fun r c : Fin 3 => starNormal α i r.castSucc c).det ≠ 0 := by
    rw [starNormal_det]; linarith
  obtain ⟨hT, hvol⟩ := volume_slack_tetrahedron (starNormal α i) (starOffset α K i)
    (sum_starNormal α i) hdet_ne hH_pos
  rw [starNormal_det, abs_neg, abs_of_pos h13] at hvol
  change (volume (starTet α K i)).toReal = (starH α K i) ^ 3 / (6 * (1 - 3 * α)) at hvol
  have hSbdd : BddBelow { vol : ℝ | ∃ T, IsTetrahedron T ∧ K ⊆ T ∧ vol = (volume T).toReal } :=
    ⟨0, by rintro _ ⟨_, _, _, rfl⟩; exact ENNReal.toReal_nonneg⟩
  have hge : 72 ≤ (volume (starTet α K i)).toReal := by
    rw [← hmin]; exact csInf_le hSbdd ⟨starTet α K i, hT, hKsub, rfl⟩
  rw [hvol] at hge
  have hcube : 432 * (1 - 3 * α) ≤ (starH α K i) ^ 3 := by
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 6 * (1 - 3 * α))).mp hge
    linarith
  exact ⟨hT, hKsub, hH_pos, hvol, hcube⟩

/-- **Tilted-star average inequality** (eq. 5 of `report.tex`):
`(1/4) ∑_i H_i ≤ (1 - 2α) B + 3 - 9α + 3α L`. -/
theorem star_avg_bound {K : Set (Rd 3)} (hKcomp : IsCompact K) (hKne : K.Nonempty)
    (hsup_v : ∀ i : Fin 4, supportFun K (vertP i) = 3)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1 / 3) :
    (1 / 4 : ℝ) * ∑ i : Fin 4, starH α K i ≤
      (1 - 2 * α) * B_param K + 3 - 9 * α + 3 * α * L_param K := by
  have h12 : 0 ≤ 1 - 2 * α := by linarith
  have h13 : 0 ≤ 1 - 3 * α := by linarith
  have hle_j : ∀ (i : Fin 4) (j : Fin 3),
      starOffset α K i j.castSucc ≤
        (1 - 2 * α) * supportFun K (-(vertP i j) • EuclideanSpace.single j (1 : ℝ)) +
        α * supportFun K (-vertP (flipVert i j)) := by
    intro i j
    unfold starOffset
    rw [starNormal_decomp α i j]
    calc supportFun K ((1 - 2 * α) • (-(vertP i j) • EuclideanSpace.single j (1 : ℝ)) +
            α • (-vertP (flipVert i j)))
        ≤ supportFun K ((1 - 2 * α) • (-(vertP i j) • EuclideanSpace.single j (1 : ℝ))) +
          supportFun K (α • (-vertP (flipVert i j))) :=
            supportFun_subadd_dir hKcomp hKne _ _
      _ = (1 - 2 * α) * supportFun K (-(vertP i j) • EuclideanSpace.single j (1 : ℝ)) +
          α * supportFun K (-vertP (flipVert i j)) := by
            rw [supportFun_smul_dir hKcomp hKne h12, supportFun_smul_dir hKcomp hKne hα0]
  have h3 : ∀ i : Fin 4, starOffset α K i 3 = 3 * (1 - 3 * α) := fun i => by
    simp only [starOffset, starNormal, supportFun_smul_dir hKcomp hKne h13, hsup_v i]; ring
  have hsum_le : ∑ i : Fin 4, starH α K i ≤
      4 * ((1 - 2 * α) * B_param K + 3 - 9 * α + 3 * α * L_param K) := by
    have h00 := hle_j 0 0; have h01 := hle_j 0 1; have h02 := hle_j 0 2
    have h10 := hle_j 1 0; have h11 := hle_j 1 1; have h12' := hle_j 1 2
    have h20 := hle_j 2 0; have h21 := hle_j 2 1; have h22 := hle_j 2 2
    have h30 := hle_j 3 0; have h31 := hle_j 3 1; have h32 := hle_j 3 2
    have hc0 : (0 : Fin 3).castSucc = (0 : Fin 4) := rfl
    have hc1 : (1 : Fin 3).castSucc = (1 : Fin 4) := rfl
    have hc2 : (2 : Fin 3).castSucc = (2 : Fin 4) := rfl
    simp only [hc0, hc1, hc2, vertP, flipVert, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, neg_neg, one_smul, neg_one_smul] at h00 h01 h02 h10 h11 h12' h20 h21 h22 h30 h31 h32
    simp only [starH, B_param, L_param, vertP, Fin.sum_univ_four, Fin.sum_univ_three, h3]
    linarith
  linarith

/-- Degree sum `d_i = ∑_{j ≠ i} b_{ij}` from Section 3 (eq. 6). -/
def dParam (K : Set (Rd 3)) (i : Fin 4) : ℝ :=
  ∑ j ∈ Finset.univ.erase i, bParam K i j

lemma bParam_symm (K : Set (Rd 3)) (i j : Fin 4) : bParam K i j = bParam K j i := by
  simp only [bParam, add_comm (vertP i) (vertP j)]

lemma sum_dParam_eq {K : Set (Rd 3)} (hKcomp : IsCompact K) (hKne : K.Nonempty) :
    ∑ i : Fin 4, dParam K i = 2 * (B_param K - 3) := by
  rw [B_param_eq_three_add_sum_bParam hKcomp hKne]
  simp only [dParam, Fin.sum_univ_four]
  have h0 : (Finset.univ.erase (0 : Fin 4)) = {1, 2, 3} := by decide
  have h1 : (Finset.univ.erase (1 : Fin 4)) = {0, 2, 3} := by decide
  have h2 : (Finset.univ.erase (2 : Fin 4)) = {0, 1, 3} := by decide
  have h3 : (Finset.univ.erase (3 : Fin 4)) = {0, 1, 2} := by decide
  rw [h0, h1, h2, h3]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq,
    or_self, not_false_eq_true, Finset.sum_singleton]
  rw [bParam_symm K 1 0, bParam_symm K 2 0, bParam_symm K 2 1,
    bParam_symm K 3 0, bParam_symm K 3 1, bParam_symm K 3 2]
  ring

/-- At `α = 0`, `H_i = 6 + 2 d_i` and hence `d_cap < dParam K i` (eq. 6 of `report.tex`). -/
theorem degree_lower_bound {K : Set (Rd 3)} (hKcomp : IsCompact K) (hPK : P_tet ⊆ K)
    (hmin : minEnclosingVol K = 72) (hsup_v : ∀ i : Fin 4, supportFun K (vertP i) = 3)
    (i : Fin 4) :
    starH 0 K i = 6 + 2 * dParam K i ∧ d_cap < dParam K i := by
  have h01 : -(vertP 0 + vertP 1) = (2 : ℝ) • (-EuclideanSpace.single 0 (1 : ℝ)) := by
    ext k; fin_cases k <;> (simp [vertP]; try norm_num)
  have h02 : -(vertP 0 + vertP 2) = (2 : ℝ) • (-EuclideanSpace.single 1 (1 : ℝ)) := by
    ext k; fin_cases k <;> (simp [vertP]; try norm_num)
  have h03 : -(vertP 0 + vertP 3) = (2 : ℝ) • (-EuclideanSpace.single 2 (1 : ℝ)) := by
    ext k; fin_cases k <;> (simp [vertP]; try norm_num)
  have h12 : -(vertP 1 + vertP 2) = (2 : ℝ) • (EuclideanSpace.single 2 (1 : ℝ)) := by
    ext k; fin_cases k <;> (simp [vertP]; try norm_num)
  have h13 : -(vertP 1 + vertP 3) = (2 : ℝ) • (EuclideanSpace.single 1 (1 : ℝ)) := by
    ext k; fin_cases k <;> (simp [vertP]; try norm_num)
  have h23 : -(vertP 2 + vertP 3) = (2 : ℝ) • (EuclideanSpace.single 0 (1 : ℝ)) := by
    ext k; fin_cases k <;> (simp [vertP]; try norm_num)
  have hH_eq : starH 0 K i = 6 + 2 * dParam K i := by
    have he0 : (Finset.univ.erase (0 : Fin 4)) = {1, 2, 3} := by decide
    have he1 : (Finset.univ.erase (1 : Fin 4)) = {0, 2, 3} := by decide
    have he2 : (Finset.univ.erase (2 : Fin 4)) = {0, 1, 3} := by decide
    have he3 : (Finset.univ.erase (3 : Fin 4)) = {0, 1, 2} := by decide
    match i with
    | 0 =>
      simp only [starH, starOffset, dParam, he0, Fin.sum_univ_four, Finset.sum_insert,
        Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self, not_false_eq_true,
        Finset.sum_singleton, starNormal, zero_smul, add_zero, mul_zero, sub_zero,
        one_smul, hsup_v 0, bParam, h01, h02, h03,
        supportFun_smul_dir hKcomp ⟨0, hPK zero_mem_P_tet⟩ (by norm_num : (0 : ℝ) ≤ 2)]
      simp only [vertP, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, neg_one_smul]
      ring
    | 1 =>
      simp only [dParam, he1, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
        Fin.reduceEq, or_self, not_false_eq_true, Finset.sum_singleton]
      rw [bParam_symm K 1 0]
      simp only [starH, starOffset, Fin.sum_univ_four, starNormal, zero_smul, add_zero, mul_zero,
        sub_zero, one_smul, hsup_v 1, bParam, h01, h12, h13,
        supportFun_smul_dir hKcomp ⟨0, hPK zero_mem_P_tet⟩ (by norm_num : (0 : ℝ) ≤ 2)]
      simp only [vertP, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, neg_neg, one_smul, neg_one_smul]
      ring
    | 2 =>
      simp only [dParam, he2, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
        Fin.reduceEq, or_self, not_false_eq_true, Finset.sum_singleton]
      rw [bParam_symm K 2 0, bParam_symm K 2 1]
      simp only [starH, starOffset, Fin.sum_univ_four, starNormal, zero_smul, add_zero, mul_zero,
        sub_zero, one_smul, hsup_v 2, bParam, h02, h12, h23,
        supportFun_smul_dir hKcomp ⟨0, hPK zero_mem_P_tet⟩ (by norm_num : (0 : ℝ) ≤ 2)]
      simp only [vertP, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, neg_neg, one_smul, neg_one_smul]
      ring
    | 3 =>
      simp only [dParam, he3, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
        Fin.reduceEq, or_self, not_false_eq_true, Finset.sum_singleton]
      rw [bParam_symm K 3 0, bParam_symm K 3 1, bParam_symm K 3 2]
      simp only [starH, starOffset, Fin.sum_univ_four, starNormal, zero_smul, add_zero, mul_zero,
        sub_zero, one_smul, hsup_v 3, bParam, h03, h13, h23,
        supportFun_smul_dir hKcomp ⟨0, hPK zero_mem_P_tet⟩ (by norm_num : (0 : ℝ) ≤ 2)]
      simp only [vertP, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, neg_neg, one_smul, neg_one_smul]
      ring
  refine ⟨hH_eq, ?_⟩
  have ⟨_, _, hHpos, _, hcube⟩ := starTet_props hKcomp hPK hmin le_rfl (by norm_num) i
  rw [hH_eq] at hHpos hcube
  have h54 : (54 : ℝ) ≤ (3 + dParam K i) ^ 3 := by linarith
  have hlt : (3 + d_cap) ^ 3 < (3 + dParam K i) ^ 3 := cert_d_cap.trans_le h54
  by_contra hle
  push Not at hle
  have h3pos : 0 < 3 + dParam K i := by linarith
  have hpow : (3 + dParam K i) ^ 3 ≤ (3 + d_cap) ^ 3 :=
    pow_le_pow_left₀ h3pos.le (by linarith) 3
  linarith

/-! ### Section 4: Directional contact estimates (Lemmas 3 & 4) -/

/-- **Lemma 3 (Intercept inequality, polynomial form):**
Let `W = convexHull ℝ (Set.range v)` be a tetrahedron enclosing `K` with `0 < minEnclosingVol K`
and `ρ = (volume W).toReal / minEnclosingVol K`. Let `ℓ x = ⟪u, x⟫ + c_off` be an affine
functional with `ℓ (v 0) = 0`, `w j = ℓ (v j.succ) ≥ 0` (`j : Fin 3`), and `∀ x ∈ K, ℓ x ≤ h`.
Then for every `c₀ ≥ 0` with `0 ≤ h + c₀`,
`(w 0 + c₀) * (w 1 + c₀) * (w 2 + c₀) ≤ ρ * (h + c₀) ^ 3`. -/
theorem intercept_ineq {K : Set (Rd 3)} {v : Fin 4 → Rd 3} (hAI : AffineIndependent ℝ v)
    (hKW : K ⊆ convexHull ℝ (Set.range v)) (hmin_pos : 0 < minEnclosingVol K)
    (u : Rd 3) (c_off h c₀ : ℝ)
    (h0 : ⟪u, v 0⟫ + c_off = 0)
    (hw : ∀ j : Fin 3, 0 ≤ ⟪u, v j.succ⟫ + c_off)
    (hK_le : ∀ x ∈ K, ⟪u, x⟫ + c_off ≤ h)
    (hc₀ : 0 ≤ c₀) (hhc₀ : 0 ≤ h + c₀) :
    let w : Fin 3 → ℝ := fun j => ⟪u, v j.succ⟫ + c_off
    let ρ : ℝ := (volume (convexHull ℝ (Set.range v))).toReal / minEnclosingVol K
    (w 0 + c₀) * (w 1 + c₀) * (w 2 + c₀) ≤ ρ * (h + c₀) ^ 3 := by
  intro w ρ
  have hρ_pos : 0 < ρ := by
    have hSbdd : BddBelow { vol : ℝ | ∃ T, IsTetrahedron T ∧ K ⊆ T ∧ vol = (volume T).toReal } :=
      ⟨0, by rintro _ ⟨_, _, _, rfl⟩; exact ENNReal.toReal_nonneg⟩
    have hge : minEnclosingVol K ≤ (volume (convexHull ℝ (Set.range v))).toReal :=
      csInf_le hSbdd ⟨_, ⟨v, hAI, rfl⟩, hKW, rfl⟩
    exact div_pos (hmin_pos.trans_le hge) hmin_pos
  by_cases hprod0 : (w 0 + c₀) * (w 1 + c₀) * (w 2 + c₀) = 0
  · rw [hprod0]; positivity
  · have hw_pos : ∀ j : Fin 3, 0 < w j + c₀ := fun j => by
      have hnn : 0 ≤ w j + c₀ := by linarith [hw j]
      refine lt_of_le_of_ne hnn fun heq => hprod0 ?_
      match j with
      | 0 => simp [← heq]
      | 1 => simp [← heq]
      | 2 => simp [← heq]
    have hhc₀_pos : 0 < h + c₀ := by
      refine lt_of_le_of_ne hhc₀ fun heq => ?_
      -- If `h + c₀ = 0`, then `K` would sit in `{ ∑ (w_j + c₀) y_j ≤ 0 } ∩ { y_j ≥ 0 } = { v 0 }`,
      -- which is contained in arbitrarily small tetrahedra, contradicting `0 < minEnclosingVol K`.
      have hK_eq : ∀ x ∈ K, x = v 0 := by
        intro x hx
        have hxW := hKW hx
        rw [convexHull_fin4_eq_vadd_image] at hxW
        rcases hxW with ⟨_, ⟨a, ⟨ha0, ha1, ha2, hasum⟩, rfl⟩, rfl⟩
        have hlin : ⟪u, v 0 +ᵥ tetEdgeMap v a⟫ + c_off =
            w 0 * a 0 + w 1 * a 1 + w 2 * a 2 := by
          have h1 : v 0 +ᵥ tetEdgeMap v a =
              v 0 + a 0 • (v 1 - v 0) + a 1 • (v 2 - v 0) + a 2 • (v 3 - v 0) := by
            ext k
            rw [vadd_eq_add, PiLp.add_apply, tetEdgeMap_apply, Fin.sum_univ_three]
            simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
              Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
            have hs2 : Fin.succ (2 : Fin 3) = (3 : Fin 4) := rfl
            rw [hs2]
            ring
          rw [h1]
          simp only [inner_add_right, inner_smul_right, inner_sub_right]
          have hs2 : Fin.succ (2 : Fin 3) = (3 : Fin 4) := rfl
          dsimp only [w, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
          rw [hs2, show ⟪u, v 0⟫ = -c_off by linarith]
          ring
        have hle := hK_le _ hx
        dsimp only at hle
        rw [hlin] at hle
        have hsum_le : (w 0 + c₀) * a 0 + (w 1 + c₀) * a 1 + (w 2 + c₀) * a 2 ≤ 0 := by nlinarith
        have ha00 : a 0 = 0 := by nlinarith [hw_pos 0, hw_pos 1, hw_pos 2]
        have ha10 : a 1 = 0 := by nlinarith [hw_pos 0, hw_pos 1, hw_pos 2]
        have ha20 : a 2 = 0 := by nlinarith [hw_pos 0, hw_pos 1, hw_pos 2]
        have ha_zero : a = 0 := by ext k; match k with | 0 => exact ha00 | 1 => exact ha10 | 2 => exact ha20
        dsimp only
        rw [ha_zero, map_zero]; simp
      -- A singleton `{v 0}` is contained in `v 0 + ε • P_tet` of arbitrarily small volume!
      have hSbdd : BddBelow { vol : ℝ | ∃ T, IsTetrahedron T ∧ K ⊆ T ∧ vol = (volume T).toReal } :=
        ⟨0, by rintro _ ⟨_, _, _, rfl⟩; exact ENNReal.toReal_nonneg⟩
      have hle_eps : ∀ ε : ℝ, 0 < ε → minEnclosingVol K ≤ ε ^ 3 * (8 / 3) := by
        intro ε hε
        let Tε : Set (Rd 3) := v 0 +ᵥ (ε • P_tet)
        have hTε : IsTetrahedron Tε := by
          have hP_AI : AffineIndependent ℝ vertP := by
            rw [affineIndependent_iff_tetEdgeMatrix_det_ne_zero, Matrix.det_fin_three]
            simp [tetEdgeMatrix, vertP]; norm_num
          let Slin : Rd 3 ≃ₗ[ℝ] Rd 3 :=
            { toFun := fun x => ε • x
              invFun := fun x => ε⁻¹ • x
              left_inv := fun x => inv_smul_smul₀ hε.ne' x
              right_inv := fun x => smul_inv_smul₀ hε.ne' x
              map_add' := fun x y => smul_add ε x y
              map_smul' := fun c x => by rw [smul_smul, mul_comm, ← smul_smul]; rfl }
          let A : Rd 3 ≃ᵃ[ℝ] Rd 3 := Slin.toAffineEquiv.trans (AffineEquiv.vaddConst ℝ (v 0))
          have himg : A '' P_tet = Tε := by
            ext x; simp [A, Slin, Tε, Set.mem_vadd_set, Set.mem_smul_set, vadd_eq_add, add_comm]
          rw [← himg]
          exact isTetrahedron_image_affineEquiv A ⟨vertP, hP_AI, P_tet_eq_convexHull⟩
        have hKsub : K ⊆ Tε := fun x hx => by
          rw [hK_eq x hx]
          exact ⟨0, ⟨0, zero_mem_P_tet, smul_zero ε⟩, by simp⟩
        have hvolε : (volume Tε).toReal = ε ^ 3 * (8 / 3) := by
          simp only [Tε, measure_vadd, Measure.addHaar_smul, finrank_euclideanSpace_fin,
            abs_of_pos (pow_pos hε 3), ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hε.le 3),
            volume_P_tet]
        rw [← hvolε]
        exact csInf_le hSbdd ⟨Tε, hTε, hKsub, rfl⟩
      let ε : ℝ := min 1 (minEnclosingVol K / 10)
      have hε : 0 < ε := lt_min zero_lt_one (by positivity)
      have h1 := hle_eps ε hε
      have hε1 : ε ≤ 1 := min_le_left _ _
      have hε2 : ε ≤ minEnclosingVol K / 10 := min_le_right _ _
      have hε3 : ε ^ 3 ≤ ε := by
        calc ε ^ 3 = ε ^ 2 * ε := by ring
          _ ≤ 1 * ε := mul_le_mul_of_nonneg_right (by nlinarith) hε.le
          _ = ε := one_mul ε
      linarith
    -- Build the scaled enclosing tetrahedron `W' = conv(v')` with `v' 0 = v 0` and
    -- `v' (j + 1) = v 0 + ((h + c₀) / (w j + c₀)) • (v (j + 1) - v 0)`.
    let s : Fin 3 → ℝ := fun j => (h + c₀) / (w j + c₀)
    have hs_pos : ∀ j : Fin 3, 0 < s j := fun j => div_pos hhc₀_pos (hw_pos j)
    let v' : Fin 4 → Rd 3
      | 0 => v 0
      | 1 => v 0 + s 0 • (v 1 - v 0)
      | 2 => v 0 + s 1 • (v 2 - v 0)
      | 3 => v 0 + s 2 • (v 3 - v 0)
    have hK_sub_v' : K ⊆ convexHull ℝ (Set.range v') := by
      intro x hx
      have hxW := hKW hx
      rw [convexHull_fin4_eq_vadd_image] at hxW ⊢
      rcases hxW with ⟨_, ⟨a, ⟨ha0, ha1, ha2, hasum⟩, rfl⟩, rfl⟩
      have hlin : ⟪u, v 0 +ᵥ tetEdgeMap v a⟫ + c_off =
          w 0 * a 0 + w 1 * a 1 + w 2 * a 2 := by
        have h1 : v 0 +ᵥ tetEdgeMap v a =
            v 0 + a 0 • (v 1 - v 0) + a 1 • (v 2 - v 0) + a 2 • (v 3 - v 0) := by
          ext k
          rw [vadd_eq_add, PiLp.add_apply, tetEdgeMap_apply, Fin.sum_univ_three]
          simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
            Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
          have hs2 : Fin.succ (2 : Fin 3) = (3 : Fin 4) := rfl
          rw [hs2]
          ring
        rw [h1]
        simp only [inner_add_right, inner_smul_right, inner_sub_right]
        have hs2 : Fin.succ (2 : Fin 3) = (3 : Fin 4) := rfl
        dsimp only [w, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
        rw [hs2, show ⟪u, v 0⟫ = -c_off by linarith]
        ring
      have hle := hK_le _ hx
      dsimp only at hle
      rw [hlin] at hle
      let a' : Rd 3 := !₂[(s 0)⁻¹ * a 0, (s 1)⁻¹ * a 1, (s 2)⁻¹ * a 2]
      refine ⟨tetEdgeMap v' a', ⟨a', ?_, rfl⟩, ?_⟩
      · refine ⟨mul_nonneg (inv_nonneg.mpr (hs_pos 0).le) ha0,
          mul_nonneg (inv_nonneg.mpr (hs_pos 1).le) ha1,
          mul_nonneg (inv_nonneg.mpr (hs_pos 2).le) ha2, ?_⟩
        change (s 0)⁻¹ * a 0 + (s 1)⁻¹ * a 1 + (s 2)⁻¹ * a 2 ≤ 1
        have hinv : ∀ j : Fin 3, (s j)⁻¹ = (w j + c₀) / (h + c₀) := fun j => inv_div _ _
        rw [hinv 0, hinv 1, hinv 2]
        have hnum : (w 0 + c₀) * a 0 + (w 1 + c₀) * a 1 + (w 2 + c₀) * a 2 ≤ h + c₀ := by nlinarith
        have hsum_eq : (w 0 + c₀) / (h + c₀) * a 0 + (w 1 + c₀) / (h + c₀) * a 1 +
            (w 2 + c₀) / (h + c₀) * a 2 =
            ((w 0 + c₀) * a 0 + (w 1 + c₀) * a 1 + (w 2 + c₀) * a 2) / (h + c₀) := by ring
        rw [hsum_eq, div_le_one hhc₀_pos]
        exact hnum
      · ext k
        dsimp only
        rw [vadd_eq_add, vadd_eq_add, PiLp.add_apply, PiLp.add_apply, tetEdgeMap_apply, tetEdgeMap_apply,
          Fin.sum_univ_three, Fin.sum_univ_three]
        simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
        have hs2 : Fin.succ (2 : Fin 3) = (3 : Fin 4) := rfl
        rw [hs2]
        simp only [v', a', PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
          add_sub_cancel_left, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons]
        have h1 : s 0 * (v 1 k - v 0 k) * ((s 0)⁻¹ * a 0) = (v 1 k - v 0 k) * a 0 := by
          field_simp [(hs_pos 0).ne']
        have h2 : s 1 * (v 2 k - v 0 k) * ((s 1)⁻¹ * a 1) = (v 2 k - v 0 k) * a 1 := by
          field_simp [(hs_pos 1).ne']
        have h3 : s 2 * (v 3 k - v 0 k) * ((s 2)⁻¹ * a 2) = (v 3 k - v 0 k) * a 2 := by
          field_simp [(hs_pos 2).ne']
        linarith
    have hdet' : (tetEdgeMatrix v').det = s 0 * s 1 * s 2 * (tetEdgeMatrix v).det := by
      rw [Matrix.det_fin_three, Matrix.det_fin_three]
      simp only [tetEdgeMatrix, Matrix.of_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
      have hs2 : Fin.succ (2 : Fin 3) = (3 : Fin 4) := rfl
      rw [hs2]
      simp only [v', PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        add_sub_cancel_left]
      ring
    have hAI' : AffineIndependent ℝ v' := by
      rw [affineIndependent_iff_tetEdgeMatrix_det_ne_zero, hdet']
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (hs_pos 0).ne' (hs_pos 1).ne') (hs_pos 2).ne')
        ((affineIndependent_iff_tetEdgeMatrix_det_ne_zero v).mp hAI)
    have hSbdd : BddBelow { vol : ℝ | ∃ T, IsTetrahedron T ∧ K ⊆ T ∧ vol = (volume T).toReal } :=
      ⟨0, by rintro _ ⟨_, _, _, rfl⟩; exact ENNReal.toReal_nonneg⟩
    have hge : minEnclosingVol K ≤ (volume (convexHull ℝ (Set.range v'))).toReal :=
      csInf_le hSbdd ⟨_, ⟨v', hAI', rfl⟩, hK_sub_v', rfl⟩
    rw [volume_convexHull_fin4, hdet', abs_mul,
      abs_of_pos (mul_pos (mul_pos (hs_pos 0) (hs_pos 1)) (hs_pos 2))] at hge
    have hvolW : (volume (convexHull ℝ (Set.range v))).toReal = |(tetEdgeMatrix v).det| / 6 :=
      volume_convexHull_fin4 v
    have hs_prod : s 0 * s 1 * s 2 = (h + c₀) ^ 3 / ((w 0 + c₀) * (w 1 + c₀) * (w 2 + c₀)) := by
      dsimp only [s]; rw [div_mul_div_comm, div_mul_div_comm]; ring
    have hprod_pos : 0 < (w 0 + c₀) * (w 1 + c₀) * (w 2 + c₀) :=
      mul_pos (mul_pos (hw_pos 0) (hw_pos 1)) (hw_pos 2)
    have hge' : 1 ≤ ρ * ((h + c₀) ^ 3 / ((w 0 + c₀) * (w 1 + c₀) * (w 2 + c₀))) := by
      have h1 : s 0 * s 1 * s 2 * |(tetEdgeMatrix v).det| / 6 =
          (s 0 * s 1 * s 2) * (volume (convexHull ℝ (Set.range v))).toReal := by rw [hvolW]; ring
      rw [h1, hs_prod] at hge
      dsimp only [ρ]
      rw [div_mul_eq_mul_div, one_le_div hmin_pos]
      linarith
    have h2 : 1 ≤ (ρ * (h + c₀) ^ 3) / ((w 0 + c₀) * (w 1 + c₀) * (w 2 + c₀)) := by
      rwa [← mul_div_assoc] at hge'
    exact (one_le_div hprod_pos).mp h2

/-- Second part of **Lemma 3**: for `0 ≤ k < 1` (with `h ≤ 1`), `∏_j (1 + k (w_j - h)) ≤ ρ`. -/
theorem intercept_prod_le {K : Set (Rd 3)} {v : Fin 4 → Rd 3} (hAI : AffineIndependent ℝ v)
    (hKW : K ⊆ convexHull ℝ (Set.range v)) (hmin_pos : 0 < minEnclosingVol K)
    (u : Rd 3) (c_off h k : ℝ)
    (h0 : ⟪u, v 0⟫ + c_off = 0)
    (hw : ∀ j : Fin 3, 0 ≤ ⟪u, v j.succ⟫ + c_off)
    (hK_le : ∀ x ∈ K, ⟪u, x⟫ + c_off ≤ h)
    (hh_le1 : h ≤ 1) (hk0 : 0 ≤ k) (hk1 : k < 1) :
    let w : Fin 3 → ℝ := fun j => ⟪u, v j.succ⟫ + c_off
    let ρ : ℝ := (volume (convexHull ℝ (Set.range v))).toReal / minEnclosingVol K
    (1 + k * (w 0 - h)) * (1 + k * (w 1 - h)) * (1 + k * (w 2 - h)) ≤ ρ := by
  intro w ρ
  rcases eq_or_lt_of_le hk0 with rfl | hkp
  · simp only [zero_mul, add_zero, mul_one]
    have hSbdd : BddBelow { vol : ℝ | ∃ T, IsTetrahedron T ∧ K ⊆ T ∧ vol = (volume T).toReal } :=
      ⟨0, by rintro _ ⟨_, _, _, rfl⟩; exact ENNReal.toReal_nonneg⟩
    have hge : minEnclosingVol K ≤ (volume (convexHull ℝ (Set.range v))).toReal :=
      csInf_le hSbdd ⟨_, ⟨v, hAI, rfl⟩, hKW, rfl⟩
    exact (one_le_div hmin_pos).mpr hge
  · let c₀ : ℝ := k⁻¹ - h
    have hc₀ : 0 ≤ c₀ := by
      have h1 : 1 < k⁻¹ := one_lt_inv₀ hkp |>.mpr hk1
      dsimp [c₀]; linarith
    have hhc₀ : h + c₀ = k⁻¹ := by dsimp [c₀]; ring
    have hineq := intercept_ineq hAI hKW hmin_pos u c_off h c₀ h0 hw hK_le hc₀
      (by rw [hhc₀]; exact inv_nonneg.mpr hkp.le)
    rw [hhc₀] at hineq
    have hmul : (1 + k * (w 0 - h)) * (1 + k * (w 1 - h)) * (1 + k * (w 2 - h)) =
        k ^ 3 * ((w 0 + c₀) * (w 1 + c₀) * (w 2 + c₀)) := by
      dsimp only [c₀]; field_simp [hkp.ne']; ring
    rw [hmul]
    calc k ^ 3 * ((w 0 + c₀) * (w 1 + c₀) * (w 2 + c₀))
        ≤ k ^ 3 * (ρ * (k⁻¹) ^ 3) := mul_le_mul_of_nonneg_left hineq (pow_nonneg hkp.le 3)
      _ = ρ := by field_simp [hkp.ne']

/-- Extremal lower bound on `(w₀ + c₀)(w₁ + c₀)(w₂ + c₀)` for `w_j ∈ [0, 1]` with `max w_j = 1`
and `θ = w₀ + w₁ + w₂`. -/
theorem prod_ge_extremal {w : Fin 3 → ℝ} (hw0 : ∀ j, 0 ≤ w j) (hw1 : ∀ j, w j ≤ 1)
    (hmax : ∃ j : Fin 3, w j = 1) {c₀ : ℝ} (hc₀ : 0 ≤ c₀) :
    let θ := w 0 + w 1 + w 2
    (θ ≤ 2 → (1 + c₀) * (θ - 1 + c₀) * c₀ ≤ (w 0 + c₀) * (w 1 + c₀) * (w 2 + c₀)) ∧
    (2 ≤ θ → (1 + c₀) ^ 2 * (θ - 2 + c₀) ≤ (w 0 + c₀) * (w 1 + c₀) * (w 2 + c₀)) := by
  intro θ
  have h2 : ∀ a b : ℝ, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 →
      (a + b ≤ 1 → (a + b + c₀) * c₀ ≤ (a + c₀) * (b + c₀)) ∧
      (1 ≤ a + b → (1 + c₀) * (a + b - 1 + c₀) ≤ (a + c₀) * (b + c₀)) := by
    intro a b ha0 ha1 hb0 hb1
    exact ⟨fun _ => by nlinarith, fun _ => by nlinarith⟩
  obtain ⟨j₀, hj₀⟩ := hmax
  match j₀ with
  | 0 =>
    have ⟨hlo, hhi⟩ := h2 (w 1) (w 2) (hw0 1) (hw1 1) (hw0 2) (hw1 2)
    refine ⟨fun hle => ?_, fun hge => ?_⟩
    · have h1 := hlo (by dsimp [θ] at hle; linarith)
      have hθ : θ - 1 = w 1 + w 2 := by dsimp [θ]; linarith
      rw [hj₀, hθ]; nlinarith [hw0 0]
    · have h1 := hhi (by dsimp [θ] at hge; linarith)
      have hθ : θ - 2 = w 1 + w 2 - 1 := by dsimp [θ]; linarith
      rw [hj₀, hθ]; nlinarith [hw0 0]
  | 1 =>
    have ⟨hlo, hhi⟩ := h2 (w 0) (w 2) (hw0 0) (hw1 0) (hw0 2) (hw1 2)
    refine ⟨fun hle => ?_, fun hge => ?_⟩
    · have h1 := hlo (by dsimp [θ] at hle; linarith)
      have hθ : θ - 1 = w 0 + w 2 := by dsimp [θ]; linarith
      rw [hj₀, hθ]; nlinarith [hw0 1]
    · have h1 := hhi (by dsimp [θ] at hge; linarith)
      have hθ : θ - 2 = w 0 + w 2 - 1 := by dsimp [θ]; linarith
      rw [hj₀, hθ]; nlinarith [hw0 1]
  | 2 =>
    have ⟨hlo, hhi⟩ := h2 (w 0) (w 1) (hw0 0) (hw1 0) (hw0 1) (hw1 1)
    refine ⟨fun hle => ?_, fun hge => ?_⟩
    · have h1 := hlo (by dsimp [θ] at hle; linarith)
      have hθ : θ - 1 = w 0 + w 1 := by dsimp [θ]; linarith
      rw [hj₀, hθ]; nlinarith [hw0 2]
    · have h1 := hhi (by dsimp [θ] at hge; linarith)
      have hθ : θ - 2 = w 0 + w 1 - 1 := by dsimp [θ]; linarith
      rw [hj₀, hθ]; nlinarith [hw0 2]

/-- **3-variable geometric mean concavity** (purely algebraic via 3-variable AM–GM):
for `a_i, b_i ≥ 0` and `t ∈ [0, 1]`, if `A^3 ≤ a₁ a₂ a₃` and `B^3 ≤ b₁ b₂ b₃` (`A, B ≥ 0`), then
`((1 - t) A + t B)^3 ≤ ((1 - t) a₁ + t b₁) * ((1 - t) a₂ + t b₂) * ((1 - t) a₃ + t b₃)`. -/
theorem geomMean3_concave_interp {a₁ a₂ a₃ b₁ b₂ b₃ A B t : ℝ}
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (ha₃ : 0 ≤ a₃)
    (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂) (hb₃ : 0 ≤ b₃)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hA3 : A ^ 3 ≤ a₁ * a₂ * a₃) (hB3 : B ^ 3 ≤ b₁ * b₂ * b₃)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ((1 - t) * A + t * B) ^ 3 ≤
      ((1 - t) * a₁ + t * b₁) * ((1 - t) * a₂ + t * b₂) * ((1 - t) * a₃ + t * b₃) := by
  let x₁ := (1 - t) * a₁ + t * b₁
  let x₂ := (1 - t) * a₂ + t * b₂
  let x₃ := (1 - t) * a₃ + t * b₃
  have hx₁ : 0 ≤ x₁ := by dsimp [x₁]; nlinarith
  have hx₂ : 0 ≤ x₂ := by dsimp [x₂]; nlinarith
  have hx₃ : 0 ≤ x₃ := by dsimp [x₃]; nlinarith
  by_cases hx0 : x₁ = 0 ∨ x₂ = 0 ∨ x₃ = 0
  · -- If some `x_i = 0`, then either `t = 0` (so `a_i = 0`, `A = 0`), `t = 1` (`B = 0`), or both `a_i = b_i = 0`.
    have hzero_case : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → (1 - t) * a + t * b = 0 →
        ((1 - t) * a = 0 ∧ t * b = 0) := fun ha hb h =>
      ⟨by nlinarith, by nlinarith⟩
    have hAB0 : (1 - t) * A + t * B = 0 := by
      rcases hx0 with h1 | h2 | h3
      · obtain ⟨ha0, hb0⟩ := hzero_case ha₁ hb₁ h1
        have h1' : (1 - t) * A = 0 := by
          rcases mul_eq_zero.mp ha0 with h | h
          · rw [h, zero_mul]
          · rw [h, zero_mul, zero_mul] at hA3
            have hA0 : A = 0 := eq_zero_of_pow_eq_zero (le_antisymm hA3 (pow_nonneg hA 3))
            rw [hA0, mul_zero]
        have h2' : t * B = 0 := by
          rcases mul_eq_zero.mp hb0 with h | h
          · rw [h, zero_mul]
          · rw [h, zero_mul, zero_mul] at hB3
            have hB0 : B = 0 := eq_zero_of_pow_eq_zero (le_antisymm hB3 (pow_nonneg hB 3))
            rw [hB0, mul_zero]
        linarith
      · obtain ⟨ha0, hb0⟩ := hzero_case ha₂ hb₂ h2
        have h1' : (1 - t) * A = 0 := by
          rcases mul_eq_zero.mp ha0 with h | h
          · rw [h, zero_mul]
          · rw [h, mul_zero, zero_mul] at hA3
            have hA0 : A = 0 := eq_zero_of_pow_eq_zero (le_antisymm hA3 (pow_nonneg hA 3))
            rw [hA0, mul_zero]
        have h2' : t * B = 0 := by
          rcases mul_eq_zero.mp hb0 with h | h
          · rw [h, zero_mul]
          · rw [h, mul_zero, zero_mul] at hB3
            have hB0 : B = 0 := eq_zero_of_pow_eq_zero (le_antisymm hB3 (pow_nonneg hB 3))
            rw [hB0, mul_zero]
        linarith
      · obtain ⟨ha0, hb0⟩ := hzero_case ha₃ hb₃ h3
        have h1' : (1 - t) * A = 0 := by
          rcases mul_eq_zero.mp ha0 with h | h
          · rw [h, zero_mul]
          · rw [h, mul_zero] at hA3
            have hA0 : A = 0 := eq_zero_of_pow_eq_zero (le_antisymm hA3 (pow_nonneg hA 3))
            rw [hA0, mul_zero]
        have h2' : t * B = 0 := by
          rcases mul_eq_zero.mp hb0 with h | h
          · rw [h, zero_mul]
          · rw [h, mul_zero] at hB3
            have hB0 : B = 0 := eq_zero_of_pow_eq_zero (le_antisymm hB3 (pow_nonneg hB 3))
            rw [hB0, mul_zero]
        linarith
    rw [hAB0, zero_pow (by norm_num)]; positivity
  · push Not at hx0
    have hx₁p : 0 < x₁ := lt_of_le_of_ne hx₁ (Ne.symm hx0.1)
    have hx₂p : 0 < x₂ := lt_of_le_of_ne hx₂ (Ne.symm hx0.2.1)
    have hx₃p : 0 < x₃ := lt_of_le_of_ne hx₃ (Ne.symm hx0.2.2)
    have hamgm : ∀ u v w : ℝ, 0 ≤ u → 0 ≤ v → 0 ≤ w →
        u * v * w ≤ ((u + v + w) / 3) ^ 3 := by
      intro u v w hu hv hw
      have h := Real.geom_mean_le_arith_mean3_weighted
        (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num : (0 : ℝ) ≤ 1 / 3)
        (by norm_num : (0 : ℝ) ≤ 1 / 3) hu hv hw (by norm_num)
      have hrhs : (1 / 3 : ℝ) * u + (1 / 3 : ℝ) * v + (1 / 3 : ℝ) * w = (u + v + w) / 3 := by ring
      rw [hrhs] at h
      have hpow := pow_le_pow_left₀ (by positivity) h 3
      have hlhs : (u ^ (1 / 3 : ℝ) * v ^ (1 / 3 : ℝ) * w ^ (1 / 3 : ℝ)) ^ 3 = u * v * w := by
        rw [mul_pow, mul_pow]
        have hr : ∀ z : ℝ, 0 ≤ z → (z ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = z := fun z hz => by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hz]; norm_num
        rw [hr u hu, hr v hv, hr w hw]
      rwa [hlhs] at hpow
    have hA_bound : A ^ 3 / (x₁ * x₂ * x₃) ≤ ((a₁ / x₁ + a₂ / x₂ + a₃ / x₃) / 3) ^ 3 := by
      calc A ^ 3 / (x₁ * x₂ * x₃) ≤ (a₁ * a₂ * a₃) / (x₁ * x₂ * x₃) :=
            div_le_div_of_nonneg_right hA3 (by positivity)
        _ = (a₁ / x₁) * (a₂ / x₂) * (a₃ / x₃) := by ring
        _ ≤ ((a₁ / x₁ + a₂ / x₂ + a₃ / x₃) / 3) ^ 3 :=
            hamgm _ _ _ (div_nonneg ha₁ hx₁) (div_nonneg ha₂ hx₂) (div_nonneg ha₃ hx₃)
    have hB_bound : B ^ 3 / (x₁ * x₂ * x₃) ≤ ((b₁ / x₁ + b₂ / x₂ + b₃ / x₃) / 3) ^ 3 := by
      calc B ^ 3 / (x₁ * x₂ * x₃) ≤ (b₁ * b₂ * b₃) / (x₁ * x₂ * x₃) :=
            div_le_div_of_nonneg_right hB3 (by positivity)
        _ = (b₁ / x₁) * (b₂ / x₂) * (b₃ / x₃) := by ring
        _ ≤ ((b₁ / x₁ + b₂ / x₂ + b₃ / x₃) / 3) ^ 3 :=
            hamgm _ _ _ (div_nonneg hb₁ hx₁) (div_nonneg hb₂ hx₂) (div_nonneg hb₃ hx₃)
    let M := (x₁ * x₂ * x₃) ^ (1 / 3 : ℝ)
    have hM_pos : 0 < M := Real.rpow_pos_of_pos (by positivity) _
    have hM3 : M ^ 3 = x₁ * x₂ * x₃ := by
      dsimp only [M]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    have hA_lin : A / M ≤ (a₁ / x₁ + a₂ / x₂ + a₃ / x₃) / 3 := by
      by_contra hgt; push Not at hgt
      have hpow : ((a₁ / x₁ + a₂ / x₂ + a₃ / x₃) / 3) ^ 3 < (A / M) ^ 3 :=
        pow_lt_pow_left₀ hgt (by positivity) (by norm_num)
      rw [div_pow A M 3, hM3] at hpow; linarith
    have hB_lin : B / M ≤ (b₁ / x₁ + b₂ / x₂ + b₃ / x₃) / 3 := by
      by_contra hgt; push Not at hgt
      have hpow : ((b₁ / x₁ + b₂ / x₂ + b₃ / x₃) / 3) ^ 3 < (B / M) ^ 3 :=
        pow_lt_pow_left₀ hgt (by positivity) (by norm_num)
      rw [div_pow B M 3, hM3] at hpow; linarith
    have hcomb : ((1 - t) * A + t * B) / M ≤ 1 := by
      calc ((1 - t) * A + t * B) / M = (1 - t) * (A / M) + t * (B / M) := by ring
        _ ≤ (1 - t) * ((a₁ / x₁ + a₂ / x₂ + a₃ / x₃) / 3) +
            t * ((b₁ / x₁ + b₂ / x₂ + b₃ / x₃) / 3) := by nlinarith
        _ = (x₁ / x₁ + x₂ / x₂ + x₃ / x₃) / 3 := by dsimp [x₁, x₂, x₃]; ring
        _ = 1 := by rw [div_self hx₁p.ne', div_self hx₂p.ne', div_self hx₃p.ne']; norm_num
    have hleM : (1 - t) * A + t * B ≤ M := (div_le_one hM_pos).mp hcomb
    calc ((1 - t) * A + t * B) ^ 3 ≤ M ^ 3 := pow_le_pow_left₀ (by nlinarith) hleM 3
      _ = x₁ * x₂ * x₃ := hM3

set_option maxHeartbeats 400000 in
/-- **Lemma 4, part 1 (Uniform centroid control, eq. 9 of `report.tex`):**
If `1 ≤ ρ < 32/27` and `e ∈ [0, 1/6)` satisfies `C_fun e = ρ`, then `h ≥ θ / 3 - e`. -/
theorem uniform_centroid_bound {K : Set (Rd 3)} {v : Fin 4 → Rd 3} (hAI : AffineIndependent ℝ v)
    (hKW : K ⊆ convexHull ℝ (Set.range v)) (hmin_pos : 0 < minEnclosingVol K)
    (u : Rd 3) (c_off h e : ℝ)
    (h0 : ⟪u, v 0⟫ + c_off = 0)
    (hw0 : ∀ j : Fin 3, 0 ≤ ⟪u, v j.succ⟫ + c_off)
    (hw1 : ∀ j : Fin 3, ⟪u, v j.succ⟫ + c_off ≤ 1)
    (hmax : ∃ j : Fin 3, ⟪u, v j.succ⟫ + c_off = 1)
    (hK_le : ∀ x ∈ K, ⟪u, x⟫ + c_off ≤ h)
    (he0 : 0 ≤ e) (he1 : e < 1 / 6)
    (hCe : C_fun e = (volume (convexHull ℝ (Set.range v))).toReal / minEnclosingVol K) :
    ((⟪u, v 1⟫ + c_off) + (⟪u, v 2⟫ + c_off) + (⟪u, v 3⟫ + c_off)) / 3 - e ≤ h := by
  let w : Fin 3 → ℝ := fun j => ⟪u, v j.succ⟫ + c_off
  let θ : ℝ := w 0 + w 1 + w 2
  let ρ : ℝ := (volume (convexHull ℝ (Set.range v))).toReal / minEnclosingVol K
  change θ / 3 - e ≤ h
  have hθ_ge1 : 1 ≤ θ := by
    have hw0' := hw0 0; have hw1' := hw0 1; have hw2' := hw0 2
    have hs0 : (0 : Fin 3).succ = 1 := rfl
    have hs1 : (1 : Fin 3).succ = 2 := rfl
    have hs2 : (2 : Fin 3).succ = 3 := rfl
    rw [hs0] at hw0'; rw [hs1] at hw1'; rw [hs2] at hw2'
    obtain ⟨j₀, hj₀⟩ := hmax
    match j₀ with
    | 0 => rw [hs0] at hj₀; dsimp only [θ, w]; rw [hs0, hs1, hs2]; linarith
    | 1 => rw [hs1] at hj₀; dsimp only [θ, w]; rw [hs0, hs1, hs2]; linarith
    | 2 => rw [hs2] at hj₀; dsimp only [θ, w]; rw [hs0, hs1, hs2]; linarith
  have hθ_le3 : θ ≤ 3 := by
    have hw0' := hw1 0; have hw1' := hw1 1; have hw2' := hw1 2
    have hs0 : (0 : Fin 3).succ = 1 := rfl
    have hs1 : (1 : Fin 3).succ = 2 := rfl
    have hs2 : (2 : Fin 3).succ = 3 := rfl
    rw [hs0] at hw0'; rw [hs1] at hw1'; rw [hs2] at hw2'
    dsimp only [θ, w]; rw [hs0, hs1, hs2]; linarith
  rcases eq_or_lt_of_le he0 with rfl | he_pos
  · -- `e = 0` means `ρ = 1`, so `W` is a minimum enclosing tetrahedron!
    rw [C_fun_zero] at hCe
    by_contra hlt; push Not at hlt
    have hgap : 0 < θ - 3 * h := by linarith
    have hineq_all : ∀ c₀ : ℝ, 0 ≤ c₀ → 0 ≤ h + c₀ →
        (w 0 + c₀) * (w 1 + c₀) * (w 2 + c₀) ≤ (h + c₀) ^ 3 := fun c₀ hc₀ hhc₀ => by
      have := intercept_ineq hAI hKW hmin_pos u c_off h c₀ h0 hw0 hK_le hc₀ hhc₀
      dsimp only at this
      rw [← hCe, one_mul] at this; exact this
    -- Pick large `c₀ > max 0 (-h)` so the `c₀^2 (θ - 3h)` term dominates.
    let M : ℝ := |w 0 * w 1 + w 0 * w 2 + w 1 * w 2 - 3 * h ^ 2| + |w 0 * w 1 * w 2 - h ^ 3| + 1
    let c₀ : ℝ := max (max 0 (-h)) (2 * M / (θ - 3 * h) + 1)
    have hc₀_0 : 0 ≤ c₀ := (le_max_left 0 (-h)).trans (le_max_left _ _)
    have hhc₀ : 0 ≤ h + c₀ := by linarith [(le_max_right 0 (-h)).trans (le_max_left _ (2 * M / (θ - 3 * h) + 1))]
    have hc₀_big : 2 * M / (θ - 3 * h) + 1 ≤ c₀ := le_max_right _ _
    have hc₀_ge1 : 1 ≤ c₀ := by
      have : 0 ≤ 2 * M / (θ - 3 * h) := div_nonneg (by dsimp [M]; positivity) hgap.le
      linarith
    have h1 := hineq_all c₀ hc₀_0 hhc₀
    have hexp : (w 0 + c₀) * (w 1 + c₀) * (w 2 + c₀) - (h + c₀) ^ 3 =
        c₀ ^ 2 * (θ - 3 * h) + c₀ * (w 0 * w 1 + w 0 * w 2 + w 1 * w 2 - 3 * h ^ 2) +
        (w 0 * w 1 * w 2 - h ^ 3) := by dsimp [θ]; ring
    have hdom : c₀ * (θ - 3 * h) > 2 * M := by
      have h2 := (div_le_iff₀ hgap).mp (by linarith : 2 * M / (θ - 3 * h) ≤ c₀ - 1)
      linarith
    have hA1 : -|w 0 * w 1 + w 0 * w 2 + w 1 * w 2 - 3 * h ^ 2| ≤
        w 0 * w 1 + w 0 * w 2 + w 1 * w 2 - 3 * h ^ 2 := neg_abs_le _
    have hA2 : -|w 0 * w 1 * w 2 - h ^ 3| ≤ w 0 * w 1 * w 2 - h ^ 3 := neg_abs_le _
    have hpos : 0 < c₀ ^ 2 * (θ - 3 * h) + c₀ * (w 0 * w 1 + w 0 * w 2 + w 1 * w 2 - 3 * h ^ 2) +
        (w 0 * w 1 * w 2 - h ^ 3) := by
      dsimp only [M] at hdom
      nlinarith [abs_nonneg (w 0 * w 1 + w 0 * w 2 + w 1 * w 2 - 3 * h ^ 2),
        abs_nonneg (w 0 * w 1 * w 2 - h ^ 3)]
    linarith
  · -- `0 < e < 1/6`: use `k₀ = e / (p * q)` with `p = 1/3 + e`, `q = 2/3 - e`!
    by_contra hlt; push Not at hlt
    let p : ℝ := 1 / 3 + e
    let q : ℝ := 2 / 3 - e
    have hp : 0 < p := by dsimp [p]; linarith
    have hq : 0 < q := by dsimp [q]; linarith
    let k₀ : ℝ := e / (p * q)
    have hk₀_pos : 0 < k₀ := div_pos he_pos (mul_pos hp hq)
    have hk₀_lt1 : k₀ < 1 := by
      dsimp only [k₀, p, q]
      rw [div_lt_one (by nlinarith)]
      nlinarith
    have hh_le1 : h ≤ 1 := by linarith
    have hprod := intercept_prod_le hAI hKW hmin_pos u c_off h k₀ h0 hw0 hK_le hh_le1 hk₀_pos.le hk₀_lt1
    -- Rewrite `hprod` with `c₀ = k₀⁻¹ - h > k₀⁻¹ - (θ/3 - e)`!
    -- Even better: `1 + k₀ (w_j - h) > 1 + k₀ (w_j - (θ/3 - e))` since `h < θ/3 - e`!
    let h₀ : ℝ := θ / 3 - e
    have hfac_lt : ∀ j : Fin 3, 1 + k₀ * (w j - h₀) < 1 + k₀ * (w j - h) := fun j => by
      dsimp only [h₀]; nlinarith
    have hpq : p * q ≠ 0 := (mul_pos hp hq).ne'
    have h1kq_eq : 1 - k₀ * q = (1 / 3) / p := by
      dsimp only [k₀]; field_simp [hpq, hp.ne', hq.ne']; dsimp only [p, q]; ring
    have h1kq_nn : 0 ≤ 1 - k₀ * q := by rw [h1kq_eq]; positivity
    -- Check `0 < 1 + k₀ (w j - h₀)` for all `j`: since `w j ≥ 0` and `h₀ ≤ 1 - e`,
    -- `1 - k₀ h₀ ≥ 1 - k₀ (1 - e) > 0`!
    have h1kh0_pos : ∀ j : Fin 3, 0 < 1 + k₀ * (w j - h₀) := fun j => by
      have h1 : 1 - k₀ * (1 - e) = (2 / 9 - 2 / 3 * e) / (p * q) := by
        dsimp only [k₀]; field_simp [hpq, hp.ne', hq.ne']; dsimp only [p, q]; ring
      have hpos1 : 0 < 1 - k₀ * (1 - e) := by rw [h1]; exact div_pos (by linarith) (mul_pos hp hq)
      have hwj := hw0 j
      dsimp only [h₀]; nlinarith
    have hstrict : (1 + k₀ * (w 0 - h₀)) * (1 + k₀ * (w 1 - h₀)) * (1 + k₀ * (w 2 - h₀)) < ρ := by
      calc (1 + k₀ * (w 0 - h₀)) * (1 + k₀ * (w 1 - h₀)) * (1 + k₀ * (w 2 - h₀))
          < (1 + k₀ * (w 0 - h)) * (1 + k₀ * (w 1 - h)) * (1 + k₀ * (w 2 - h)) := by
            have h01 := mul_lt_mul'' (hfac_lt 0) (hfac_lt 1) (h1kh0_pos 0).le (h1kh0_pos 1).le
            exact mul_lt_mul'' h01 (hfac_lt 2) (mul_nonneg (h1kh0_pos 0).le (h1kh0_pos 1).le) (h1kh0_pos 2).le
        _ ≤ ρ := hprod
    -- By `prod_ge_extremal` with `c₀' = k₀⁻¹ - h₀ ≥ 0`, bound the product from below at the extremal triple!
    let c₀' : ℝ := k₀⁻¹ - h₀
    have hc₀'_nn : 0 ≤ c₀' := by
      have h1 : 0 < 1 - k₀ * h₀ := by
        have hpos1 : 0 < 1 - k₀ * (1 - e) := by
          have : 1 - k₀ * (1 - e) = (2 / 9 - 2 / 3 * e) / (p * q) := by
            dsimp only [k₀]; field_simp [hpq, hp.ne', hq.ne']; dsimp only [p, q]; ring
          rw [this]; exact div_pos (by linarith) (mul_pos hp hq)
        dsimp [h₀]; nlinarith
      dsimp only [c₀']
      have : k₀ * (k₀⁻¹ - h₀) = 1 - k₀ * h₀ := by field_simp [hk₀_pos.ne']
      exact nonneg_of_mul_nonneg_right (by linarith) hk₀_pos
    have hfac_eq : (1 + k₀ * (w 0 - h₀)) * (1 + k₀ * (w 1 - h₀)) * (1 + k₀ * (w 2 - h₀)) =
        k₀ ^ 3 * ((w 0 + c₀') * (w 1 + c₀') * (w 2 + c₀')) := by
      dsimp only [c₀']; field_simp [hk₀_pos.ne']; ring
    -- Key algebraic identity at `θ = 2`: `(1 - k₀ q) * (1 + k₀ p)^2 = C_fun e = ρ`!
    have hC_at_2 : (1 - k₀ * q) * (1 + k₀ * p) ^ 2 = ρ := by
      dsimp only [ρ]; rw [← hCe]
      have h1 : 1 - k₀ * q = (1 / 3) / p := h1kq_eq
      have h2 : 1 + k₀ * p = (2 / 3) / q := by
        dsimp only [k₀]; field_simp [hpq, hp.ne', hq.ne']; dsimp only [p, q]; ring
      rw [h1, h2]
      have hCeq : C_fun e = (4 / 27) / (p * q ^ 2) := by
        dsimp only [C_fun]
        have hp3 : 1 + 3 * e = 3 * p := by dsimp [p]; ring
        have hq3 : 2 - 3 * e = 3 * q := by dsimp [q]; ring
        rw [hp3, hq3]; field_simp [hp.ne', hq.ne']; ring
      rw [hCeq]; field_simp [hp.ne', hq.ne']; ring
    -- Use `geomMean3_concave_interp` on `[1, 2]` and `[2, 3]`!
    -- At `θ = 1`: `(1 + k₀(1 - (1/3 - e))) * (1 + k₀(0 - (1/3 - e)))^2 = ρ + 4 k₀^3 / 27 ≥ ρ`.
    have hC_at_1 : ρ ≤ (1 + k₀ * (1 - (1 / 3 - e))) * (1 - k₀ * (1 / 3 - e)) ^ 2 := by
      rw [← hC_at_2]
      have hdiff : (1 + k₀ * (1 - (1 / 3 - e))) * (1 - k₀ * (1 / 3 - e)) ^ 2 -
          (1 - k₀ * q) * (1 + k₀ * p) ^ 2 = 4 * k₀ ^ 3 / 27 := by
        dsimp only [p, q]; ring
      linarith [show 0 ≤ 4 * k₀ ^ 3 / 27 by positivity]
    -- At `θ = 3`: `(1 + k₀ e)^3 ≥ ρ` by AM–GM: `1 + k₀ e = ((1 - k₀ q) + 2(1 + k₀ p)) / 3`!
    have hC_at_3 : ρ ≤ (1 + k₀ * e) ^ 3 := by
      rw [← hC_at_2]
      have ha1 : 0 ≤ 1 - k₀ * q := h1kq_nn
      have ha2 : 0 ≤ 1 + k₀ * p := by positivity
      have ham := Real.geom_mean_le_arith_mean3_weighted
        (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num : (0 : ℝ) ≤ 1 / 3)
        (by norm_num : (0 : ℝ) ≤ 1 / 3) ha1 ha2 ha2 (by norm_num)
      have hpow := pow_le_pow_left₀ (by positivity) ham 3
      have hlhs : ((1 - k₀ * q) ^ (1 / 3 : ℝ) * (1 + k₀ * p) ^ (1 / 3 : ℝ) *
          (1 + k₀ * p) ^ (1 / 3 : ℝ)) ^ 3 = (1 - k₀ * q) * (1 + k₀ * p) ^ 2 := by
        rw [mul_pow, mul_pow]
        have hr : ∀ z : ℝ, 0 ≤ z → (z ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = z := fun z hz => by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hz]; norm_num
        rw [hr _ ha1, hr _ ha2]; ring
      have hrhs : (1 / 3 : ℝ) * (1 - k₀ * q) + (1 / 3 : ℝ) * (1 + k₀ * p) +
          (1 / 3 : ℝ) * (1 + k₀ * p) = 1 + k₀ * e := by dsimp [p, q]; ring
      rw [hlhs, hrhs] at hpow
      exact hpow
    have ⟨hlo, hhi⟩ := prod_ge_extremal hw0 hw1 hmax hc₀'_nn
    have hρ_pos : 0 < ρ := by dsimp only [ρ]; rw [← hCe]; exact div_pos (by norm_num) (C_denom_pos he0 he1.le)
    let R3 := ρ ^ (1 / 3 : ℝ)
    have hR3_nn : 0 ≤ R3 := by positivity
    have hR3_cube : R3 ^ 3 = ρ := by
      dsimp [R3]; rw [← Real.rpow_natCast, ← Real.rpow_mul hρ_pos.le]; norm_num
    have h1k3e_nn : 0 ≤ 1 - k₀ * (1 / 3 - e) := by
      have : 1 - k₀ * q ≤ 1 - k₀ * (1 / 3 - e) :=
        sub_le_sub_left (mul_le_mul_of_nonneg_left (by dsimp [q]; linarith) hk₀_pos.le) 1
      linarith
    rcases le_total θ 2 with hθ2 | hθ2
    · -- `1 ≤ θ ≤ 2`: interpolate between `θ = 1` and `θ = 2` with `t = θ - 1 ∈ [0, 1]`.
      have hge_ext := hlo hθ2
      have hprod_ge : (1 + k₀ * (1 - h₀)) * (1 + k₀ * (θ - 1 - h₀)) * (1 - k₀ * h₀) ≤
          (1 + k₀ * (w 0 - h₀)) * (1 + k₀ * (w 1 - h₀)) * (1 + k₀ * (w 2 - h₀)) := by
        rw [hfac_eq]
        have heq : (1 + k₀ * (1 - h₀)) * (1 + k₀ * (θ - 1 - h₀)) * (1 - k₀ * h₀) =
            k₀ ^ 3 * ((1 + c₀') * (θ - 1 + c₀') * c₀') := by
          dsimp only [c₀']; field_simp [hk₀_pos.ne']; ring
        rw [heq]
        exact mul_le_mul_of_nonneg_left hge_ext (pow_nonneg hk₀_pos.le 3)
      have hinterp := geomMean3_concave_interp
        (a₁ := 1 + k₀ * (1 - (1 / 3 - e))) (a₂ := 1 - k₀ * (1 / 3 - e)) (a₃ := 1 - k₀ * (1 / 3 - e))
        (b₁ := 1 + k₀ * p) (b₂ := 1 + k₀ * p) (b₃ := 1 - k₀ * q)
        (A := R3) (B := R3) (t := θ - 1)
        (add_nonneg zero_le_one (mul_nonneg hk₀_pos.le (by linarith))) h1k3e_nn h1k3e_nn
        (by positivity) (by positivity) h1kq_nn
        hR3_nn hR3_nn
        (by rw [hR3_cube, show (1 + k₀ * (1 - (1 / 3 - e))) * (1 - k₀ * (1 / 3 - e)) *
          (1 - k₀ * (1 / 3 - e)) = (1 + k₀ * (1 - (1 / 3 - e))) * (1 - k₀ * (1 / 3 - e)) ^ 2 by ring]; exact hC_at_1)
        (le_of_eq (by rw [hR3_cube, ← hC_at_2]; ring))
        (by linarith) (by linarith)
      have hlin1 : (1 - (θ - 1)) * R3 + (θ - 1) * R3 = R3 := by ring
      have hlin2 : ((1 - (θ - 1)) * (1 + k₀ * (1 - (1 / 3 - e))) + (θ - 1) * (1 + k₀ * p)) *
          ((1 - (θ - 1)) * (1 - k₀ * (1 / 3 - e)) + (θ - 1) * (1 + k₀ * p)) *
          ((1 - (θ - 1)) * (1 - k₀ * (1 / 3 - e)) + (θ - 1) * (1 - k₀ * q)) =
          (1 + k₀ * (1 - h₀)) * (1 + k₀ * (θ - 1 - h₀)) * (1 - k₀ * h₀) := by
        dsimp only [p, q, h₀]; ring
      rw [hlin1, hR3_cube, hlin2] at hinterp
      linarith
    · -- `2 ≤ θ ≤ 3`: interpolate between `θ = 2` and `θ = 3` with `t = θ - 2 ∈ [0, 1]`.
      have hge_ext := hhi hθ2
      have hprod_ge : (1 + k₀ * (1 - h₀)) ^ 2 * (1 + k₀ * (θ - 2 - h₀)) ≤
          (1 + k₀ * (w 0 - h₀)) * (1 + k₀ * (w 1 - h₀)) * (1 + k₀ * (w 2 - h₀)) := by
        rw [hfac_eq]
        have heq : (1 + k₀ * (1 - h₀)) ^ 2 * (1 + k₀ * (θ - 2 - h₀)) =
            k₀ ^ 3 * ((1 + c₀') ^ 2 * (θ - 2 + c₀')) := by
          dsimp only [c₀']; field_simp [hk₀_pos.ne']; ring
        rw [heq]
        exact mul_le_mul_of_nonneg_left hge_ext (pow_nonneg hk₀_pos.le 3)
      have hinterp := geomMean3_concave_interp
        (a₁ := 1 + k₀ * p) (a₂ := 1 + k₀ * p) (a₃ := 1 - k₀ * q)
        (b₁ := 1 + k₀ * e) (b₂ := 1 + k₀ * e) (b₃ := 1 + k₀ * e)
        (A := R3) (B := R3) (t := θ - 2)
        (by positivity) (by positivity) h1kq_nn
        (by positivity) (by positivity) (by positivity)
        hR3_nn hR3_nn
        (le_of_eq (by rw [hR3_cube, ← hC_at_2]; ring))
        (by rw [hR3_cube, show (1 + k₀ * e) * (1 + k₀ * e) * (1 + k₀ * e) =
          (1 + k₀ * e) ^ 3 by ring]; exact hC_at_3)
        (by linarith) (by linarith)
      have hlin1 : (1 - (θ - 2)) * R3 + (θ - 2) * R3 = R3 := by ring
      have hlin2 : ((1 - (θ - 2)) * (1 + k₀ * p) + (θ - 2) * (1 + k₀ * e)) *
          ((1 - (θ - 2)) * (1 + k₀ * p) + (θ - 2) * (1 + k₀ * e)) *
          ((1 - (θ - 2)) * (1 - k₀ * q) + (θ - 2) * (1 + k₀ * e)) =
          (1 + k₀ * (1 - h₀)) ^ 2 * (1 + k₀ * (θ - 2 - h₀)) := by
        dsimp only [p, q, h₀]; ring
      rw [hlin1, hR3_cube, hlin2] at hinterp
      linarith

/-- Unnormalized Minkowski inclusion (eq. 11 of `report.tex`):
if `Q_W` is the facet-centroid tetrahedron of `W = conv(v)` enclosing `K` and `C_fun e = ρ`,
then `Q_W ⊆ K + e • (W + (-W))`. -/
theorem centroid_tet_subset {K : Set (Rd 3)} (hKcomp : IsCompact K) (hKconv : Convex ℝ K)
    (hKne : K.Nonempty) (hmin_pos : 0 < minEnclosingVol K)
    {v : Fin 4 → Rd 3} (hAI : AffineIndependent ℝ v)
    (hKW : K ⊆ convexHull ℝ (Set.range v))
    {e : ℝ} (he0 : 0 ≤ e) (he1 : e < 1 / 6)
    (hCe : C_fun e = (volume (convexHull ℝ (Set.range v))).toReal / minEnclosingVol K) :
    let W := convexHull ℝ (Set.range v)
    let Q_W := convexHull ℝ (Set.range fun i : Fin 4 => (1 / 3 : ℝ) • ∑ j ∈ Finset.univ.erase i, v j)
    Q_W ⊆ K + e • (W + (-W)) := by
  intro W Q_W
  have hWcomp : IsCompact W := (Set.finite_range v).isCompact_convexHull (𝕜 := ℝ)
  have hWne : W.Nonempty := ⟨v 0, subset_convexHull ℝ _ (Set.mem_range_self 0)⟩
  have hQWcomp : IsCompact Q_W := (Set.finite_range _).isCompact_convexHull (𝕜 := ℝ)
  have hQWne : Q_W.Nonempty := ⟨_, subset_convexHull ℝ _ (Set.mem_range_self (0 : Fin 4))⟩
  have hRHScomp : IsCompact (K + e • (W + (-W))) :=
    hKcomp.add ((hWcomp.add hWcomp.neg).smul e)
  have hRHSconv : Convex ℝ (K + e • (W + (-W))) :=
    hKconv.add (((convex_convexHull ℝ _).add (convex_convexHull ℝ _).neg).smul e)
  have hRHSne : (K + e • (W + (-W))).Nonempty := hKne.add (hWne.add hWne.neg).smul_set
  refine subset_of_supportFun_le hQWcomp hRHScomp hRHSne hRHSconv fun u => ?_
  by_cases hu : u = 0
  · subst hu
    have h0 : ∀ S : Set (Rd 3), S.Nonempty → supportFun S 0 = 0 := fun S ⟨x, hx⟩ => by
      simp only [supportFun, inner_zero_left]
      have : (fun _ : Rd 3 => (0 : ℝ)) '' S = {0} := by
        ext r; simp only [Set.mem_image, Set.mem_singleton_iff]
        exact ⟨by rintro ⟨_, _, rfl⟩; rfl, by rintro rfl; exact ⟨x, hx, rfl⟩⟩
      rw [this, csSup_singleton]
    rw [h0 _ hQWne, h0 _ hRHSne]
  · -- Pick vertices `i₀, i₁` minimizing and maximizing `⟪u, v i⟫`.
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_min_image Finset.univ (fun i : Fin 4 => ⟪u, v i⟫) Finset.univ_nonempty
    obtain ⟨i₁, _, hi₁⟩ := Finset.exists_max_image Finset.univ (fun i : Fin 4 => ⟪u, v i⟫) Finset.univ_nonempty
    let m₀ := ⟪u, v i₀⟫
    let M₀ := ⟪u, v i₁⟫
    have hmM : m₀ < M₀ := by
      have hle : m₀ ≤ M₀ := hi₀ i₁ (Finset.mem_univ i₁)
      refine lt_of_le_of_ne hle fun heq => hu ?_
      -- If `⟪u, v i⟫ = m₀` for all `i`, then `u ⊥ (v j.succ - v 0)` for all `j`, so `u = 0`!
      have hconst : ∀ i : Fin 4, ⟪u, v i⟫ = m₀ := fun i =>
        le_antisymm (heq ▸ hi₁ i (Finset.mem_univ i)) (hi₀ i (Finset.mem_univ i))
      have hdet := (affineIndependent_iff_tetEdgeMatrix_det_ne_zero v).mp hAI
      have hbij : Function.Bijective (tetEdgeMap v) := by
        have hinj := linearMap_injective_of_det_ne_zero (by rw [tetEdgeMap_det]; exact hdet)
        exact ⟨hinj, LinearMap.surjective_of_injective hinj⟩
      obtain ⟨a, ha⟩ := hbij.2 u
      have huu : ⟪u, u⟫ = 0 := by
        nth_rw 2 [← ha]
        have h1 := eq_sum_single_fin3 a
        rw [h1, map_sum, inner_sum]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [map_smul, tetEdgeMap_apply_single, inner_smul_right, inner_sub_right, hconst, hconst,
          sub_self, mul_zero]
      exact inner_self_eq_zero.mp huu
    let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 i₀
    let v' : Fin 4 → Rd 3 := v ∘ σ
    have hAI' : AffineIndependent ℝ v' := hAI.comp_embedding σ.toEmbedding
    have hrange' : Set.range v' = Set.range v := by
      ext y; exact ⟨by rintro ⟨k, rfl⟩; exact ⟨σ k, rfl⟩,
        by rintro ⟨k, rfl⟩; exact ⟨σ.symm k, by simp [v']⟩⟩
    have hW' : convexHull ℝ (Set.range v') = W := by rw [hrange']
    let u' : Rd 3 := (M₀ - m₀)⁻¹ • u
    let c_off : ℝ := -m₀ / (M₀ - m₀)
    have hpos : 0 < M₀ - m₀ := sub_pos.mpr hmM
    have h0 : ⟪u', v' 0⟫ + c_off = 0 := by
      simp only [u', c_off, v', σ, Function.comp_apply, Equiv.swap_apply_left, inner_smul_left,
        RCLike.conj_to_real]
      dsimp only [m₀]; field_simp [hpos.ne']; ring
    have hw0 : ∀ j : Fin 3, 0 ≤ ⟪u', v' j.succ⟫ + c_off := fun j => by
      simp only [u', c_off, inner_smul_left, RCLike.conj_to_real]
      have hge := hi₀ (σ j.succ) (Finset.mem_univ _)
      have : (M₀ - m₀)⁻¹ * ⟪u, v' j.succ⟫ + -m₀ / (M₀ - m₀) = (⟪u, v (σ j.succ)⟫ - m₀) / (M₀ - m₀) := by
        dsimp [v']; ring
      rw [this]; exact div_nonneg (sub_nonneg.mpr hge) hpos.le
    have hw1 : ∀ j : Fin 3, ⟪u', v' j.succ⟫ + c_off ≤ 1 := fun j => by
      simp only [u', c_off, inner_smul_left, RCLike.conj_to_real]
      have hle := hi₁ (σ j.succ) (Finset.mem_univ _)
      have : (M₀ - m₀)⁻¹ * ⟪u, v' j.succ⟫ + -m₀ / (M₀ - m₀) = (⟪u, v (σ j.succ)⟫ - m₀) / (M₀ - m₀) := by
        dsimp [v']; ring
      rw [this]; exact (div_le_one hpos).mpr (sub_le_sub_right hle m₀)
    have hmax : ∃ j : Fin 3, ⟪u', v' j.succ⟫ + c_off = 1 := by
      have hne : σ.symm i₁ ≠ 0 := by
        intro h0'; have := congrArg σ h0'; simp [σ] at this
        have heq : M₀ = m₀ := by dsimp [M₀, m₀]; rw [this]
        linarith
      refine ⟨(σ.symm i₁).pred hne, ?_⟩
      simp only [u', c_off, v', Function.comp_apply, Fin.succ_pred, Equiv.apply_symm_apply,
        inner_smul_left, RCLike.conj_to_real]
      dsimp only [M₀] at hpos ⊢; field_simp [hpos.ne']; ring
    let h_val : ℝ := (supportFun K u - m₀) / (M₀ - m₀)
    have hK_le : ∀ x ∈ K, ⟪u', x⟫ + c_off ≤ h_val := fun x hx => by
      simp only [u', c_off, h_val, inner_smul_left, RCLike.conj_to_real]
      have hle := inner_le_supportFun hKcomp hx u
      have : (M₀ - m₀)⁻¹ * ⟪u, x⟫ + -m₀ / (M₀ - m₀) = (⟪u, x⟫ - m₀) / (M₀ - m₀) := by ring
      rw [this]; exact div_le_div_of_nonneg_right (sub_le_sub_right hle m₀) hpos.le
    have hub := uniform_centroid_bound hAI' (hW'.symm ▸ hKW) hmin_pos u' c_off h_val e h0 hw0 hw1
      hmax hK_le he0 he1 (hW'.symm ▸ hCe)
    -- Compute `supportFun Q_W u ≤ ((⟪u, v' 1⟫ + ⟪u, v' 2⟫ + ⟪u, v' 3⟫) / 3)` and
    -- `supportFun (W + (-W)) u = M₀ - m₀`.
    have hQW_le : supportFun Q_W u ≤ (⟪u, v' 1⟫ + ⟪u, v' 2⟫ + ⟪u, v' 3⟫) / 3 := by
      have hQWne : Q_W.Nonempty := ⟨_, subset_convexHull ℝ _ (Set.mem_range_self 0)⟩
      rw [supportFun_le_iff hQWcomp hQWne]
      intro x hx
      have hsub_half : Q_W ⊆ { z : Rd 3 | ⟪u, z⟫ ≤ (⟪u, v' 1⟫ + ⟪u, v' 2⟫ + ⟪u, v' 3⟫) / 3 } := by
        refine convexHull_min ?_ (convex_halfSpace_le (innerSL ℝ u).isLinear _)
        rintro _ ⟨i, rfl⟩
        change ⟪u, (1 / 3 : ℝ) • ∑ j ∈ Finset.univ.erase i, v j⟫ ≤ _
        rw [inner_smul_right, inner_sum]
        have htot : ∑ j : Fin 4, ⟪u, v j⟫ = ⟪u, v' 0⟫ + ⟪u, v' 1⟫ + ⟪u, v' 2⟫ + ⟪u, v' 3⟫ := by
          rw [← Equiv.sum_comp σ (fun j => ⟪u, v j⟫), Fin.sum_univ_four]
          rfl
        have hsplit := Finset.add_sum_erase Finset.univ (fun j => ⟪u, v j⟫) (Finset.mem_univ i)
        have hge_i : ⟪u, v' 0⟫ ≤ ⟪u, v i⟫ := by
          simp only [v', σ, Function.comp_apply, Equiv.swap_apply_left]; exact hi₀ i (Finset.mem_univ i)
        linarith
      exact hsub_half hx
    have hWW : supportFun (W + (-W)) u = M₀ - m₀ := by
      rw [supportFun_add hWcomp hWne hWcomp.neg hWne.neg, supportFun_neg hWcomp hWne]
      have hsupW : supportFun W u = M₀ := by
        refine le_antisymm ?_ (inner_le_supportFun hWcomp (subset_convexHull ℝ _ (Set.mem_range_self i₁)) u)
        rw [supportFun_le_iff hWcomp hWne]
        intro x hx
        exact (convexHull_min (by rintro _ ⟨i, rfl⟩; exact hi₁ i (Finset.mem_univ i))
          (convex_halfSpace_le (innerSL ℝ u).isLinear M₀)) hx
      have hsupnW : supportFun W (-u) = -m₀ := by
        refine le_antisymm ?_ (by
          have := inner_le_supportFun hWcomp (subset_convexHull ℝ _ (Set.mem_range_self i₀)) (-u)
          rwa [inner_neg_left] at this)
        rw [supportFun_le_iff hWcomp hWne]
        intro x hx
        exact (convexHull_min (by
          rintro _ ⟨i, rfl⟩; change ⟪-u, v i⟫ ≤ -m₀; rw [inner_neg_left]; linarith [hi₀ i (Finset.mem_univ i)])
          (convex_halfSpace_le (innerSL ℝ (-u)).isLinear (-m₀))) hx
      rw [hsupW, hsupnW]; ring
    rw [supportFun_add hKcomp hKne ((hWcomp.add hWcomp.neg).smul e) (hWne.add hWne.neg).smul_set,
      supportFun_smul_nonneg (hWcomp.add hWcomp.neg) (hWne.add hWne.neg) he0, hWW]
    -- Multiply `hub` by `M₀ - m₀ > 0`!
    have hsum_u' : (⟪u', v' 1⟫ + c_off) + (⟪u', v' 2⟫ + c_off) + (⟪u', v' 3⟫ + c_off) =
        (⟪u, v' 1⟫ + ⟪u, v' 2⟫ + ⟪u, v' 3⟫ - 3 * m₀) / (M₀ - m₀) := by
      simp only [u', c_off, inner_smul_left, RCLike.conj_to_real]; ring
    rw [hsum_u'] at hub
    have hmul := mul_le_mul_of_nonneg_right hub hpos.le
    dsimp only [h_val] at hmul
    have h1 : ((⟪u, v' 1⟫ + ⟪u, v' 2⟫ + ⟪u, v' 3⟫ - 3 * m₀) / (M₀ - m₀) / 3 - e) * (M₀ - m₀) =
        (⟪u, v' 1⟫ + ⟪u, v' 2⟫ + ⟪u, v' 3⟫) / 3 - m₀ - e * (M₀ - m₀) := by
      field_simp [hpos.ne']
    have h2 : (supportFun K u - m₀) / (M₀ - m₀) * (M₀ - m₀) = supportFun K u - m₀ :=
      div_mul_cancel₀ _ hpos.ne'
    rw [h1, h2] at hmul
    linarith

/-- **Lemma 4, part 2 (Directional centroid control for supporting `W`, eq. 10 of `report.tex`):**
If `W` is supporting (in particular, the facet omitting `v 0` meets `K`), `1 ≤ ρ < 32/27`, and
`C_fun e = ρ`, then `h ≥ θ / 3 - e * (3 - θ) - gamma_fun e * (θ - 2)`. -/
theorem directional_centroid_bound {K : Set (Rd 3)} {v : Fin 4 → Rd 3} (hAI : AffineIndependent ℝ v)
    (hKW : K ⊆ convexHull ℝ (Set.range v)) (hmin_pos : 0 < minEnclosingVol K)
    (u : Rd 3) (c_off h e : ℝ)
    (h0 : ⟪u, v 0⟫ + c_off = 0)
    (hw0 : ∀ j : Fin 3, 0 ≤ ⟪u, v j.succ⟫ + c_off)
    (hw1 : ∀ j : Fin 3, ⟪u, v j.succ⟫ + c_off ≤ 1)
    (hmax : ∃ j : Fin 3, ⟪u, v j.succ⟫ + c_off = 1)
    (hK_le : ∀ x ∈ K, ⟪u, x⟫ + c_off ≤ h)
    (hsupp0 : ∃ x ∈ K, x ∈ convexHull ℝ (Set.range fun j : Fin 3 => v j.succ))
    (he0 : 0 ≤ e) (he1 : e < 1 / 6)
    (hCe : C_fun e = (volume (convexHull ℝ (Set.range v))).toReal / minEnclosingVol K) :
    let θ := (⟪u, v 1⟫ + c_off) + (⟪u, v 2⟫ + c_off) + (⟪u, v 3⟫ + c_off)
    θ / 3 - e * (3 - θ) - gamma_fun e * (θ - 2) ≤ h := by
  let w : Fin 3 → ℝ := fun j => ⟪u, v j.succ⟫ + c_off
  let θ : ℝ := w 0 + w 1 + w 2
  let ρ : ℝ := (volume (convexHull ℝ (Set.range v))).toReal / minEnclosingVol K
  let γ : ℝ := gamma_fun e
  change θ / 3 - e * (3 - θ) - γ * (θ - 2) ≤ h
  have hθ_ge1 : 1 ≤ θ := by
    have hw0' := hw0 0; have hw1' := hw0 1; have hw2' := hw0 2
    have hs0 : (0 : Fin 3).succ = 1 := rfl
    have hs1 : (1 : Fin 3).succ = 2 := rfl
    have hs2 : (2 : Fin 3).succ = 3 := rfl
    rw [hs0] at hw0'; rw [hs1] at hw1'; rw [hs2] at hw2'
    obtain ⟨j₀, hj₀⟩ := hmax
    match j₀ with
    | 0 => rw [hs0] at hj₀; dsimp only [θ, w]; rw [hs0, hs1, hs2]; linarith
    | 1 => rw [hs1] at hj₀; dsimp only [θ, w]; rw [hs0, hs1, hs2]; linarith
    | 2 => rw [hs2] at hj₀; dsimp only [θ, w]; rw [hs0, hs1, hs2]; linarith
  have hθ_le3 : θ ≤ 3 := by
    have hw0' := hw1 0; have hw1' := hw1 1; have hw2' := hw1 2
    have hs0 : (0 : Fin 3).succ = 1 := rfl
    have hs1 : (1 : Fin 3).succ = 2 := rfl
    have hs2 : (2 : Fin 3).succ = 3 := rfl
    rw [hs0] at hw0'; rw [hs1] at hw1'; rw [hs2] at hw2'
    dsimp only [θ, w]; rw [hs0, hs1, hs2]; linarith
  have hγ_nn : 0 ≤ γ := gamma_fun_nonneg he0 he1.le
  have hγ_le_e : γ ≤ e := gamma_fun_le_self he0
  rcases le_total θ 2 with hθ2 | hθ2
  · have hunif := uniform_centroid_bound hAI hKW hmin_pos u c_off h e h0 hw0 hw1 hmax hK_le he0 he1 hCe
    change θ / 3 - e ≤ h at hunif
    have hdiff : (θ / 3 - e) - (θ / 3 - e * (3 - θ) - γ * (θ - 2)) = (2 - θ) * (e - γ) := by ring
    nlinarith
  · -- On `[2, 3]`: let `z₁ = ρ^(-1/2) ∈ (0, 1]`.
    have hρ_pos : 0 < ρ := by dsimp only [ρ]; rw [← hCe]; exact div_pos (by norm_num) (C_denom_pos he0 he1.le)
    have hρ_ge1 : 1 ≤ ρ := by
      dsimp only [ρ]; rw [← hCe]
      rcases eq_or_lt_of_le he0 with rfl | hp
      · rw [C_fun_zero]
      · rw [← C_fun_zero]; exact (C_fun_strictMonoOn ⟨le_rfl, by norm_num⟩ ⟨he0, he1.le⟩ hp).le
    let z₁ : ℝ := (Real.sqrt ρ)⁻¹
    have hz₁_pos : 0 < z₁ := inv_pos.mpr (Real.sqrt_pos.mpr hρ_pos)
    have hz₁_le1 : z₁ ≤ 1 := inv_le_one_of_one_le₀ (Real.sqrt_one.symm.le.trans (Real.sqrt_le_sqrt hρ_ge1))
    -- Facet contact on `conv(v 1, v 2, v 3)` gives `h ≥ θ - 2`!
    have hfacet : θ - 2 ≤ h := by
      obtain ⟨x, hxK, hxF⟩ := hsupp0
      have hmin_w : ∀ j : Fin 3, θ - 2 ≤ w j := fun j => by
        have hw0' := hw1 0; have hw1' := hw1 1; have hw2' := hw1 2
        have hs0 : (0 : Fin 3).succ = 1 := rfl
        have hs1 : (1 : Fin 3).succ = 2 := rfl
        have hs2 : (2 : Fin 3).succ = 3 := rfl
        rw [hs0] at hw0'; rw [hs1] at hw1'; rw [hs2] at hw2'
        match j with
        | 0 => dsimp only [θ, w]; rw [hs0, hs1, hs2]; linarith
        | 1 => dsimp only [θ, w]; rw [hs0, hs1, hs2]; linarith
        | 2 => dsimp only [θ, w]; rw [hs0, hs1, hs2]; linarith
      have hF_ge : ∀ y ∈ convexHull ℝ (Set.range fun j : Fin 3 => v j.succ), θ - 2 ≤ ⟪u, y⟫ + c_off := by
        have hsub : convexHull ℝ (Set.range fun j : Fin 3 => v j.succ) ⊆
            { y : Rd 3 | θ - 2 - c_off ≤ ⟪u, y⟫ } := by
          refine convexHull_min ?_ (convex_halfSpace_ge (innerSL ℝ u).isLinear _)
          rintro _ ⟨j, rfl⟩
          change θ - 2 - c_off ≤ ⟪u, v j.succ⟫
          linarith [hmin_w j]
        intro y hy
        have h1 : θ - 2 - c_off ≤ ⟪u, y⟫ := hsub hy
        linarith
      exact (hF_ge x hxF).trans (hK_le x hxK)
    -- At `θ = 2 + z₁`, the claimed line equals `z₁`!
    have hline_at_z1 : (2 + z₁) / 3 - e * (3 - (2 + z₁)) - γ * (2 + z₁ - 2) = z₁ := by
      have hγ_eq : γ = (2 / 3 - e) * (Real.sqrt ρ - 1) := by
        dsimp only [γ, ρ]; rw [← hCe]; exact gamma_fun_eq_mul_sqrt he0 he1.le
      rw [hγ_eq]
      have hsq : Real.sqrt ρ * z₁ = 1 := mul_inv_cancel₀ (Real.sqrt_pos.mpr hρ_pos).ne'
      have : (2 + z₁) / 3 - e * (3 - (2 + z₁)) - (2 / 3 - e) * (Real.sqrt ρ - 1) * (2 + z₁ - 2) - z₁ =
          (2 / 3 - e) * (1 - Real.sqrt ρ * z₁) := by ring
      rw [hsq] at this
      linarith
    rcases le_total (2 + z₁) θ with hθ_hi | hθ_lo
    · -- For `θ ≥ 2 + z₁`, the facet line `θ - 2` dominates the claimed line (slope `1` vs `1/3 + e - γ < 1`)!
      have hslope : 1 / 3 + e - γ ≤ 1 := by linarith
      have hdiff : (θ - 2) - (θ / 3 - e * (3 - θ) - γ * (θ - 2)) =
          (θ - (2 + z₁)) * (1 - (1 / 3 + e - γ)) := by
        have : (θ / 3 - e * (3 - θ) - γ * (θ - 2)) - z₁ =
            (θ - (2 + z₁)) * (1 / 3 + e - γ) := by linarith [hline_at_z1]
        linarith
      linarith [mul_nonneg (sub_nonneg.mpr hθ_hi) (sub_nonneg.mpr hslope)]
    · -- For `2 ≤ θ ≤ 2 + z₁`, interpolate via `intercept_ineq` + `prod_ge_extremal` + `geomMean3_concave_interp`!
      rcases eq_or_lt_of_le he0 with rfl | he_pos
      · -- `e = 0`, so `γ = 0`, and `uniform_centroid_bound` gives `θ/3 ≤ h` directly!
        have hunif := uniform_centroid_bound hAI hKW hmin_pos u c_off h 0 h0 hw0 hw1 hmax hK_le le_rfl he1 hCe
        change θ / 3 - 0 ≤ h at hunif
        have hγ0 : γ = 0 := by dsimp [γ, gamma_fun]; norm_num
        rw [hγ0]; linarith
      · -- `0 < e < 1/6`: interpolate between `(θ = 2, c₀ = c_2)` and `(θ = 2 + z₁, c₀ = 0)`!
        let p : ℝ := 1 / 3 + e
        let q : ℝ := 2 / 3 - e
        have hp : 0 < p := by dsimp [p]; linarith
        have hq : 0 < q := by dsimp [q]; linarith
        have hpq : p * q ≠ 0 := (mul_pos hp hq).ne'
        let k₀ : ℝ := e / (p * q)
        have hk₀_pos : 0 < k₀ := div_pos he_pos (mul_pos hp hq)
        let c₂ : ℝ := k₀⁻¹ - q
        have h1kq : 1 - k₀ * q = (1 / 3) / p := by
          dsimp only [k₀]; field_simp [hpq, hp.ne', hq.ne']; dsimp only [p, q]; ring
        have h1kp : 1 + k₀ * p = (2 / 3) / q := by
          dsimp only [k₀]; field_simp [hpq, hp.ne', hq.ne']; dsimp only [p, q]; ring
        have hc₂_pos : 0 < c₂ := by
          have : c₂ = (1 - k₀ * q) / k₀ := by dsimp only [c₂]; field_simp [hk₀_pos.ne']
          rw [this, h1kq]; positivity
        have hc₂_eq : (1 + c₂) ^ 2 * c₂ = ρ * (q + c₂) ^ 3 := by
          have hC2 : (1 - k₀ * q) * (1 + k₀ * p) ^ 2 = ρ := by
            dsimp only [ρ]; rw [← hCe, h1kq, h1kp]
            have hCeq : C_fun e = (4 / 27) / (p * q ^ 2) := by
              dsimp only [C_fun]
              have hp3 : 1 + 3 * e = 3 * p := by dsimp [p]; ring
              have hq3 : 2 - 3 * e = 3 * q := by dsimp [q]; ring
              rw [hp3, hq3]; field_simp [hp.ne', hq.ne']; ring
            rw [hCeq]; field_simp [hp.ne', hq.ne']; ring
          have h1 : q + c₂ = k₀⁻¹ := by dsimp [c₂]; ring
          have h2 : 1 + c₂ = k₀⁻¹ * (1 + k₀ * p) := by dsimp [c₂, p, q]; field_simp [hk₀_pos.ne']; ring
          have h3 : c₂ = k₀⁻¹ * (1 - k₀ * q) := by dsimp [c₂]; field_simp [hk₀_pos.ne']
          rw [h1, h2, h3, ← hC2]; ring
        -- Interpolation parameter `t = (θ - 2) / z₁ ∈ [0, 1]`.
        let t : ℝ := (θ - 2) / z₁
        have ht0 : 0 ≤ t := div_nonneg (by linarith) hz₁_pos.le
        have ht1 : t ≤ 1 := (div_le_one hz₁_pos).mpr (by linarith)
        let c₀ : ℝ := (1 - t) * c₂
        have hc₀ : 0 ≤ c₀ := mul_nonneg (by linarith) hc₂_pos.le
        let L_val : ℝ := (1 - t) * q + t * z₁
        have hL_eq : L_val = θ / 3 - e * (3 - θ) - γ * (θ - 2) := by
          have h1 : θ - 2 = t * z₁ := (div_mul_cancel₀ _ hz₁_pos.ne').symm
          have h2 : z₁ - q = z₁ * (1 / 3 + e - γ) := by dsimp [q]; linarith [hline_at_z1]
          have h3 : (θ / 3 - e * (3 - θ) - γ * (θ - 2)) - q = (θ - 2) * (1 / 3 + e - γ) := by
            dsimp [q]; ring
          have h4 : (θ / 3 - e * (3 - θ) - γ * (θ - 2)) - q = t * (z₁ - q) := by
            rw [h3, h1, mul_assoc, ← h2]
          dsimp only [L_val]; linarith
        -- Apply `geomMean3_concave_interp` with `A = ρ^(1/3) * (q + c₂)`, `B = ρ^(1/3) * z₁`!
        let R3 : ℝ := ρ ^ (1 / 3 : ℝ)
        have hR3_pos : 0 < R3 := Real.rpow_pos_of_pos hρ_pos _
        have hR3_cube : R3 ^ 3 = ρ := by
          dsimp [R3]; rw [← Real.rpow_natCast, ← Real.rpow_mul hρ_pos.le]; norm_num
        have hB3 : (R3 * z₁) ^ 3 = 1 * 1 * z₁ := by
          rw [mul_pow, hR3_cube]
          have hsq : Real.sqrt ρ ^ 2 = ρ := Real.sq_sqrt hρ_pos.le
          dsimp only [z₁]
          have hne : Real.sqrt ρ ≠ 0 := (Real.sqrt_pos.mpr hρ_pos).ne'
          field_simp [hne]; linarith
        have hinterp := geomMean3_concave_interp
          (a₁ := 1 + c₂) (a₂ := 1 + c₂) (a₃ := c₂)
          (b₁ := 1) (b₂ := 1) (b₃ := z₁)
          (A := R3 * (q + c₂)) (B := R3 * z₁) (t := t)
          (by linarith) (by linarith) hc₂_pos.le
          zero_le_one zero_le_one hz₁_pos.le
          (by positivity) (by positivity)
          (by rw [mul_pow, hR3_cube]; linarith [hc₂_eq])
          (by rw [hB3])
          ht0 ht1
        have hLHS_eq : (1 - t) * (R3 * (q + c₂)) + t * (R3 * z₁) = R3 * (L_val + c₀) := by
          dsimp only [L_val, c₀]; ring
        have hRHS_eq : ((1 - t) * (1 + c₂) + t * 1) * ((1 - t) * (1 + c₂) + t * 1) *
            ((1 - t) * c₂ + t * z₁) = (1 + c₀) ^ 2 * (θ - 2 + c₀) := by
          have h1 : t * z₁ = θ - 2 := div_mul_cancel₀ _ hz₁_pos.ne'
          dsimp only [c₀]; rw [h1]; ring
        rw [hLHS_eq, hRHS_eq, mul_pow, hR3_cube] at hinterp
        have hprod_ge := (prod_ge_extremal hw0 hw1 hmax hc₀).2 hθ2
        have hhhc₀ : 0 ≤ h + c₀ := by linarith [hfacet, hc₀]
        have hineq := intercept_ineq hAI hKW hmin_pos u c_off h c₀ h0 hw0 hK_le hc₀ hhhc₀
        have hcube_le : (L_val + c₀) ^ 3 ≤ (h + c₀) ^ 3 := by
          have : ρ * (L_val + c₀) ^ 3 ≤ ρ * (h + c₀) ^ 3 := hinterp.trans (hprod_ge.trans hineq)
          exact le_of_mul_le_mul_left this hρ_pos
        have hL_le_h : L_val ≤ h := by
          by_contra hgt; push Not at hgt
          have hpow : (h + c₀) ^ 3 < (L_val + c₀) ^ 3 :=
            pow_lt_pow_left₀ (by linarith) hhhc₀ (by norm_num)
          linarith
        linarith

/-! ### Section 5: Master mixed-volume comparison, Lemma 5, and initial localization -/

/-- Translation vector of the opposite supporting tetrahedron `T_opp K = t_opp K + L(K) • P_tet`. -/
def t_opp (K : Set (Rd 3)) : Rd 3 :=
  (1 / 4 : ℝ) • ∑ i : Fin 4, supportFun K (-vertP i) • (-vertP i)

/-- The opposite supporting tetrahedron `T_opp K = { x | ∀ i, ⟪-vertP i, x⟫ ≤ h_K(-vertP i) }`. -/
def oppTet (K : Set (Rd 3)) : Set (Rd 3) :=
  { x | ∀ i : Fin 4, ⟪-vertP i, x⟫ ≤ supportFun K (-vertP i) }

lemma inner_neg_vertP_t_opp (K : Set (Rd 3)) (i : Fin 4) :
    ⟪-vertP i, t_opp K⟫ + L_param K = supportFun K (-vertP i) := by
  simp only [t_opp, L_param, inner_smul_right, inner_sum, inner_neg_left, inner_neg_right, neg_neg]
  have hsplit := Finset.add_sum_erase Finset.univ (fun j => supportFun K (-vertP j) * ⟪vertP i, vertP j⟫)
    (Finset.mem_univ i)
  have hothers : ∑ j ∈ Finset.univ.erase i, supportFun K (-vertP j) * ⟪vertP i, vertP j⟫ =
      -∑ j ∈ Finset.univ.erase i, supportFun K (-vertP j) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [vertP_inner_ne (Finset.ne_of_mem_erase hj).symm]; ring
  rw [vertP_inner_self, hothers] at hsplit
  have hsum_all := Finset.add_sum_erase Finset.univ (fun j => supportFun K (-vertP j)) (Finset.mem_univ i)
  linarith

lemma oppTet_eq_vadd_smul {K : Set (Rd 3)} (hL : 0 < L_param K) :
    oppTet K = t_opp K +ᵥ (L_param K • P_tet) := by
  ext x; constructor
  · intro hx
    refine ⟨x - t_opp K, ⟨(L_param K)⁻¹ • (x - t_opp K), ?_, smul_inv_smul₀ hL.ne' _⟩,
      by dsimp [vadd_eq_add]; abel⟩
    intro i
    rw [inner_smul_right, inner_sub_right, inv_mul_le_iff₀ hL]
    linarith [hx i, inner_neg_vertP_t_opp K i]
  · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩ i
    change ⟪-vertP i, t_opp K + L_param K • p⟫ ≤ supportFun K (-vertP i)
    rw [inner_add_right, inner_smul_right]
    have h1 := hp i
    have h2 := inner_neg_vertP_t_opp K i
    nlinarith

lemma oppTet_eq_convexHull {K : Set (Rd 3)} (hL : 0 < L_param K) :
    oppTet K = convexHull ℝ (Set.range fun i : Fin 4 => t_opp K + L_param K • vertP i) := by
  rw [oppTet_eq_vadd_smul hL, P_tet_eq_convexHull]
  let Slin : Rd 3 ≃ₗ[ℝ] Rd 3 :=
    { toFun := fun x => L_param K • x
      invFun := fun x => (L_param K)⁻¹ • x
      left_inv := fun x => inv_smul_smul₀ hL.ne' x
      right_inv := fun x => smul_inv_smul₀ hL.ne' x
      map_add' := fun x y => smul_add (L_param K) x y
      map_smul' := fun c x => by rw [smul_smul, mul_comm, ← smul_smul]; rfl }
  let A : Rd 3 ≃ᵃ[ℝ] Rd 3 := Slin.toAffineEquiv.trans (AffineEquiv.vaddConst ℝ (t_opp K))
  have h1 : t_opp K +ᵥ (L_param K • convexHull ℝ (Set.range vertP)) =
      A '' convexHull ℝ (Set.range vertP) := by
    ext x; simp [A, Slin, Set.mem_vadd_set, Set.mem_smul_set, vadd_eq_add, add_comm]
  rw [h1, ← AffineEquiv.coe_toAffineMap, AffineMap.image_convexHull, ← Set.range_comp]
  congr 1; ext x; simp [A, Slin, vadd_eq_add, add_comm]

lemma oppTet_volume {K : Set (Rd 3)} (hL : 0 < L_param K) :
    (volume (oppTet K)).toReal = (L_param K) ^ 3 * (8 / 3) := by
  rw [oppTet_eq_vadd_smul hL, measure_vadd, Measure.addHaar_smul, finrank_euclideanSpace_fin,
    abs_of_pos (pow_pos hL 3), ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hL.le 3),
    volume_P_tet]

/-- **Master mixed-volume comparison** (eq. 12 of `report.tex`):
if every normalized affine functional on `oppTet K` satisfies `h ≥ η + σ * (θ - 2)` with
`c = 2σ - η ≥ 0` and `λ = η + 2σ - 1 > 0`, then `r ≥ L * (λ * B - c * L)`. -/
theorem master_comparison {K : Set (Rd 3)} (hKcomp : IsCompact K) (hKconv : Convex ℝ K)
    (hPK : P_tet ⊆ K) (hL_pos : 0 < L_param K)
    {η σ : ℝ} (hc_nn : 0 ≤ 2 * σ - η) (hlam_pos : 0 < η + 2 * σ - 1)
    (hminor : ∀ (v : Fin 4 → Rd 3) (u : Rd 3) (c_off h : ℝ),
      AffineIndependent ℝ v →
      convexHull ℝ (Set.range v) = oppTet K →
      ⟪u, v 0⟫ + c_off = 0 →
      (∀ j : Fin 3, 0 ≤ ⟪u, v j.succ⟫ + c_off) →
      (∀ j : Fin 3, ⟪u, v j.succ⟫ + c_off ≤ 1) →
      (∃ j : Fin 3, ⟪u, v j.succ⟫ + c_off = 1) →
      (∀ x ∈ K, ⟪u, x⟫ + c_off ≤ h) →
      η + σ * (((⟪u, v 1⟫ + c_off) + (⟪u, v 2⟫ + c_off) + (⟪u, v 3⟫ + c_off)) - 2) ≤ h) :
    L_param K * ((η + 2 * σ - 1) * B_param K - (2 * σ - η) * L_param K) ≤
      (volume K).toReal / (8 / 3) := by
  let L := L_param K
  let c := 2 * σ - η
  let lam := η + 2 * σ - 1
  have hPcomp := P_tet_isHPolytope.isCompact
  have hPne : P_tet.Nonempty := ⟨0, zero_mem_P_tet⟩
  have hnegPcomp : IsCompact (-P_tet) := hPcomp.neg
  have hnegPne : (-P_tet).Nonempty := ⟨0, by simp [zero_mem_P_tet]⟩
  have hKne : K.Nonempty := ⟨0, hPK zero_mem_P_tet⟩
  -- Prove the Minkowski inclusion `t_opp K +ᵥ (0 • P_tet + (L * lam) • (-P_tet)) ⊆ K + (L * c) • P_tet + 0 • (-P_tet)`.
  have hincl_base : t_opp K +ᵥ ((L * lam) • (-P_tet)) ⊆ K + (L * c) • P_tet := by
    refine subset_of_supportFun_le
      ((hnegPcomp.smul (L * lam)).vadd (t_opp K))
      (hKcomp.add (hPcomp.smul (L * c)))
      (hKne.add hPne.smul_set)
      (hKconv.add (P_tet_isHPolytope.convex.smul _)) fun u => ?_
    by_cases hu : u = 0
    · subst hu
      have h0 : ∀ S : Set (Rd 3), S.Nonempty → supportFun S 0 = 0 := fun S ⟨x, hx⟩ => by
        simp only [supportFun, inner_zero_left]
        have : (fun _ : Rd 3 => (0 : ℝ)) '' S = {0} := by
          ext r; simp only [Set.mem_image, Set.mem_singleton_iff]
          exact ⟨by rintro ⟨_, _, rfl⟩; rfl, by rintro rfl; exact ⟨x, hx, rfl⟩⟩
        rw [this, csSup_singleton]
      rw [h0 _ hnegPne.smul_set.vadd_set, h0 _ (hKne.add hPne.smul_set)]
    · let v : Fin 4 → Rd 3 := fun i => t_opp K + L • vertP i
      have hAI : AffineIndependent ℝ v := by
        rw [affineIndependent_iff_tetEdgeMatrix_det_ne_zero]
        have hdet : (tetEdgeMatrix v).det = L ^ 3 * (tetEdgeMatrix vertP).det := by
          rw [Matrix.det_fin_three, Matrix.det_fin_three]
          simp only [tetEdgeMatrix, Matrix.of_apply, v, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            add_sub_add_left_eq_sub, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
          ring
        have hPdet : (tetEdgeMatrix vertP).det = -16 := by
          rw [Matrix.det_fin_three]; simp [tetEdgeMatrix, vertP]; norm_num
        rw [hdet, hPdet]; exact mul_ne_zero (pow_ne_zero 3 hL_pos.ne') (by norm_num)
      have hv_hull : convexHull ℝ (Set.range v) = oppTet K := (oppTet_eq_convexHull hL_pos).symm
      obtain ⟨i₀, _, hi₀⟩ := Finset.exists_min_image Finset.univ (fun i : Fin 4 => ⟪u, v i⟫) Finset.univ_nonempty
      obtain ⟨i₁, _, hi₁⟩ := Finset.exists_max_image Finset.univ (fun i : Fin 4 => ⟪u, v i⟫) Finset.univ_nonempty
      let p_u := supportFun P_tet u
      let q_u := supportFun (-P_tet) u
      have hmax_v : ⟪u, v i₁⟫ = ⟪u, t_opp K⟫ + L * p_u := by
        have h1 : ∀ i, ⟪u, v i⟫ = ⟪u, t_opp K⟫ + L * ⟪u, vertP i⟫ := fun i => by
          simp [v, inner_add_right, inner_smul_right]
        have hsupP : p_u = ⟪u, vertP i₁⟫ := by
          refine le_antisymm ?_ (inner_le_supportFun hPcomp (vertP_mem_P_tet i₁) u)
          rw [supportFun_le_iff hPcomp hPne]
          intro x hx
          rw [P_tet_eq_convexHull] at hx
          exact (convexHull_min (by
            rintro _ ⟨i, rfl⟩
            have := hi₁ i (Finset.mem_univ i)
            rw [h1 i, h1 i₁] at this
            exact le_of_mul_le_mul_left (by linarith : L * ⟪u, vertP i⟫ ≤ L * ⟪u, vertP i₁⟫) hL_pos)
            (convex_halfSpace_le (innerSL ℝ u).isLinear _)) hx
        rw [h1 i₁, hsupP]
      have hmin_v : ⟪u, v i₀⟫ = ⟪u, t_opp K⟫ - L * q_u := by
        have h1 : ∀ i, ⟪u, v i⟫ = ⟪u, t_opp K⟫ + L * ⟪u, vertP i⟫ := fun i => by
          simp [v, inner_add_right, inner_smul_right]
        have hsupnP : q_u = -⟪u, vertP i₀⟫ := by
          dsimp only [q_u]; rw [supportFun_neg hPcomp hPne]
          refine le_antisymm ?_ (by
            have := inner_le_supportFun hPcomp (vertP_mem_P_tet i₀) (-u)
            rwa [inner_neg_left] at this)
          rw [supportFun_le_iff hPcomp hPne]
          intro x hx
          rw [P_tet_eq_convexHull] at hx
          exact (convexHull_min (by
            rintro _ ⟨i, rfl⟩
            change ⟪-u, vertP i⟫ ≤ -⟪u, vertP i₀⟫
            rw [inner_neg_left]
            have := hi₀ i (Finset.mem_univ i)
            rw [h1 i, h1 i₀] at this
            linarith [le_of_mul_le_mul_left (by linarith : L * ⟪u, vertP i₀⟫ ≤ L * ⟪u, vertP i⟫) hL_pos])
            (convex_halfSpace_le (innerSL ℝ (-u)).isLinear _)) hx
        rw [h1 i₀, hsupnP]; ring
      have hpq_pos : 0 < p_u + q_u := by
        have h0P : (0 : Rd 3) ∈ interior P_tet := zero_mem_interior_P_tet
        obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp isOpen_interior 0 h0P
        have hunorm : 0 < ‖u‖ := norm_pos_iff.mpr hu
        have hmem : (r / (2 * ‖u‖)) • u ∈ P_tet := interior_subset (hb (by
          rw [Metric.mem_ball, dist_eq_norm, sub_zero, norm_smul, Real.norm_eq_abs,
            abs_of_pos (by positivity)]
          have : r / (2 * ‖u‖) * ‖u‖ = r / 2 := by field_simp [hunorm.ne']
          linarith))
        have h1 := inner_le_supportFun hPcomp hmem u
        rw [inner_smul_right, real_inner_self_eq_norm_sq] at h1
        have hp_pos : 0 < p_u := lt_of_lt_of_le (by positivity) h1
        have hq_nn : 0 ≤ q_u := by
          have := inner_le_supportFun hnegPcomp (by simp [zero_mem_P_tet] : (0 : Rd 3) ∈ -P_tet) u
          simpa using this
        linarith
      let range_u : ℝ := L * (p_u + q_u)
      have hrange_pos : 0 < range_u := mul_pos hL_pos hpq_pos
      let σp : Equiv.Perm (Fin 4) := Equiv.swap 0 i₀
      let v' : Fin 4 → Rd 3 := v ∘ σp
      have hAI' : AffineIndependent ℝ v' := hAI.comp_embedding σp.toEmbedding
      have hv'_hull : convexHull ℝ (Set.range v') = oppTet K := by
        have hr : Set.range v' = Set.range v := by
          ext y; exact ⟨by rintro ⟨k, rfl⟩; exact ⟨σp k, rfl⟩,
            by rintro ⟨k, rfl⟩; exact ⟨σp.symm k, by simp [v']⟩⟩
        rw [hr]; exact hv_hull
      let u' : Rd 3 := range_u⁻¹ • u
      let c_off : ℝ := -(⟪u, v i₀⟫) / range_u
      have h0 : ⟪u', v' 0⟫ + c_off = 0 := by
        simp only [u', c_off, v', σp, Function.comp_apply, Equiv.swap_apply_left, inner_smul_left,
          RCLike.conj_to_real]
        field_simp [hrange_pos.ne']; ring
      have hw0 : ∀ j : Fin 3, 0 ≤ ⟪u', v' j.succ⟫ + c_off := fun j => by
        simp only [u', c_off, inner_smul_left, RCLike.conj_to_real]
        have hge := hi₀ (σp j.succ) (Finset.mem_univ _)
        have : range_u⁻¹ * ⟪u, v' j.succ⟫ + -(⟪u, v i₀⟫) / range_u =
            (⟪u, v (σp j.succ)⟫ - ⟪u, v i₀⟫) / range_u := by dsimp [v']; ring
        rw [this]; exact div_nonneg (sub_nonneg.mpr hge) hrange_pos.le
      have hw1 : ∀ j : Fin 3, ⟪u', v' j.succ⟫ + c_off ≤ 1 := fun j => by
        simp only [u', c_off, inner_smul_left, RCLike.conj_to_real]
        have hle := hi₁ (σp j.succ) (Finset.mem_univ _)
        have hdiff : ⟪u, v i₁⟫ - ⟪u, v i₀⟫ = range_u := by
          rw [hmax_v, hmin_v]; dsimp [range_u]; ring
        have : range_u⁻¹ * ⟪u, v' j.succ⟫ + -(⟪u, v i₀⟫) / range_u =
            (⟪u, v (σp j.succ)⟫ - ⟪u, v i₀⟫) / range_u := by dsimp [v']; ring
        rw [this]; exact (div_le_one hrange_pos).mpr (by linarith)
      have hmax : ∃ j : Fin 3, ⟪u', v' j.succ⟫ + c_off = 1 := by
        have hne : σp.symm i₁ ≠ 0 := by
          intro h0'; have := congrArg σp h0'; simp [σp] at this
          have hdiff : ⟪u, v i₁⟫ - ⟪u, v i₀⟫ = range_u := by rw [hmax_v, hmin_v]; dsimp [range_u]; ring
          rw [this] at hdiff; linarith
        refine ⟨(σp.symm i₁).pred hne, ?_⟩
        simp only [u', c_off, v', Function.comp_apply, Fin.succ_pred, Equiv.apply_symm_apply,
          inner_smul_left, RCLike.conj_to_real]
        have hdiff : ⟪u, v i₁⟫ - ⟪u, v i₀⟫ = range_u := by rw [hmax_v, hmin_v]; dsimp [range_u]; ring
        field_simp [hrange_pos.ne']; linarith
      let h_val : ℝ := (supportFun K u - ⟪u, v i₀⟫) / range_u
      have hK_le : ∀ x ∈ K, ⟪u', x⟫ + c_off ≤ h_val := fun x hx => by
        simp only [u', c_off, h_val, inner_smul_left, RCLike.conj_to_real]
        have hle := inner_le_supportFun hKcomp hx u
        have : range_u⁻¹ * ⟪u, x⟫ + -(⟪u, v i₀⟫) / range_u = (⟪u, x⟫ - ⟪u, v i₀⟫) / range_u := by ring
        rw [this]; exact div_le_div_of_nonneg_right (sub_le_sub_right hle _) hrange_pos.le
      have hm := hminor v' u' c_off h_val hAI' hv'_hull h0 hw0 hw1 hmax hK_le
      -- Compute `θ = 4 * q_u / (p_u + q_u)` using `∑ i, vertP i = 0`.
      have hθ_eq : (⟪u', v' 1⟫ + c_off) + (⟪u', v' 2⟫ + c_off) + (⟪u', v' 3⟫ + c_off) =
          4 * q_u / (p_u + q_u) := by
        have htot : ∑ i : Fin 4, ⟪u, v' i⟫ = 4 * ⟪u, t_opp K⟫ := by
          change ∑ i : Fin 4, ⟪u, v (σp i)⟫ = 4 * ⟪u, t_opp K⟫
          rw [Equiv.sum_comp σp (fun i => ⟪u, v i⟫)]
          simp only [v, inner_add_right, inner_smul_right, Finset.sum_add_distrib,
            ← Finset.mul_sum, ← inner_sum, sum_vertP, inner_zero_right, mul_zero, add_zero,
            Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ]
          norm_num
        rw [Fin.sum_univ_four] at htot
        have hv'0 : ⟪u, v' 0⟫ = ⟪u, v i₀⟫ := by simp [v', σp]
        have hsum3 : ⟪u, v' 1⟫ + ⟪u, v' 2⟫ + ⟪u, v' 3⟫ - 3 * ⟪u, v i₀⟫ = 4 * (L * q_u) := by
          linarith [hmin_v, hv'0, htot]
        simp only [u', c_off, inner_smul_left, RCLike.conj_to_real]
        have h1 : range_u⁻¹ * ⟪u, v' 1⟫ + -(⟪u, v i₀⟫) / range_u +
            (range_u⁻¹ * ⟪u, v' 2⟫ + -(⟪u, v i₀⟫) / range_u) +
            (range_u⁻¹ * ⟪u, v' 3⟫ + -(⟪u, v i₀⟫) / range_u) =
            (⟪u, v' 1⟫ + ⟪u, v' 2⟫ + ⟪u, v' 3⟫ - 3 * ⟪u, v i₀⟫) / range_u := by ring
        rw [h1, hsum3]
        have hLne : L ≠ 0 := hL_pos.ne'
        dsimp only [range_u]; field_simp [hLne, hpq_pos.ne']
      rw [hθ_eq] at hm
      -- Multiply `hm` by `range_u = L * (p_u + q_u) > 0`!
      have hmul := mul_le_mul_of_nonneg_right hm hrange_pos.le
      rw [show h_val * range_u = supportFun K u - ⟪u, v i₀⟫ from div_mul_cancel₀ _ hrange_pos.ne',
        hmin_v] at hmul
      have hLHS_alg : (η + σ * (4 * q_u / (p_u + q_u) - 2)) * range_u =
          L * (lam * q_u - c * p_u) + L * q_u := by
        dsimp only [range_u, lam, c]; field_simp [hpq_pos.ne']; ring
      rw [hLHS_alg] at hmul
      rw [supportFun_vadd (hnegPcomp.smul (L * lam)) hnegPne.smul_set,
        supportFun_smul_nonneg hnegPcomp hnegPne (mul_nonneg hL_pos.le hlam_pos.le),
        supportFun_add hKcomp hKne (hPcomp.smul (L * c)) hPne.smul_set,
        supportFun_smul_nonneg hPcomp hPne (mul_nonneg hL_pos.le hc_nn)]
      dsimp only [p_u, q_u] at hmul ⊢
      linarith
  have hincl : t_opp K +ᵥ ((0 : ℝ) • P_tet + (L * lam) • (-P_tet)) ⊆
      K + (L * c) • P_tet + (0 : ℝ) • (-P_tet) := by
    have h0P : (0 : ℝ) • P_tet = {0} := zero_smul_set_eq hPne
    have h0nP : (0 : ℝ) • (-P_tet) = {0} := zero_smul_set_eq hnegPne
    simp only [h0P, h0nP, zero_singleton_add, add_zero_singleton]
    exact hincl_base
  have hbd := mixedVolume_inclusion_bound hKcomp hKconv hPK le_rfl (mul_nonneg hL_pos.le hlam_pos.le)
    (mul_nonneg hL_pos.le hc_nn) le_rfl hincl
  linarith

/-- **Lemma 5 (Monotonic localization, parameterized in `e`):**
For `3 < X < b₀ < 6`, `X^3 < 32`, `X^4 < 108`, let `e_X ∈ (0, 1/6)` satisfy `C_fun e_X = (X/3)^3`.
Then for any `e ∈ [0, e_X]` with `L = 3 * (C_fun e)^(1/3)`,
`X * ((1/3 + e_X - 2 * gamma_fun e_X) * b₀ - (3 * e_X - 2 * gamma_fun e_X) * X) ≤
 L * ((1/3 + e - 2 * gamma_fun e) * b₀ - (3 * e - 2 * gamma_fun e) * L)`. -/
theorem F_b0_antitone {X b₀ e e_X : ℝ}
    (h3X : 3 < X) (hXb : X < b₀) (hb6 : b₀ < 6) (hX4 : X ^ 4 < 108)
    (he0 : 0 ≤ e) (heeX : e ≤ e_X) (heX1 : e_X < 1 / 6)
    (hCeX : C_fun e_X = (X / 3) ^ 3) :
    let L := 3 * (C_fun e) ^ (1 / 3 : ℝ)
    X * ((1 / 3 + e_X - 2 * gamma_fun e_X) * b₀ - (3 * e_X - 2 * gamma_fun e_X) * X) ≤
      L * ((1 / 3 + e - 2 * gamma_fun e) * b₀ - (3 * e - 2 * gamma_fun e) * L) := by
  let L_of : ℝ → ℝ := fun t => 3 * (C_fun t) ^ (1 / 3 : ℝ)
  let g : ℝ → ℝ := fun t =>
    L_of t * (b₀ / 3 + t * (b₀ - 3 * L_of t) + 2 * gamma_fun t * (L_of t - b₀))
  have hLeX : L_of e_X = X := by
    dsimp only [L_of]; rw [hCeX, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith : (0 : ℝ) ≤ X / 3)]
    norm_num; ring
  have hL_ge3 : ∀ t ∈ Set.Icc (0 : ℝ) e_X, 3 ≤ L_of t := fun t ht => by
    have hC1 : 1 ≤ C_fun t := by
      rcases eq_or_lt_of_le ht.1 with rfl | hp
      · rw [C_fun_zero]
      · rw [← C_fun_zero]; exact (C_fun_strictMonoOn ⟨le_rfl, by norm_num⟩ ⟨ht.1, ht.2.trans heX1.le⟩ hp).le
    have hpow : 1 ≤ (C_fun t) ^ (1 / 3 : ℝ) := Real.one_le_rpow hC1 (by norm_num)
    dsimp [L_of]; linarith
  have hL_leX : ∀ t ∈ Set.Icc (0 : ℝ) e_X, L_of t ≤ X := fun t ht => by
    have hCle : C_fun t ≤ C_fun e_X := by
      rcases eq_or_lt_of_le ht.2 with rfl | hlt
      · exact le_rfl
      · exact (C_fun_strictMonoOn ⟨ht.1, ht.2.trans heX1.le⟩ ⟨he0.trans heeX, heX1.le⟩ hlt).le
    have hpow : (C_fun t) ^ (1 / 3 : ℝ) ≤ (C_fun e_X) ^ (1 / 3 : ℝ) :=
      Real.rpow_le_rpow (div_nonneg (by norm_num) (C_denom_pos ht.1 (ht.2.trans heX1.le)).le) hCle (by norm_num)
    rw [← hLeX]; dsimp [L_of]; linarith
  -- Compute `HasDerivAt g (g' t) t` on `t ∈ Ioo 0 e_X` and show `g' t ≤ 0`.
  have hcont : ContinuousOn g (Set.Icc 0 e_X) := by
    have hCcont : ContinuousOn C_fun (Set.Icc 0 e_X) :=
      C_fun_continuousOn.mono fun t ht => ⟨ht.1, ht.2.trans heX1.le⟩
    have hLcont : ContinuousOn L_of (Set.Icc 0 e_X) :=
      continuousOn_const.mul (hCcont.rpow_const fun t ht => Or.inl
        (div_pos (by norm_num) (C_denom_pos ht.1 (ht.2.trans heX1.le))).ne')
    have hGcont : ContinuousOn gamma_fun (Set.Icc 0 e_X) := by
      intro t ht
      unfold gamma_fun
      refine (continuousWithinAt_id.sub continuousWithinAt_const).add
        (continuousWithinAt_const.div (continuousWithinAt_const.mul ?_) ?_)
      · exact (Real.continuous_sqrt.comp (by fun_prop : Continuous fun s : ℝ => 1 + 3 * s)).continuousWithinAt
      · exact mul_ne_zero (by norm_num) (Real.sqrt_pos.mpr (by linarith [ht.1])).ne'
    exact hLcont.mul ((continuousOn_const.add (continuousOn_id.mul (continuousOn_const.sub
      (continuousOn_const.mul hLcont)))).add ((continuousOn_const.mul hGcont).mul
      (hLcont.sub continuousOn_const)))
  have hanti : AntitoneOn g (Set.Icc 0 e_X) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 e_X) hcont ?_ ?_
    · -- Differentiable on `Ioo 0 e_X`
      intro t ht
      rw [interior_Icc] at ht
      have h13 : 0 < 1 + 3 * t := by linarith [ht.1]
      have h23 : 0 < 2 - 3 * t := by linarith [ht.2.trans heX1]
      have hCpos : 0 < C_fun t := div_pos (by norm_num) (C_denom_pos ht.1.le (ht.2.trans heX1).le)
      have hCdiff : DifferentiableAt ℝ C_fun t := by
        unfold C_fun
        exact (differentiableAt_const 4).div (by fun_prop) (C_denom_pos ht.1.le (ht.2.trans heX1).le).ne'
      have hLdiff : DifferentiableAt ℝ L_of t :=
        (hCdiff.rpow_const (Or.inl hCpos.ne')).const_mul 3
      have hGdiff : DifferentiableAt ℝ gamma_fun t := by
        unfold gamma_fun
        have hlin : HasDerivAt (fun s : ℝ => 1 + 3 * s) 3 t := by
          have := ((hasDerivAt_id t).const_mul 3).const_add 1
          exact this.congr_deriv (by ring)
        have hsq : DifferentiableAt ℝ (fun s : ℝ => Real.sqrt (1 + 3 * s)) t :=
          (hlin.sqrt h13.ne').differentiableAt
        exact (differentiableAt_id.sub (differentiableAt_const _)).add
          ((differentiableAt_const 2).div (hsq.const_mul 3) (mul_ne_zero (by norm_num) (Real.sqrt_pos.mpr h13).ne'))
      exact (hLdiff.mul (((differentiableAt_const _).add (differentiableAt_id.mul
        ((differentiableAt_const _).sub (hLdiff.const_mul 3)))).add
        ((hGdiff.const_mul 2).mul (hLdiff.sub (differentiableAt_const _))))).differentiableWithinAt
    · -- `deriv g t ≤ 0` on `Ioo 0 e_X`
      intro t ht
      rw [interior_Icc] at ht
      have ht_icc : t ∈ Set.Icc (0 : ℝ) e_X := ⟨ht.1.le, ht.2.le⟩
      have h13 : 0 < 1 + 3 * t := by linarith [ht.1]
      have h23 : 0 < 2 - 3 * t := by linarith [ht.2.trans heX1]
      have hden_pos : 0 < (1 + 3 * t) * (2 - 3 * t) ^ 2 := C_denom_pos ht.1.le (ht.2.trans heX1).le
      have hCpos : 0 < C_fun t := div_pos (by norm_num) hden_pos
      -- Derivative of `C_fun`: `C'(t) = 27 t / ((1 + 3t)(2 - 3t)) * C_fun t`
      have hCderiv : HasDerivAt C_fun (27 * t / ((1 + 3 * t) * (2 - 3 * t)) * C_fun t) t := by
        have hdenom : HasDerivAt (fun s : ℝ => 4 - 27 * s ^ 2 + 27 * s ^ 3) (-27 * t * (2 - 3 * t)) t := by
          have h1 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
            simpa using hasDerivAt_pow 2 t
          have h2 : HasDerivAt (fun s : ℝ => s ^ 3) (3 * t ^ 2) t := by
            simpa using hasDerivAt_pow 3 t
          have h3 := ((hasDerivAt_const t (4 : ℝ)).sub (h1.const_mul 27)).add (h2.const_mul 27)
          exact h3.congr_deriv (by ring)
        have hCeq : C_fun = fun s => 4 / (4 - 27 * s ^ 2 + 27 * s ^ 3) := by
          ext s; unfold C_fun; rw [C_denom_expand]
        rw [hCeq]
        have hdiv := (hasDerivAt_const t (4 : ℝ)).div hdenom (by rw [← C_denom_expand]; exact hden_pos.ne')
        refine hdiv.congr_deriv ?_
        simp_rw [← C_denom_expand]
        field_simp [h13.ne', h23.ne', hden_pos.ne']
        ring
      -- Derivative of `L_of`: `L'(t) = L_of t * 9 * t / ((1 + 3t)(2 - 3t))`
      let L' : ℝ := L_of t * (9 * t / ((1 + 3 * t) * (2 - 3 * t)))
      have hLderiv : HasDerivAt L_of L' t := by
        have hpow := hCderiv.rpow_const (p := (1 / 3 : ℝ)) (Or.inl hCpos.ne')
        have hmul := hpow.const_mul 3
        refine hmul.congr_deriv ?_
        dsimp only [L', L_of]
        have hsub : (1 / 3 : ℝ) - 1 = (1 / 3 : ℝ) + (-1 : ℝ) := by norm_num
        rw [hsub, Real.rpow_add hCpos, Real.rpow_neg_one]
        field_simp [hCpos.ne', h13.ne', h23.ne']
        ring
      -- Derivative of `gamma_fun`: `γ'(t) = 1 - 1 / ((1 + 3t) * √(1 + 3t)) ≥ 0`
      let γ' : ℝ := 1 - 1 / ((1 + 3 * t) * Real.sqrt (1 + 3 * t))
      have hGderiv : HasDerivAt gamma_fun γ' t := by
        unfold gamma_fun
        have hlin : HasDerivAt (fun s : ℝ => 1 + 3 * s) 3 t := by
          have := ((hasDerivAt_id t).const_mul 3).const_add 1
          exact this.congr_deriv (by ring)
        have hsq : HasDerivAt (fun s : ℝ => Real.sqrt (1 + 3 * s)) (3 / (2 * Real.sqrt (1 + 3 * t))) t :=
          hlin.sqrt h13.ne'
        have hdiv := (hasDerivAt_const t (2 : ℝ)).div (hsq.const_mul 3)
          (mul_ne_zero (by norm_num) (Real.sqrt_pos.mpr h13).ne')
        have htot := ((hasDerivAt_id t).sub (hasDerivAt_const t (2 / 3 : ℝ))).add hdiv
        refine htot.congr_deriv ?_
        dsimp only [γ']
        have hspos : 0 < Real.sqrt (1 + 3 * t) := Real.sqrt_pos.mpr h13
        have hsq2 : Real.sqrt (1 + 3 * t) ^ 2 = 1 + 3 * t := Real.sq_sqrt h13.le
        field_simp [hspos.ne', h13.ne']
        nlinarith [hsq2]
      -- Assemble `HasDerivAt g g' t`.
      have hgderiv : HasDerivAt g
          (L' * (b₀ / 3 + t * (b₀ - 6 * L_of t) + 2 * gamma_fun t * (2 * L_of t - b₀)) +
            L_of t * (b₀ - 3 * L_of t) + 2 * L_of t * γ' * (L_of t - b₀)) t := by
        have h1 : HasDerivAt (fun s => b₀ - 3 * L_of s) (-3 * L') t :=
          ((hasDerivAt_const t b₀).sub (hLderiv.const_mul 3)).congr_deriv (by ring)
        have h2 : HasDerivAt (fun s => s * (b₀ - 3 * L_of s)) (1 * (b₀ - 3 * L_of t) + t * (-3 * L')) t :=
          (hasDerivAt_id t).mul h1
        have h3 : HasDerivAt (fun s => 2 * gamma_fun s * (L_of s - b₀))
            ((2 * γ') * (L_of t - b₀) + (2 * gamma_fun t) * L') t :=
          (hGderiv.const_mul 2).mul ((hLderiv.sub (hasDerivAt_const t b₀)).congr_deriv (by ring))
        have h4 := hLderiv.mul (((hasDerivAt_const t (b₀ / 3)).add h2).add h3)
        refine h4.congr_deriv ?_
        dsimp only [Pi.add_apply]; ring
      rw [hgderiv.deriv]
      -- Bound every term!
      have hLt3 : 3 ≤ L_of t := hL_ge3 t ht_icc
      have hLtX : L_of t ≤ X := hL_leX t ht_icc
      have hL'_pos : 0 < L' := by
        dsimp only [L']; exact mul_pos (by linarith) (div_pos (by linarith [ht.1]) (mul_pos h13 h23))
      -- Show `L' < 3`: `L_of t ^ 3 = 108 / ((1 + 3t)(2 - 3t)^2)`, so `L' = L_of t ^ 4 * 3t(2 - 3t) / 36 < 108 / 36 = 3`!
      have hL'_lt3 : L' < 3 := by
        have hL3 : (L_of t) ^ 3 = 108 / ((1 + 3 * t) * (2 - 3 * t) ^ 2) := by
          dsimp only [L_of, C_fun]
          rw [mul_pow, ← Real.rpow_natCast ((4 / ((1 + 3 * t) * (2 - 3 * t) ^ 2)) ^ (1 / 3 : ℝ)),
            ← Real.rpow_mul (div_nonneg (by norm_num) hden_pos.le)]
          norm_num; ring
        have hL'eq : L' = (L_of t) ^ 4 * (3 * t * (2 - 3 * t)) / 36 := by
          have h1 : (L_of t) ^ 4 = L_of t * (L_of t) ^ 3 := by ring
          rw [h1, hL3]
          dsimp only [L']
          field_simp [h13.ne', h23.ne']
          ring
        have hLt4 : (L_of t) ^ 4 < 108 :=
          (pow_le_pow_left₀ (by linarith) hLtX 4).trans_lt hX4
        have h3t23 : 3 * t * (2 - 3 * t) < 1 := by
          nlinarith [sq_pos_of_neg (by linarith [ht.2.trans heX1] : 3 * t - 1 < 0)]
        rw [hL'eq]
        nlinarith [pow_pos (by linarith : 0 < L_of t) 4, mul_pos (by linarith [ht.1] : 0 < 3 * t) h23]
      have hγ'_nn : 0 ≤ γ' := by
        dsimp only [γ']
        have hge1 : 1 ≤ (1 + 3 * t) * Real.sqrt (1 + 3 * t) := by
          have hsq : 1 ≤ Real.sqrt (1 + 3 * t) := Real.sqrt_one.symm.le.trans (Real.sqrt_le_sqrt (by linarith [ht.1]))
          nlinarith [ht.1]
        have hdiv : 1 / ((1 + 3 * t) * Real.sqrt (1 + 3 * t)) ≤ 1 := div_le_one_of_le₀ hge1 (by positivity)
        linarith
      have hmid_le0 : t * (b₀ - 6 * L_of t) + 2 * gamma_fun t * (2 * L_of t - b₀) ≤ 0 := by
        have hγle := gamma_fun_le_self ht.1.le
        have h2Lb : 0 ≤ 2 * L_of t - b₀ := by linarith
        nlinarith [ht.1]
      have hlast_le0 : 2 * L_of t * γ' * (L_of t - b₀) ≤ 0 := by
        have : L_of t - b₀ ≤ 0 := by linarith
        nlinarith [mul_nonneg (by linarith : 0 ≤ 2 * L_of t) hγ'_nn]
      have hmain : L' * (b₀ / 3) + L_of t * (b₀ - 3 * L_of t) < 0 := by
        have h1 : L' * (b₀ / 3) < b₀ := by nlinarith
        have h2 : b₀ + L_of t * (b₀ - 3 * L_of t) < 0 := by
          have : b₀ + L_of t * (b₀ - 3 * L_of t) =
              (4 * b₀ - 27) + (b₀ - 18) * (L_of t - 3) - 3 * (L_of t - 3) ^ 2 := by ring
          nlinarith [sq_nonneg (L_of t - 3)]
        linarith
      nlinarith
  have hge := hanti ⟨he0, heeX⟩ ⟨he0.trans heeX, le_rfl⟩ heeX
  dsimp only [g] at hge
  rw [hLeX] at hge
  linarith

/-- Every facet of the opposite supporting tetrahedron `oppTet K` meets `K`. -/
private lemma oppTet_facet_meets_K {K : Set (Rd 3)} (hKcomp : IsCompact K) (hKne : K.Nonempty)
    (hLpos : 0 < L_param K) {v : Fin 4 → Rd 3}
    (hv_hull : convexHull ℝ (Set.range v) = oppTet K)
    (hKW : K ⊆ convexHull ℝ (Set.range v)) :
    ∃ x ∈ K, x ∈ convexHull ℝ (Set.range fun j : Fin 3 => v j.succ) := by
  have hv_sub : ∀ k : Fin 4, v k ∈ oppTet K := fun k => hv_hull ▸ subset_convexHull ℝ _ (Set.mem_range_self k)
  have hw_sub_v : ∀ i : Fin 4, ∃ k : Fin 4, v k = t_opp K + L_param K • vertP i := by
    intro i
    let wi := t_opp K + L_param K • vertP i
    have hwi_in : wi ∈ convexHull ℝ (Set.range v) := by
      rw [hv_hull, oppTet_eq_convexHull hLpos]
      exact subset_convexHull ℝ _ (Set.mem_range_self i)
    have hmax_wi : ∀ x ∈ oppTet K, ⟪vertP i, x⟫ ≤ ⟪vertP i, wi⟫ ∧
        (⟪vertP i, x⟫ = ⟪vertP i, wi⟫ → x = wi) := by
      intro x hx
      rw [oppTet_eq_vadd_smul hLpos] at hx
      rcases hx with ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      change ⟪vertP i, t_opp K + L_param K • p⟫ ≤ ⟪vertP i, t_opp K + L_param K • vertP i⟫ ∧ _
      rw [inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, vertP_inner_self]
      have hp_le : ⟪vertP i, p⟫ ≤ 3 := by
        have := inner_le_supportFun P_tet_isHPolytope.isCompact hp (vertP i)
        rwa [P_tet_supportFun_vertP i] at this
      refine ⟨by nlinarith, fun heq => ?_⟩
      dsimp only [vadd_eq_add] at heq
      rw [inner_add_right, inner_smul_right] at heq
      have hp3 : ⟪vertP i, p⟫ = 3 := by nlinarith
      have hp_eq : p = vertP i := by
        have hsum : ∑ j : Fin 4, ⟪-vertP j, p⟫ = 0 := by
          rw [← sum_inner]
          have : ∑ j : Fin 4, -vertP j = 0 := by rw [Finset.sum_neg_distrib, sum_vertP, neg_zero]
          rw [this, inner_zero_left]
        have hsplit := Finset.add_sum_erase Finset.univ (fun j => ⟪-vertP j, p⟫) (Finset.mem_univ i)
        rw [inner_neg_left, hp3] at hsplit
        have hothers : ∀ j ∈ Finset.univ.erase i, ⟪-vertP j, p⟫ = 1 := by
          intro j hj; by_contra hne
          have hlt : ⟪-vertP j, p⟫ < 1 := lt_of_le_of_ne (hp j) hne
          have hsum_lt : ∑ k ∈ Finset.univ.erase i, ⟪-vertP k, p⟫ < 3 := by
            calc ∑ k ∈ Finset.univ.erase i, ⟪-vertP k, p⟫
                < ∑ _k ∈ Finset.univ.erase i, (1 : ℝ) :=
                  Finset.sum_lt_sum (fun k _ => hp k) ⟨j, hj, hlt⟩
              _ = 3 := by simp
          linarith
        ext r
        have h0 := hothers 0; have h1 := hothers 1; have h2 := hothers 2; have h3 := hothers 3
        simp only [inner_neg_left, inner_vertP_eq] at h0 h1 h2 h3 hp3
        match i with
        | 0 =>
          specialize h1 (by simp); specialize h2 (by simp); specialize h3 (by simp)
          match r with
          | 0 => change p 0 = 1; linarith
          | 1 => change p 1 = 1; linarith
          | 2 => change p 2 = 1; linarith
        | 1 =>
          specialize h0 (by simp); specialize h2 (by simp); specialize h3 (by simp)
          match r with
          | 0 => change p 0 = 1; linarith
          | 1 => change p 1 = -1; linarith
          | 2 => change p 2 = -1; linarith
        | 2 =>
          specialize h0 (by simp); specialize h1 (by simp); specialize h3 (by simp)
          match r with
          | 0 => change p 0 = -1; linarith
          | 1 => change p 1 = 1; linarith
          | 2 => change p 2 = -1; linarith
        | 3 =>
          specialize h0 (by simp); specialize h1 (by simp); specialize h2 (by simp)
          match r with
          | 0 => change p 0 = -1; linarith
          | 1 => change p 1 = -1; linarith
          | 2 => change p 2 = 1; linarith
      rw [hp_eq]; rfl
    have hex_k : ∃ k : Fin 4, ⟪vertP i, wi⟫ ≤ ⟪vertP i, v k⟫ := by
      by_contra hall; push Not at hall
      obtain ⟨k_max, _, hk_max⟩ := Finset.exists_max_image Finset.univ
        (fun k : Fin 4 => ⟪vertP i, v k⟫) Finset.univ_nonempty
      have hlt : ⟪vertP i, v k_max⟫ < ⟪vertP i, wi⟫ := hall k_max
      have hle_wi : ⟪vertP i, wi⟫ ≤ ⟪vertP i, v k_max⟫ :=
        (convexHull_min (by rintro _ ⟨k, rfl⟩; exact hk_max k (Finset.mem_univ k))
          (convex_halfSpace_le (innerSL ℝ (vertP i)).isLinear _)) hwi_in
      linarith
    obtain ⟨k, hk⟩ := hex_k
    have ⟨hle, heq⟩ := hmax_wi (v k) (hv_sub k)
    exact ⟨k, heq (le_antisymm hle hk)⟩
  choose idx hidx using hw_sub_v
  have hidx_inj : Function.Injective idx := by
    intro i j hij
    have h1 : t_opp K + L_param K • vertP i = t_opp K + L_param K • vertP j := by
      rw [← hidx i, ← hidx j, hij]
    have h2 : vertP i = vertP j := by
      have h3 : L_param K • vertP i = L_param K • vertP j := add_left_cancel h1
      exact smul_right_injective (Rd 3) hLpos.ne' h3
    by_contra hne
    have := vertP_inner_ne hne
    rw [h2, vertP_inner_self] at this; norm_num at this
  have hidx_surj : Function.Surjective idx := Finite.injective_iff_surjective.mp hidx_inj
  obtain ⟨i₀, hi₀'⟩ := hidx_surj 0
  have hi₀ : t_opp K + L_param K • vertP i₀ = v 0 := by rw [← hidx i₀, hi₀']
  obtain ⟨x, hxK, hx_att⟩ := supportFun_attained hKcomp hKne (-vertP i₀)
  refine ⟨x, hxK, ?_⟩
  have hxW := hKW hxK
  rw [convexHull_fin4_eq_vadd_image] at hxW
  rcases hxW with ⟨_, ⟨a, ⟨ha0, ha1, ha2, hasum⟩, rfl⟩, rfl⟩
  have hv0_lt : ⟪-vertP i₀, v 0⟫ < supportFun K (-vertP i₀) := by
    rw [← hi₀]
    simp only [inner_add_right, inner_smul_right, inner_neg_left, vertP_inner_self]
    have h1 := inner_neg_vertP_t_opp K i₀
    rw [inner_neg_left] at h1
    linarith
  have hvs_le : ∀ j : Fin 3, ⟪-vertP i₀, v j.succ⟫ ≤ supportFun K (-vertP i₀) := fun j =>
    (hv_hull ▸ subset_convexHull ℝ _ (Set.mem_range_self j.succ)) i₀
  have hlin : ⟪-vertP i₀, v 0 +ᵥ tetEdgeMap v a⟫ =
      (1 - a 0 - a 1 - a 2) * ⟪-vertP i₀, v 0⟫ +
      a 0 * ⟪-vertP i₀, v 1⟫ + a 1 * ⟪-vertP i₀, v 2⟫ + a 2 * ⟪-vertP i₀, v 3⟫ := by
    have h1 : v 0 +ᵥ tetEdgeMap v a =
        (1 - a 0 - a 1 - a 2) • v 0 + a 0 • v 1 + a 1 • v 2 + a 2 • v 3 := by
      ext r
      rw [vadd_eq_add, PiLp.add_apply, tetEdgeMap_apply, Fin.sum_univ_three]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
      have hs2 : Fin.succ (2 : Fin 3) = (3 : Fin 4) := rfl
      rw [hs2]; ring
    rw [h1]; simp only [inner_add_right, inner_smul_right]
  dsimp only at hx_att ⊢
  rw [hlin] at hx_att
  have hs0 : (0 : Fin 3).succ = 1 := rfl
  have hs1 : (1 : Fin 3).succ = 2 := rfl
  have hs2 : (2 : Fin 3).succ = 3 := rfl
  have hv1 := hvs_le 0; rw [hs0] at hv1
  have hv2 := hvs_le 1; rw [hs1] at hv2
  have hv3 := hvs_le 2; rw [hs2] at hv3
  have hw0_eq : 1 - a 0 - a 1 - a 2 = 0 := by
    by_contra hne
    have hpos0 : 0 < 1 - a 0 - a 1 - a 2 := lt_of_le_of_ne (by linarith) (Ne.symm hne)
    nlinarith
  have hcomb : v 0 +ᵥ tetEdgeMap v a =
      Finset.univ.centerMass (fun j : Fin 3 => a j) (fun j : Fin 3 => v j.succ) := by
    rw [Finset.centerMass_eq_of_sum_1 _ _ (by simp [Fin.sum_univ_three]; linarith)]
    ext r
    rw [vadd_eq_add, PiLp.add_apply, tetEdgeMap_apply, Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
    rw [hs2]
    have hdiff : v 0 r + ((v 1 r - v 0 r) * a 0 + (v 2 r - v 0 r) * a 1 + (v 3 r - v 0 r) * a 2) -
        (a 0 * v 1 r + a 1 * v 2 r + a 2 * v 3 r) = (1 - a 0 - a 1 - a 2) * v 0 r := by ring
    rw [hw0_eq, zero_mul] at hdiff
    linarith
  rw [hcomb]
  exact Finset.centerMass_mem_convexHull _
    (fun j _ => by match j with | 0 => exact ha0 | 1 => exact ha1 | 2 => exact ha2)
    (by simp [Fin.sum_univ_three]; linarith)
    (fun j _ => Set.mem_range_self j)

/-- **Initial localization** (eq. 16 of `report.tex`):
if `P_tet ⊆ K ⊆ S_tet`, `minEnclosingVol K = 72`, `h_K(v_i) = 3`, `3 ≤ L ≤ r`, and `r ≤ R_val`,
then `l_val < L_param K ≤ R_val` and `b_val < B_param K < B0_val`. -/
theorem initial_bounds {K : Set (Rd 3)} (hKcomp : IsCompact K) (hKconv : Convex ℝ K)
    (hPK : P_tet ⊆ K) (hmin : minEnclosingVol K = 72)
    (hsup_v : ∀ i : Fin 4, supportFun K (vertP i) = 3)
    (h3L : 3 ≤ L_param K) (hLr : L_param K ≤ (volume K).toReal / (8 / 3))
    (hrR : (volume K).toReal / (8 / 3) ≤ R_val) :
    l_val < L_param K ∧ L_param K ≤ R_val ∧ b_val < B_param K ∧ B_param K < B0_val := by
  have hLR : L_param K ≤ R_val := hLr.trans hrR
  have hLpos : 0 < L_param K := by linarith
  have hKne : K.Nonempty := ⟨0, hPK zero_mem_P_tet⟩
  -- Step 1: `b_val < B_param K` from `α = 1/13` star average bound!
  have hbB : b_val < B_param K := by
    have havg := star_avg_bound hKcomp hKne hsup_v (α := 1 / 13) (by norm_num) (by norm_num)
    have hHstar_i : ∀ i : Fin 4, Hstar_cubed ≤ (starH (1 / 13) K i) ^ 3 := fun i => by
      have ⟨_, _, _, _, hcube⟩ := starTet_props hKcomp hPK hmin (α := 1 / 13) (by norm_num) (by norm_num) i
      dsimp only [Hstar_cubed]; linarith
    have hHpos_i : ∀ i : Fin 4, 0 < starH (1 / 13) K i := fun i =>
      (starTet_props hKcomp hPK hmin (α := 1 / 13) (by norm_num) (by norm_num) i).2.2.1
    by_contra hBle; push Not at hBle
    have havg_le : (1 / 4 : ℝ) * ∑ i : Fin 4, starH (1 / 13) K i ≤ Hbar_fn b_val R_val := by
      have hfn : (1 - 2 * (1 / 13 : ℝ)) * B_param K + 3 - 9 * (1 / 13 : ℝ) +
          3 * (1 / 13 : ℝ) * L_param K = Hbar_fn (B_param K) (L_param K) := by
        dsimp [Hbar_fn]; ring
      rw [hfn] at havg
      have hmono : Hbar_fn (B_param K) (L_param K) ≤ Hbar_fn b_val R_val := by
        dsimp [Hbar_fn]; linarith
      exact havg.trans hmono
    -- Some `i` has `starH (1/13) K i ≤ Hbar_fn b_val R_val`, contradicting `Hbar_fn b_val R_val ^ 3 < Hstar_cubed`!
    have hex : ∃ i : Fin 4, starH (1 / 13) K i ≤ Hbar_fn b_val R_val := by
      by_contra hall; push Not at hall
      have hsum : 4 * Hbar_fn b_val R_val < ∑ i : Fin 4, starH (1 / 13) K i := by
        rw [Fin.sum_univ_four]; linarith [hall 0, hall 1, hall 2, hall 3]
      linarith
    obtain ⟨i, hi⟩ := hex
    have hpow : (starH (1 / 13) K i) ^ 3 ≤ (Hbar_fn b_val R_val) ^ 3 :=
      pow_le_pow_left₀ (hHpos_i i).le hi 3
    linarith [hHstar_i i, cert_Hstar_gt_Hbar_b_R]
  -- Helper: from `L_param K ∈ [3, X]` and `b₀ ≤ B_param K`, get the lower bound `F_{b₀}(X) ≤ r`!
  have hF_lower : ∀ (X b₀ E G : ℝ),
      3 < X → X < b₀ → b₀ < 6 → X ^ 4 < 108 → (X / 3) ^ 3 < 32 / 27 →
      L_param K ≤ X → b₀ ≤ B_param K →
      0 ≤ E → E < 1 / 6 → (X / 3) ^ 3 < C_fun E →
      0 < G + 2 / 3 - E → 4 < 9 * (1 + 3 * E) * (G + 2 / 3 - E) ^ 2 →
      X * ((1 / 3 + E - 2 * G) * b₀ - (3 * E - 2 * G) * X) < (volume K).toReal / (8 / 3) := by
    intro X b₀ E G h3X hXb hb6 hX4 hX32 hLX hb0B hE0 hE1 hCE hGpos hGsq
    -- Get `e` for `L_param K` and `e_X` for `X`!
    have hρL1 : 1 ≤ (L_param K / 3) ^ 3 := by
      have : 1 ≤ L_param K / 3 := by linarith
      exact one_le_pow₀ this
    have hρL32 : (L_param K / 3) ^ 3 < 32 / 27 :=
      (pow_le_pow_left₀ (by linarith) (div_le_div_of_nonneg_right hLX (by norm_num)) 3).trans_lt hX32
    obtain ⟨e, ⟨⟨he0, he1⟩, hCe⟩, _⟩ := exists_unique_e_of_rho hρL1 hρL32
    have hρX1 : 1 ≤ (X / 3) ^ 3 := one_le_pow₀ (by linarith)
    obtain ⟨e_X, ⟨⟨heX0, heX1⟩, hCeX⟩, _⟩ := exists_unique_e_of_rho hρX1 hX32
    have heeX : e ≤ e_X := by
      by_contra hgt; push Not at hgt
      have hCgt := C_fun_strictMonoOn ⟨heX0, heX1.le⟩ ⟨he0, he1.le⟩ hgt
      rw [hCe, hCeX] at hCgt
      have hpow : (L_param K / 3) ^ 3 ≤ (X / 3) ^ 3 :=
        pow_le_pow_left₀ (by linarith) (div_le_div_of_nonneg_right hLX (by norm_num)) 3
      linarith
    have heXE : e_X < E := by
      by_contra hge; push Not at hge
      rcases eq_or_lt_of_le hge with rfl | hlt
      · linarith
      · have := C_fun_strictMonoOn ⟨hE0, hE1.le⟩ ⟨heX0, heX1.le⟩ hlt
        linarith
    -- Apply `master_comparison` with `η = 2/3 - e`, `σ = 1/3 + e - gamma_fun e`!
    let η := 2 / 3 - e
    let σ := 1 / 3 + e - gamma_fun e
    have hc_nn : 0 ≤ 2 * σ - η := by
      have : 2 * σ - η = 3 * e - 2 * gamma_fun e := by dsimp [η, σ]; ring
      rw [this]; linarith [gamma_fun_le_self he0]
    have hlam_pos : 0 < η + 2 * σ - 1 := by
      have : η + 2 * σ - 1 = 1 / 3 + e - 2 * gamma_fun e := by dsimp [η, σ]; ring
      rw [this]; linarith [gamma_fun_le_self he0, he1]
    have hmaster := master_comparison hKcomp hKconv hPK hLpos (η := η) (σ := σ) hc_nn hlam_pos ?_
    · have hB_mono : L_param K * ((1 / 3 + e - 2 * gamma_fun e) * b₀ -
          (3 * e - 2 * gamma_fun e) * L_param K) ≤ (volume K).toReal / (8 / 3) := by
        have h1 : η + 2 * σ - 1 = 1 / 3 + e - 2 * gamma_fun e := by dsimp [η, σ]; ring
        have h2 : 2 * σ - η = 3 * e - 2 * gamma_fun e := by dsimp [η, σ]; ring
        rw [h1, h2] at hmaster
        have hpos_c : 0 < 1 / 3 + e - 2 * gamma_fun e := by linarith
        nlinarith [mul_pos hLpos hpos_c]
      have hL_eq : L_param K = 3 * (C_fun e) ^ (1 / 3 : ℝ) := by
        rw [hCe, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith : (0 : ℝ) ≤ L_param K / 3)]
        norm_num; ring
      have hanti := F_b0_antitone h3X hXb hb6 hX4 he0 heeX heX1 hCeX
      rw [← hL_eq] at hanti
      have hG_gt : gamma_fun e_X < G :=
        (gamma_fun_strictMonoOn ⟨heX0, heX1.le⟩ ⟨hE0, hE1.le⟩ heXE).trans
          (gamma_lt_of_sq_gt hE0 hGpos hGsq)
      -- Since `b₀ - 3X < 0` and `X - b₀ < 0`, replacing `e_X < E` and `γ(e_X) < G` strictly decreases the RHS!
      have hstrict : X * ((1 / 3 + E - 2 * G) * b₀ - (3 * E - 2 * G) * X) <
          X * ((1 / 3 + e_X - 2 * gamma_fun e_X) * b₀ - (3 * e_X - 2 * gamma_fun e_X) * X) := by
        have hdiff : ((1 / 3 + e_X - 2 * gamma_fun e_X) * b₀ - (3 * e_X - 2 * gamma_fun e_X) * X) -
            ((1 / 3 + E - 2 * G) * b₀ - (3 * E - 2 * G) * X) =
            (E - e_X) * (3 * X - b₀) + 2 * (G - gamma_fun e_X) * (b₀ - X) := by ring
        have hpos_d : 0 < (E - e_X) * (3 * X - b₀) + 2 * (G - gamma_fun e_X) * (b₀ - X) :=
          add_pos (mul_pos (sub_pos.mpr heXE) (by linarith))
            (mul_pos (mul_pos (by norm_num) (sub_pos.mpr hG_gt)) (sub_pos.mpr hXb))
        exact mul_lt_mul_of_pos_left (by linarith) (by linarith : 0 < X)
      linarith
    · -- Verify `hminor` via `directional_centroid_bound`!
      intro v u' c_off h hAI hv_hull h0 hw0 hw1 hmax hK_le
      have hKW : K ⊆ convexHull ℝ (Set.range v) := by
        rw [hv_hull]; intro x hx i; exact inner_le_supportFun hKcomp hx (-vertP i)
      have hCe' : C_fun e = (volume (convexHull ℝ (Set.range v))).toReal / minEnclosingVol K := by
        rw [hv_hull, oppTet_volume hLpos, hmin, hCe]; ring
      have hsupp0 : ∃ x ∈ K, x ∈ convexHull ℝ (Set.range fun j : Fin 3 => v j.succ) :=
        oppTet_facet_meets_K hKcomp hKne hLpos hv_hull hKW
      have hdir := directional_centroid_bound hAI hKW (by linarith) u' c_off h e h0 hw0 hw1 hmax
        hK_le hsupp0 he0 he1 hCe'
      have heq : η + σ * (((⟪u', v 1⟫ + c_off) + (⟪u', v 2⟫ + c_off) + (⟪u', v 3⟫ + c_off)) - 2) =
          ((⟪u', v 1⟫ + c_off) + (⟪u', v 2⟫ + c_off) + (⟪u', v 3⟫ + c_off)) / 3 -
          e * (3 - ((⟪u', v 1⟫ + c_off) + (⟪u', v 2⟫ + c_off) + (⟪u', v 3⟫ + c_off))) -
          gamma_fun e * (((⟪u', v 1⟫ + c_off) + (⟪u', v 2⟫ + c_off) + (⟪u', v 3⟫ + c_off)) - 2) := by
        dsimp only [η, σ]; ring
      linarith
  -- Step 2: `B_param K < B0_val` (first row of table)
  have hB_lt_B0 : B_param K < B0_val := by
    by_contra hge; push Not at hge
    have hlt := hF_lower R_val B0_val E_R G_R (by norm_num [R_val]) (by norm_num [R_val, B0_val])
      (by norm_num [B0_val]) (by norm_num [R_val]) (by norm_num [R_val])
      hLR hge (by norm_num [E_R]) (by norm_num [E_R]) cert_C_E_R cert_G_R_pos cert_G_R_sq
    linarith [cert_old_R, hrR]
  -- Step 3: `l_val < L_param K` (second row of table)
  have hl_lt_L : l_val < L_param K := by
    by_contra hle; push Not at hle
    have hlt := hF_lower l_val b_val E_l G_l (by norm_num [l_val]) (by norm_num [l_val, b_val])
      (by norm_num [b_val]) (by norm_num [l_val]) (by norm_num [l_val])
      hle hbB.le (by norm_num [E_l]) (by norm_num [E_l]) cert_C_E_l cert_G_l_pos cert_G_l_sq
    linarith [cert_old_l, hrR]
  exact ⟨hl_lt_L, hLR, hbB, hB_lt_B0⟩

end

end EnclosingTetrahedron
