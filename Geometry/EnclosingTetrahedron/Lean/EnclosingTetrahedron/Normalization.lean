import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.AffineSpace.Independent
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import EnclosingTetrahedron.MixedVolume

/-!
# Minimum Enclosing Tetrahedra, Lemma 2 (Facet Centroids), and Affine Normalization

This module formalizes Section 2 of `report.tex`:
- `IsTetrahedron`, `minEnclosingVol`, `volume_convexHull_fin4`, and `volume_slack_tetrahedron`.
- `exists_min_enclosing_tetrahedron`: every compact convex body `K ⊆ ℝ³` with nonempty interior
  admits a minimum-volume enclosing tetrahedron.
- `facet_centroids_mem_of_min` (**Lemma 2**): every facet centroid of a minimum enclosing
  tetrahedron belongs to `K`.
- `exists_normalized_body`: affine normalization to `P_tet ⊆ K' ⊆ S_tet` with
  `minEnclosingVol K' = 72`, `h_{K'}(v_i) = 3`, `3 ≤ L_param K' ≤ (volume K').toReal / (8/3)`,
  and the barycentric identities of equation (3).
-/

open MeasureTheory Filter Topology Set
open scoped RealInnerProductSpace Pointwise

namespace EnclosingTetrahedron

noncomputable section

/-! ### Tetrahedra and exact volume formulas -/

/-- A 3D tetrahedron is the convex hull of four affinely independent points in `ℝ³`. -/
def IsTetrahedron (T : Set (Rd 3)) : Prop :=
  ∃ v : Fin 4 → Rd 3, AffineIndependent ℝ v ∧ T = convexHull ℝ (Set.range v)

/-- The infimum of volumes of all tetrahedra enclosing `K`. -/
def minEnclosingVol (K : Set (Rd 3)) : ℝ :=
  sInf { vol : ℝ | ∃ T, IsTetrahedron T ∧ K ⊆ T ∧ vol = (volume T).toReal }

/-- The 3×3 matrix with columns `v 1 - v 0, v 2 - v 0, v 3 - v 0`. -/
def tetEdgeMatrix (v : Fin 4 → Rd 3) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => v j.succ i - v 0 i

/-- The linear map `Rd 3 →ₗ[ℝ] Rd 3` sending `e_j ↦ v (j + 1) - v 0`. -/
def tetEdgeMap (v : Fin 4 → Rd 3) : Rd 3 →ₗ[ℝ] Rd 3 :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm.toLinearMap.comp
    ((Matrix.toLin' (tetEdgeMatrix v)).comp (EuclideanSpace.equiv (Fin 3) ℝ).toLinearMap)

lemma linearMap_injective_of_det_ne_zero {f : Rd 3 →ₗ[ℝ] Rd 3} (hf : f.det ≠ 0) :
    Function.Injective f := by
  rw [← LinearMap.ker_eq_bot]
  by_contra h
  exact hf (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr h)

lemma eq_sum_single_fin3 (x : Rd 3) :
    x = ∑ j : Fin 3, x j • EuclideanSpace.single j (1 : ℝ) := by
  ext i
  simp [Fin.sum_univ_three, EuclideanSpace.single]
  match i with
  | 0 => simp
  | 1 => simp
  | 2 => simp

lemma tetEdgeMap_det (v : Fin 4 → Rd 3) :
    (tetEdgeMap v).det = (tetEdgeMatrix v).det := by
  let e3 : Rd 3 ≃ₗ[ℝ] (Fin 3 → ℝ) := (EuclideanSpace.equiv (Fin 3) ℝ).toLinearEquiv
  have hconj : (tetEdgeMap v).det = (Matrix.toLin' (tetEdgeMatrix v)).det := by
    simpa [tetEdgeMap, e3] using LinearMap.det_conj (Matrix.toLin' (tetEdgeMatrix v)) e3.symm
  rw [hconj, LinearMap.det_toLin']

lemma tetEdgeMap_apply (v : Fin 4 → Rd 3) (x : Rd 3) (i : Fin 3) :
    tetEdgeMap v x i = ∑ j : Fin 3, (v j.succ i - v 0 i) * x j := by
  change (Matrix.mulVec (tetEdgeMatrix v) x.ofLp) i = _
  simp [Matrix.mulVec, dotProduct, tetEdgeMatrix]

lemma tetEdgeMap_apply_single (v : Fin 4 → Rd 3) (j : Fin 3) :
    tetEdgeMap v (EuclideanSpace.single j (1 : ℝ)) = v j.succ - v 0 := by
  ext i
  rw [tetEdgeMap_apply]
  simp [EuclideanSpace.single, PiLp.single_apply]

lemma convexHull_fin4_eq_vadd_image (v : Fin 4 → Rd 3) :
    convexHull ℝ (Set.range v) = v 0 +ᵥ (tetEdgeMap v '' stdSimplex3) := by
  refine le_antisymm ?_ ?_
  · refine convexHull_min ?_ ?_
    · rintro _ ⟨k, rfl⟩
      fin_cases k
      · refine ⟨0, ⟨0, ⟨by simp, by simp, by simp, by simp⟩, map_zero _⟩, by simp⟩
      · refine ⟨v 1 - v 0, ⟨EuclideanSpace.single 0 (1 : ℝ),
          ⟨by simp, by simp, by simp, by simp⟩, tetEdgeMap_apply_single v 0⟩, by dsimp [vadd_eq_add]; abel⟩
      · refine ⟨v 2 - v 0, ⟨EuclideanSpace.single 1 (1 : ℝ),
          ⟨by simp, by simp, by simp, by simp⟩, tetEdgeMap_apply_single v 1⟩, by dsimp [vadd_eq_add]; abel⟩
      · refine ⟨v 3 - v 0, ⟨EuclideanSpace.single 2 (1 : ℝ),
          ⟨by simp, by simp, by simp, by simp⟩, tetEdgeMap_apply_single v 2⟩, by dsimp [vadd_eq_add]; abel⟩
    · have hconvS : Convex ℝ stdSimplex3 := by
        rintro x ⟨hx0, hx1, hx2, hxsum⟩ y ⟨hy0, hy1, hy2, hysum⟩ a b ha hb hab
        refine ⟨?_, ?_, ?_, ?_⟩ <;>
        · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          nlinarith
      exact (hconvS.linear_image (tetEdgeMap v)).vadd (v 0)
  · rintro _ ⟨_, ⟨a, ⟨ha0, ha1, ha2, hasum⟩, rfl⟩, rfl⟩
    let w : Fin 4 → ℝ := ![1 - a 0 - a 1 - a 2, a 0, a 1, a 2]
    have hw0 : ∀ i ∈ (Finset.univ : Finset (Fin 4)), 0 ≤ w i := by
      intro i _; fin_cases i <;> simp [w] <;> linarith
    have hw1 : ∑ i ∈ (Finset.univ : Finset (Fin 4)), w i = 1 := by
      simp [Fin.sum_univ_four, w]; ring
    have hcomb : Finset.univ.centerMass w v = v 0 +ᵥ tetEdgeMap v a := by
      rw [Finset.centerMass_eq_of_sum_1 _ _ hw1]
      ext i
      rw [vadd_eq_add, PiLp.add_apply, tetEdgeMap_apply, Fin.sum_univ_four, Fin.sum_univ_three]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, w,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
      have h3 : ![1 - a 0 - a 1 - a 2, a 0, a 1, a 2] 3 = a 2 := rfl
      have hs2 : Fin.succ (2 : Fin 3) = (3 : Fin 4) := rfl
      rw [h3, hs2]
      ring
    dsimp only
    rw [← hcomb]
    exact Finset.centerMass_mem_convexHull _ hw0 (by linarith) (fun i _ => Set.mem_range_self i)

/-- Exact volume of the convex hull of 4 points in `ℝ³`: `|det(v₁-v₀, v₂-v₀, v₃-v₀)| / 6`. -/
theorem volume_convexHull_fin4 (v : Fin 4 → Rd 3) :
    (volume (convexHull ℝ (Set.range v))).toReal = |(tetEdgeMatrix v).det| / 6 := by
  rw [convexHull_fin4_eq_vadd_image, measure_vadd, Measure.addHaar_image_linearMap, tetEdgeMap_det,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _), volume_stdSimplex3]
  ring

/-- Four points in `ℝ³` are affinely independent iff `det(tetEdgeMatrix v) ≠ 0`. -/
lemma affineIndependent_iff_tetEdgeMatrix_det_ne_zero (v : Fin 4 → Rd 3) :
    AffineIndependent ℝ v ↔ (tetEdgeMatrix v).det ≠ 0 := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ v (0 : Fin 4)]
  constructor
  · intro hli hdet
    have hmap_det : (tetEdgeMap v).det = 0 := by rw [tetEdgeMap_det, hdet]
    have hker : LinearMap.ker (tetEdgeMap v) ≠ ⊥ :=
      LinearMap.det_eq_zero_iff_ker_ne_bot.mp hmap_det
    obtain ⟨x, hxker, hxne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
    have hx_sum : ∑ j : Fin 3, x j • (v j.succ -ᵥ v 0) = 0 := by
      have h1 := eq_sum_single_fin3 x
      have h2 := LinearMap.mem_ker.mp hxker
      conv_lhs at h2 => rw [h1]
      rw [map_sum] at h2
      simp_rw [map_smul, tetEdgeMap_apply_single] at h2
      exact h2
    -- Rewrite in terms of `Fintype.linearCombination` on `{ i : Fin 4 // i ≠ 0 }`.
    let c : { i : Fin 4 // i ≠ 0 } → ℝ := fun i => x (i.1.pred i.2)
    have hc_sum : ∑ i : { i : Fin 4 // i ≠ 0 }, c i • (v i.1 -ᵥ v 0) = 0 := by
      have hbij : ∑ i : { i : Fin 4 // i ≠ 0 }, c i • (v i.1 -ᵥ v 0) =
          ∑ j : Fin 3, x j • (v j.succ -ᵥ v 0) := by
        refine Finset.sum_bij (fun i _ => i.1.pred i.2) (fun _ _ => Finset.mem_univ _)
          (fun a _ b _ h => Subtype.ext (by
            have := congrArg Fin.succ h; simpa using this))
          (fun j _ => ⟨⟨j.succ, Fin.succ_ne_zero j⟩, Finset.mem_univ _, by simp⟩)
          (fun i _ => by simp [c])
      rw [hbij, hx_sum]
    have hc0 := Fintype.linearIndependent_iff.mp hli c hc_sum
    apply hxne
    ext j
    have := hc0 ⟨j.succ, Fin.succ_ne_zero j⟩
    simpa [c] using this
  · intro hdet
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    let x : Rd 3 := WithLp.toLp 2 (fun j : Fin 3 => g ⟨j.succ, Fin.succ_ne_zero j⟩)
    have hxker : tetEdgeMap v x = 0 := by
      have h1 := eq_sum_single_fin3 x
      rw [h1, map_sum]
      simp_rw [map_smul, tetEdgeMap_apply_single]
      have hbij : ∑ j : Fin 3, x j • (v j.succ - v 0) =
          ∑ k : { k : Fin 4 // k ≠ 0 }, g k • (v k.1 -ᵥ v 0) := by
        refine Finset.sum_bij (fun j _ => ⟨j.succ, Fin.succ_ne_zero j⟩) (fun _ _ => Finset.mem_univ _)
          (fun a _ b _ h => Fin.succ_inj.mp (congrArg Subtype.val h))
          (fun k _ => ⟨k.1.pred k.2, Finset.mem_univ _, Subtype.ext (Fin.succ_pred k.1 k.2)⟩)
          (fun j _ => by simp [x, vsub_eq_sub])
      rw [hbij, hg]
    have hinj : Function.Injective (tetEdgeMap v) := by
      have hmap_det : (tetEdgeMap v).det ≠ 0 := by rwa [tetEdgeMap_det]
      exact linearMap_injective_of_det_ne_zero hmap_det
    have hx0 : x = 0 := hinj (by rw [hxker, map_zero])
    have hi := congrArg (fun z : Rd 3 => z (i.1.pred i.2)) hx0
    simpa [x, Fin.succ_pred] using hi

/-- **Slack-coordinate tetrahedron theorem:**
Given four normals `n : Fin 4 → Rd 3` summing to `0` such that the first three normals have
nonzero determinant `D₀ := |det(n₀, n₁, n₂)| > 0`, and offsets `h : Fin 4 → ℝ` with
`H := ∑ i, h i > 0`, the half-space intersection `T = { x | ∀ i, ⟪n i, x⟫ ≤ h i }` is a
tetrahedron (`IsTetrahedron T`) with volume `H ^ 3 / (6 * D₀)`. -/
theorem volume_slack_tetrahedron (n : Fin 4 → Rd 3) (h : Fin 4 → ℝ)
    (hsum_n : ∑ i : Fin 4, n i = 0)
    (hdet : (Matrix.of fun i j : Fin 3 => n i.castSucc j).det ≠ 0)
    (hH : 0 < ∑ i : Fin 4, h i) :
    let T : Set (Rd 3) := { x | ∀ i : Fin 4, ⟪n i, x⟫ ≤ h i }
    IsTetrahedron T ∧
      (volume T).toReal = (∑ i : Fin 4, h i) ^ 3 /
        (6 * |(Matrix.of fun i j : Fin 3 => n i.castSucc j).det|) := by
  intro T
  let H : ℝ := ∑ i : Fin 4, h i
  let N_mat : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => n i.castSucc j
  let e3 : Rd 3 ≃ₗ[ℝ] (Fin 3 → ℝ) := EuclideanSpace.equiv (Fin 3) ℝ
  let N : Rd 3 →ₗ[ℝ] Rd 3 := e3.symm.toLinearMap.comp ((Matrix.toLin' N_mat).comp e3.toLinearMap)
  have hN_det : N.det = N_mat.det := by
    have hconj : N.det = (Matrix.toLin' N_mat).det := by
      simpa [N] using LinearMap.det_conj (Matrix.toLin' N_mat) e3.symm
    rw [hconj, LinearMap.det_toLin']
  have hN_bij : Function.Bijective N := by
    have hinj : Function.Injective N := linearMap_injective_of_det_ne_zero (by rw [hN_det]; exact hdet)
    exact ⟨hinj, LinearMap.surjective_of_injective hinj⟩
  let N_equiv : Rd 3 ≃ₗ[ℝ] Rd 3 := LinearEquiv.ofBijective N hN_bij
  have hN_apply : ∀ (x : Rd 3) (i : Fin 3), (N x) i = ⟪n i.castSucc, x⟫ := by
    intro x i
    change (Matrix.mulVec N_mat x.ofLp) i = _
    simp only [Matrix.mulVec, dotProduct, N_mat, Matrix.of_apply, PiLp.inner_apply,
      RCLike.inner_apply, RCLike.conj_to_real]
    refine Finset.sum_congr rfl fun j _ => mul_comm _ _
  let hvec : Rd 3 := WithLp.toLp 2 (fun i : Fin 3 => h i.castSucc)
  -- The affine equivalence `φ x = hvec - N x` maps `T` bijectively onto `H • stdSimplex3`.
  have hn3 : n 3 = -(n 0 + n 1 + n 2) := by
    have := hsum_n
    rw [Fin.sum_univ_four] at this
    exact eq_neg_of_add_eq_zero_right (by simpa [add_assoc] using this)
  have hH_eq : H = h 0 + h 1 + h 2 + h 3 := by simp [H, Fin.sum_univ_four, add_assoc]
  have himg : (fun x => hvec - N x) '' T = H • stdSimplex3 := by
    ext s
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨H⁻¹ • (hvec - N x), ?_, smul_inv_smul₀ hH.ne' _⟩
      have hs0 : 0 ≤ h 0 - ⟪n 0, x⟫ := sub_nonneg.mpr (hx 0)
      have hs1 : 0 ≤ h 1 - ⟪n 1, x⟫ := sub_nonneg.mpr (hx 1)
      have hs2 : 0 ≤ h 2 - ⟪n 2, x⟫ := sub_nonneg.mpr (hx 2)
      have hs3 : (h 0 - ⟪n 0, x⟫) + (h 1 - ⟪n 1, x⟫) + (h 2 - ⟪n 2, x⟫) ≤ H := by
        have h3 := hx 3
        rw [hn3, inner_neg_left, inner_add_left, inner_add_left] at h3
        linarith
      refine ⟨?_, ?_, ?_, ?_⟩
      · change 0 ≤ H⁻¹ * (h 0 - (N x) 0); rw [hN_apply]; positivity
      · change 0 ≤ H⁻¹ * (h 1 - (N x) 1); rw [hN_apply]; positivity
      · change 0 ≤ H⁻¹ * (h 2 - (N x) 2); rw [hN_apply]; positivity
      · change H⁻¹ * (h 0 - (N x) 0) + H⁻¹ * (h 1 - (N x) 1) + H⁻¹ * (h 2 - (N x) 2) ≤ 1
        rw [hN_apply x 0, hN_apply x 1, hN_apply x 2]
        have hc0 : (0 : Fin 3).castSucc = (0 : Fin 4) := rfl
        have hc1 : (1 : Fin 3).castSucc = (1 : Fin 4) := rfl
        have hc2 : (2 : Fin 3).castSucc = (2 : Fin 4) := rfl
        rw [hc0, hc1, hc2]
        have : H⁻¹ * (h 0 - ⟪n 0, x⟫) + H⁻¹ * (h 1 - ⟪n 1, x⟫) + H⁻¹ * (h 2 - ⟪n 2, x⟫) =
            H⁻¹ * ((h 0 - ⟪n 0, x⟫) + (h 1 - ⟪n 1, x⟫) + (h 2 - ⟪n 2, x⟫)) := by ring
        rw [this, inv_mul_le_iff₀ hH]; linarith
    · rintro ⟨a, ⟨ha0, ha1, ha2, hasum⟩, rfl⟩
      let x := N_equiv.symm (hvec - H • a)
      have hNx : N x = hvec - H • a := N_equiv.apply_symm_apply (hvec - H • a)
      refine ⟨x, ?_, by dsimp only; rw [hNx]; abel⟩
      intro i
      have hc0 : (0 : Fin 3).castSucc = (0 : Fin 4) := rfl
      have hc1 : (1 : Fin 3).castSucc = (1 : Fin 4) := rfl
      have hc2 : (2 : Fin 3).castSucc = (2 : Fin 4) := rfl
      match i with
      | 0 =>
        have h0 := congrArg (fun z : Rd 3 => z 0) hNx
        rw [hN_apply x 0, hc0] at h0
        change ⟪n 0, x⟫ = h 0 - H * a 0 at h0; nlinarith
      | 1 =>
        have h1 := congrArg (fun z : Rd 3 => z 1) hNx
        rw [hN_apply x 1, hc1] at h1
        change ⟪n 1, x⟫ = h 1 - H * a 1 at h1; nlinarith
      | 2 =>
        have h2 := congrArg (fun z : Rd 3 => z 2) hNx
        rw [hN_apply x 2, hc2] at h2
        change ⟪n 2, x⟫ = h 2 - H * a 2 at h2; nlinarith
      | 3 =>
        have h0 := congrArg (fun z : Rd 3 => z 0) hNx
        have h1 := congrArg (fun z : Rd 3 => z 1) hNx
        have h2 := congrArg (fun z : Rd 3 => z 2) hNx
        rw [hN_apply x 0, hc0] at h0; rw [hN_apply x 1, hc1] at h1; rw [hN_apply x 2, hc2] at h2
        change ⟪n 0, x⟫ = h 0 - H * a 0 at h0
        change ⟪n 1, x⟫ = h 1 - H * a 1 at h1
        change ⟪n 2, x⟫ = h 2 - H * a 2 at h2
        rw [hn3, inner_neg_left, inner_add_left, inner_add_left]
        nlinarith
  -- From `(hvec - N ·) '' T = H • stdSimplex3`, deduce `T` is the affine image of `stdSimplex3`.
  let v : Fin 4 → Rd 3
    | 0 => N_equiv.symm hvec
    | 1 => N_equiv.symm (hvec - H • EuclideanSpace.single 0 (1 : ℝ))
    | 2 => N_equiv.symm (hvec - H • EuclideanSpace.single 1 (1 : ℝ))
    | 3 => N_equiv.symm (hvec - H • EuclideanSpace.single 2 (1 : ℝ))
  have hT_eq : T = convexHull ℝ (Set.range v) := by
    rw [convexHull_fin4_eq_vadd_image]
    have hmap : ∀ a : Rd 3, v 0 +ᵥ tetEdgeMap v a = N_equiv.symm (hvec - H • a) := by
      intro a
      have h1 := eq_sum_single_fin3 a
      conv_lhs => rw [h1]
      rw [map_sum]
      simp_rw [map_smul, tetEdgeMap_apply_single]
      apply N_equiv.injective
      rw [vadd_eq_add, map_add, map_sum, N_equiv.apply_symm_apply]
      simp_rw [map_smul, map_sub]
      have hv0 : N_equiv (v 0) = hvec := N_equiv.apply_symm_apply hvec
      have hvj : ∀ j : Fin 3, N_equiv (v j.succ) = hvec - H • EuclideanSpace.single j (1 : ℝ) := by
        intro j; match j with
        | 0 => exact N_equiv.apply_symm_apply _
        | 1 => exact N_equiv.apply_symm_apply _
        | 2 => exact N_equiv.apply_symm_apply _
      simp_rw [hv0, hvj, sub_sub_cancel_left, smul_neg, Finset.sum_neg_distrib, smul_smul]
      rw [sub_eq_add_neg]
      have hsum_eq : ∑ j : Fin 3, (a j * H) • EuclideanSpace.single j (1 : ℝ) = H • a := by
        have h2 := eq_sum_single_fin3 a
        conv_rhs => rw [h2]
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [smul_smul, mul_comm]
      rw [hsum_eq]
      simp [LinearEquiv.apply_symm_apply]
    ext x; constructor
    · intro hx
      have hmem : hvec - N x ∈ H • stdSimplex3 := himg ▸ ⟨x, hx, rfl⟩
      rcases hmem with ⟨a, ha, haEq⟩
      dsimp only at haEq
      refine ⟨tetEdgeMap v a, ⟨a, ha, rfl⟩, ?_⟩
      dsimp only
      rw [hmap a]
      apply N_equiv.injective
      rw [N_equiv.apply_symm_apply, haEq]
      change hvec - (hvec - N x) = N x; abel
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      dsimp only
      rw [hmap a]
      have hmem : H • a ∈ (fun x => hvec - N x) '' T := himg.symm ▸ ⟨a, ha, rfl⟩
      rcases hmem with ⟨y, hy, hyEq⟩
      have hxy : N_equiv.symm (hvec - H • a) = y := by
        apply N_equiv.injective
        rw [N_equiv.apply_symm_apply, ← hyEq]
        change hvec - (hvec - N y) = N y; abel
      rwa [hxy]
  -- Compute `volume T` via `(-N) '' T = (-hvec) +ᵥ (H • stdSimplex3)`.
  have hnegN_img : (-N) '' T = (-hvec) +ᵥ (H • stdSimplex3) := by
    rw [← himg]
    ext y; constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨hvec - N x, ⟨x, hx, rfl⟩, by change -hvec + (hvec - N x) = -N x; abel⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, by change -N x = -hvec + (hvec - N x); abel⟩
  have hvol_eq : (volume T).toReal = H ^ 3 / (6 * |N_mat.det|) := by
    have h1 := congrArg volume hnegN_img
    rw [Measure.addHaar_image_linearMap, measure_vadd, Measure.addHaar_smul,
      finrank_euclideanSpace_fin, abs_of_pos (pow_pos hH 3)] at h1
    have hdet_neg : (-N).det = -N.det := by
      have : (-N) = (-1 : ℝ) • N := by ext x; simp
      rw [this, LinearMap.det_smul, finrank_euclideanSpace_fin]
      norm_num
    rw [hdet_neg, abs_neg, hN_det] at h1
    have hto := congrArg ENNReal.toReal h1
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _),
      ENNReal.toReal_ofReal (pow_nonneg hH.le 3), volume_stdSimplex3] at hto
    have hDpos : 0 < |N_mat.det| := abs_pos.mpr hdet
    field_simp [hDpos.ne']
    linarith
  have hAI : AffineIndependent ℝ v := by
    rw [affineIndependent_iff_tetEdgeMatrix_det_ne_zero]
    intro h0
    have hv0 := volume_convexHull_fin4 v
    rw [← hT_eq, h0, abs_zero, zero_div] at hv0
    have hpos : 0 < H ^ 3 / (6 * |N_mat.det|) := div_pos (pow_pos hH 3) (by positivity [abs_pos.mpr hdet])
    linarith
  exact ⟨⟨v, hAI, hT_eq⟩, hvol_eq⟩

/-! ### Affine invariance and existence of a minimum enclosing tetrahedron -/

lemma isTetrahedron_image_affineEquiv (A : Rd 3 ≃ᵃ[ℝ] Rd 3) {T : Set (Rd 3)} (hT : IsTetrahedron T) :
    IsTetrahedron (A '' T) := by
  obtain ⟨v, hAI, rfl⟩ := hT
  refine ⟨A ∘ v, A.affineIndependent_iff.mpr hAI, ?_⟩
  rw [← AffineEquiv.coe_toAffineMap, AffineMap.image_convexHull, Set.range_comp]

lemma minEnclosingVol_image_affineEquiv (A : Rd 3 ≃ᵃ[ℝ] Rd 3) (K : Set (Rd 3)) :
    minEnclosingVol (A '' K) = |A.linear.toLinearMap.det| * minEnclosingVol K := by
  have hvolA : ∀ S : Set (Rd 3), (volume (A '' S)).toReal = |A.linear.toLinearMap.det| * (volume S).toReal := by
    intro S
    have heq : A '' S = A 0 +ᵥ (A.linear.toLinearMap '' S) := by
      ext y; constructor
      · rintro ⟨x, hx, rfl⟩
        refine ⟨A.linear x, ⟨x, hx, rfl⟩, ?_⟩
        have h := A.map_vadd 0 x
        simpa [vadd_eq_add, add_comm] using h.symm
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        refine ⟨x, hx, ?_⟩
        have h := A.map_vadd 0 x
        simpa [vadd_eq_add, add_comm] using h
    rw [heq, measure_vadd, Measure.addHaar_image_linearMap, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (abs_nonneg _)]
  have hset : { vol : ℝ | ∃ T, IsTetrahedron T ∧ A '' K ⊆ T ∧ vol = (volume T).toReal } =
      (fun r => |A.linear.toLinearMap.det| * r) ''
        { vol : ℝ | ∃ T, IsTetrahedron T ∧ K ⊆ T ∧ vol = (volume T).toReal } := by
    ext vol; constructor
    · rintro ⟨T, hT, hsub, rfl⟩
      refine ⟨(volume (A.symm '' T)).toReal, ⟨A.symm '' T, isTetrahedron_image_affineEquiv A.symm hT, ?_, rfl⟩, ?_⟩
      · intro x hx
        exact ⟨A x, hsub ⟨x, hx, rfl⟩, A.symm_apply_apply x⟩
      · dsimp only
        rw [← hvolA (A.symm '' T)]
        congr 2; ext y
        exact ⟨by rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; simpa using hz,
          fun hy => ⟨A.symm y, ⟨y, hy, rfl⟩, A.apply_symm_apply y⟩⟩
    · rintro ⟨r, ⟨T, hT, hsub, rfl⟩, rfl⟩
      exact ⟨A '' T, isTetrahedron_image_affineEquiv A hT, Set.image_mono hsub, (hvolA T).symm⟩
  simp only [minEnclosingVol, hset]
  change sInf (|A.linear.toLinearMap.det| • _) = _
  exact Real.sInf_smul_of_nonneg (abs_nonneg (A.linear.toLinearMap.det)) _

/-- Any tetrahedron containing `Metric.closedBall c a` (`a > 0`) and a point `x` has volume at
least `a² * ‖x - c‖ / 6`. -/
private lemma volume_ge_of_closedBall_and_mem' {T : Set (Rd 3)} (hTconv : Convex ℝ T)
    (hTfin : volume T ≠ ⊤) {c x : Rd 3} {a : ℝ} (ha : 0 < a)
    (hball : Metric.closedBall c a ⊆ T) (hx : x ∈ T) :
    a ^ 2 * ‖x - c‖ / 6 ≤ (volume T).toReal := by
  by_cases hxc : x = c
  · subst hxc; simp [ENNReal.toReal_nonneg]
  · have hpos : 0 < ‖x - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxc)
    let u : Rd 3 := (‖x - c‖)⁻¹ • (x - c)
    have hu : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
    let Q := (alignToE0 u hu).symm
    let w₁ : Rd 3 := Q (EuclideanSpace.single 1 (1 : ℝ))
    let w₂ : Rd 3 := Q (EuclideanSpace.single 2 (1 : ℝ))
    have hw1_norm : ‖w₁‖ = 1 := by simp [w₁, Q]
    have hw2_norm : ‖w₂‖ = 1 := by simp [w₂, Q]
    have hmem1 : c + a • w₁ ∈ T := hball (by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos ha, hw1_norm, mul_one])
    have hmem2 : c + a • w₂ ∈ T := hball (by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos ha, hw2_norm, mul_one])
    have hmemc : c ∈ T := hball (Metric.mem_closedBall_self ha.le)
    let v : Fin 4 → Rd 3 := ![c, x, c + a • w₁, c + a • w₂]
    have hsub : convexHull ℝ (Set.range v) ⊆ T := by
      refine convexHull_min ?_ hTconv
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact hmemc
      · exact hx
      · exact hmem1
      · exact hmem2
    let R := alignToE0 u hu
    have hR_img : R '' convexHull ℝ (Set.range v) = convexHull ℝ (Set.range (R ∘ v)) := by
      change R.toLinearMap '' convexHull ℝ (Set.range v) = _
      rw [LinearMap.image_convexHull, Set.range_comp]; rfl
    have hvol_eq : (volume (convexHull ℝ (Set.range v))).toReal =
        (volume (convexHull ℝ (Set.range (R ∘ v)))).toReal := by
      rw [← hR_img]
      have h1 : volume (R '' convexHull ℝ (Set.range v)) = volume (convexHull ℝ (Set.range v)) := by
        rw [← R.measurePreserving.measure_preimage_emb R.toHomeomorph.measurableEmbedding,
          Set.preimage_image_eq _ R.injective]
      rw [h1]
    have hdet_Rv : (tetEdgeMatrix (R ∘ v)).det = ‖x - c‖ * a ^ 2 := by
      have hRv1 : R (v 1) - R (v 0) = ‖x - c‖ • e0 2 := by
        rw [← map_sub]
        have hxsub : v 1 - v 0 = ‖x - c‖ • u := by
          change x - c = ‖x - c‖ • ((‖x - c‖)⁻¹ • (x - c))
          rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
        rw [hxsub, map_smul, alignToE0_apply_self hu]
      have hRv2 : R (v 2) - R (v 0) = a • EuclideanSpace.single 1 (1 : ℝ) := by
        rw [← map_sub]
        have : v 2 - v 0 = a • w₁ := by change (c + a • w₁) - c = a • w₁; abel
        rw [this, map_smul]; simp [w₁, Q, R]
      have hRv3 : R (v 3) - R (v 0) = a • EuclideanSpace.single 2 (1 : ℝ) := by
        rw [← map_sub]
        have : v 3 - v 0 = a • w₂ := by change (c + a • w₂) - c = a • w₂; abel
        rw [this, map_smul]; simp [w₂, Q, R]
      rw [Matrix.det_fin_three]
      simp only [tetEdgeMatrix, Matrix.of_apply, Function.comp_apply,
        Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
      have hs2 : Fin.succ (2 : Fin 3) = (3 : Fin 4) := rfl
      rw [hs2]
      have hsub_apply : ∀ (k : Fin 4) (r : Fin 3), (R (v k)) r - (R (v 0)) r = (R (v k) - R (v 0)) r :=
        fun _ _ => rfl
      simp_rw [hsub_apply, hRv1, hRv2, hRv3]
      simp [e0]
      ring
    have hvol_sub : (volume (convexHull ℝ (Set.range v))).toReal = a ^ 2 * ‖x - c‖ / 6 := by
      rw [hvol_eq, volume_convexHull_fin4, hdet_Rv, abs_of_pos (mul_pos hpos (pow_pos ha 2))]
      ring
    rw [← hvol_sub]
    exact ENNReal.toReal_mono hTfin (measure_mono hsub)

/-- Every compact convex body `K ⊆ ℝ³` with nonempty interior admits a minimum-volume enclosing
tetrahedron, and `0 < minEnclosingVol K`. -/
theorem exists_min_enclosing_tetrahedron {K : Set (Rd 3)}
    (hKcomp : IsCompact K) (hKint : (interior K).Nonempty) :
    ∃ T, IsTetrahedron T ∧ K ⊆ T ∧ (volume T).toReal = minEnclosingVol K ∧ 0 < minEnclosingVol K := by
  obtain ⟨c, hc⟩ := hKint
  obtain ⟨r₀, hr₀, hball_open⟩ := Metric.isOpen_iff.mp isOpen_interior c hc
  let a : ℝ := r₀ / 2
  have ha : 0 < a := half_pos hr₀
  have hball : Metric.closedBall c a ⊆ K :=
    (Metric.closedBall_subset_ball (by dsimp [a]; linarith)).trans (hball_open.trans interior_subset)
  -- First construct one enclosing tetrahedron `R₀ • P_tet ⊇ K`.
  obtain ⟨R_raw, hR_raw⟩ := hKcomp.isBounded.subset_closedBall (0 : Rd 3)
  let R₀ : ℝ := 2 * (max R_raw 0 + 1)
  have hR₀ : 0 < R₀ := by dsimp [R₀]; positivity
  have hK_sub_T0 : K ⊆ R₀ • P_tet := by
    intro x hx
    refine ⟨R₀⁻¹ • x, ?_, smul_inv_smul₀ hR₀.ne' x⟩
    intro i
    rw [inner_smul_right]
    have hxnorm : ‖x‖ ≤ R₀ / 2 :=
      (mem_closedBall_zero_iff.mp (hR_raw hx)).trans ((le_max_left R_raw 0).trans (by dsimp [R₀]; linarith))
    calc R₀⁻¹ * ⟪-vertP i, x⟫ ≤ R₀⁻¹ * (‖-vertP i‖ * ‖x‖) :=
          mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) (inv_nonneg.mpr hR₀.le)
      _ = R₀⁻¹ * (Real.sqrt 3 * ‖x‖) := by rw [norm_neg, vertP_norm]
      _ ≤ R₀⁻¹ * (2 * (R₀ / 2)) := by
          have hsq : Real.sqrt 3 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
          have : Real.sqrt 3 * ‖x‖ ≤ 2 * (R₀ / 2) := by nlinarith [norm_nonneg x]
          exact mul_le_mul_of_nonneg_left this (inv_nonneg.mpr hR₀.le)
      _ = 1 := by field_simp [hR₀.ne']
  have hP_AI : AffineIndependent ℝ vertP := by
    rw [affineIndependent_iff_tetEdgeMatrix_det_ne_zero]
    rw [Matrix.det_fin_three]
    simp [tetEdgeMatrix, vertP]
    norm_num
  have hT0 : IsTetrahedron (R₀ • P_tet) := by
    let Slin : Rd 3 ≃ₗ[ℝ] Rd 3 :=
      { toFun := fun x => R₀ • x
        invFun := fun x => R₀⁻¹ • x
        left_inv := fun x => inv_smul_smul₀ hR₀.ne' x
        right_inv := fun x => smul_inv_smul₀ hR₀.ne' x
        map_add' := fun x y => smul_add R₀ x y
        map_smul' := fun c x => by rw [smul_smul, mul_comm, ← smul_smul]; rfl }
    let S : Rd 3 ≃ᵃ[ℝ] Rd 3 := Slin.toAffineEquiv
    have h1 : S '' P_tet = R₀ • P_tet := by ext x; simp [S, Slin, Set.mem_smul_set]
    rw [← h1]
    exact isTetrahedron_image_affineEquiv S ⟨vertP, hP_AI, P_tet_eq_convexHull⟩
  let S_vol : Set ℝ := { vol : ℝ | ∃ T, IsTetrahedron T ∧ K ⊆ T ∧ vol = (volume T).toReal }
  have hSne : S_vol.Nonempty := ⟨(volume (R₀ • P_tet)).toReal, R₀ • P_tet, hT0, hK_sub_T0, rfl⟩
  have hSbdd : BddBelow S_vol := ⟨0, by rintro _ ⟨_, _, _, rfl⟩; exact ENNReal.toReal_nonneg⟩
  -- Pick a minimizing sequence of tetrahedra `T_n = conv(v_n)` with `vol(T_n) < m(K) + 1/(n+1)`.
  have hex_seq : ∀ n : ℕ, ∃ v : Fin 4 → Rd 3,
      AffineIndependent ℝ v ∧ K ⊆ convexHull ℝ (Set.range v) ∧
      (volume (convexHull ℝ (Set.range v))).toReal < minEnclosingVol K + 1 / ((n : ℝ) + 1) := by
    intro n
    have hlt : minEnclosingVol K < minEnclosingVol K + 1 / ((n : ℝ) + 1) := by
      linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
    obtain ⟨vol, ⟨T, ⟨v, hAI, rfl⟩, hKT, rfl⟩, hvol_lt⟩ := exists_lt_of_csInf_lt hSne hlt
    exact ⟨v, hAI, hKT, hvol_lt⟩
  choose vseq hAI_seq hK_seq hvol_seq using hex_seq
  -- Bound all vertices `vseq n k` uniformly in a compact ball `closedBall c M`.
  let M : ℝ := 6 * (minEnclosingVol K + 1) / a ^ 2
  have hv_bdd : ∀ n (k : Fin 4), vseq n k ∈ Metric.closedBall c M := by
    intro n k
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hfin : volume (convexHull ℝ (Set.range (vseq n))) ≠ ⊤ :=
      ((Set.finite_range (vseq n)).isCompact_convexHull (𝕜 := ℝ)).measure_lt_top.ne
    have hge := volume_ge_of_closedBall_and_mem' (convex_convexHull ℝ _) hfin ha
      (hball.trans (hK_seq n)) (subset_convexHull ℝ _ (Set.mem_range_self k))
    have hlt : (volume (convexHull ℝ (Set.range (vseq n)))).toReal ≤ minEnclosingVol K + 1 := by
      have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
      linarith [hvol_seq n]
    dsimp only [M]
    rw [le_div_iff₀ (pow_pos ha 2)]
    linarith
  have hcomp_prod : IsCompact (Set.pi Set.univ fun _ : Fin 4 => Metric.closedBall c M) :=
    isCompact_univ_pi fun _ => isCompact_closedBall c M
  obtain ⟨vstar, _, φ, hφ_mono, hφ_lim⟩ :=
    hcomp_prod.tendsto_subseq (fun n => fun k _ => hv_bdd n k)
  -- `K ⊆ convexHull ℝ (Set.range vstar)` by compactness of the 4-simplex of barycentric weights.
  have hK_sub_star : K ⊆ convexHull ℝ (Set.range vstar) := by
    intro x hx
    have hweights : ∀ n : ℕ, ∃ w : Fin 4 → ℝ,
        (∀ i, 0 ≤ w i) ∧ (∑ i : Fin 4, w i = 1) ∧ ∑ i : Fin 4, w i • vseq (φ n) i = x := by
      intro n
      have hmem := hK_seq (φ n) hx
      rw [convexHull_fin4_eq_vadd_image] at hmem
      rcases hmem with ⟨_, ⟨a, ⟨ha0, ha1, ha2, hasum⟩, rfl⟩, hxeq⟩
      refine ⟨![1 - a 0 - a 1 - a 2, a 0, a 1, a 2], ?_, ?_, ?_⟩
      · intro i; fin_cases i <;> simp <;> linarith
      · simp [Fin.sum_univ_four]; ring
      · rw [← hxeq]; ext j
        dsimp only
        rw [vadd_eq_add, PiLp.add_apply, tetEdgeMap_apply, Fin.sum_univ_four, Fin.sum_univ_three]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
          Matrix.tail_cons, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
        have h3 : ![1 - a 0 - a 1 - a 2, a 0, a 1, a 2] 3 = a 2 := rfl
        have hs2 : Fin.succ (2 : Fin 3) = (3 : Fin 4) := rfl
        rw [h3, hs2]
        ring
    choose wseq hw0 hw1 hwsum using hweights
    have hcomp_w : IsCompact (Set.pi Set.univ fun _ : Fin 4 => Set.Icc (0 : ℝ) 1) :=
      isCompact_univ_pi fun _ => isCompact_Icc
    obtain ⟨wstar, hwstar_mem, ψ, hψ_mono, hψ_lim⟩ :=
      hcomp_w.tendsto_subseq (fun n i _ => ⟨hw0 n i, by
        have h1 := hw1 n
        have hle : wseq n i ≤ ∑ j : Fin 4, wseq n j :=
          Finset.single_le_sum (fun j _ => hw0 n j) (Finset.mem_univ i)
        linarith⟩)
    have hwstar_sum : ∑ i : Fin 4, wstar i = 1 := by
      have hlim : Tendsto (fun n => ∑ i : Fin 4, wseq (ψ n) i) atTop (𝓝 (∑ i : Fin 4, wstar i)) :=
        tendsto_finsetSum _ fun i _ => (continuous_apply i).continuousAt.tendsto.comp hψ_lim
      exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun n => (hw1 (ψ n)).symm)
    have hx_eq : ∑ i : Fin 4, wstar i • vstar i = x := by
      have hlim : Tendsto (fun n => ∑ i : Fin 4, wseq (ψ n) i • vseq (φ (ψ n)) i) atTop
          (𝓝 (∑ i : Fin 4, wstar i • vstar i)) := by
        refine tendsto_finsetSum _ fun i _ => ?_
        have hwi := (continuous_apply i).continuousAt.tendsto.comp hψ_lim
        have hvi := (continuous_apply i).continuousAt.tendsto.comp (hφ_lim.comp hψ_mono.tendsto_atTop)
        exact hwi.smul hvi
      exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun n => (hwsum (ψ n)).symm)
    rw [← hx_eq, ← Finset.centerMass_eq_of_sum_1 Finset.univ vstar hwstar_sum]
    exact Finset.centerMass_mem_convexHull _ (fun i _ => (hwstar_mem i (Set.mem_univ i)).1)
      (by linarith) (fun i _ => Set.mem_range_self i)
  -- Continuity of `vol(conv(v)) = |det(tetEdgeMatrix v)| / 6` gives `vol(conv(vstar)) ≤ minEnclosingVol K`.
  have hvol_cont : Continuous (fun v : Fin 4 → Rd 3 => |(tetEdgeMatrix v).det| / 6) := by
    have hentry : ∀ (i j : Fin 3), Continuous (fun v : Fin 4 → Rd 3 => tetEdgeMatrix v i j) := by
      intro i j
      change Continuous (fun v : Fin 4 → Rd 3 => v j.succ i - v 0 i)
      exact ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).comp (continuous_apply j.succ)).sub
        ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).comp (continuous_apply (0 : Fin 4)))
    have hdet_cont : Continuous (fun v : Fin 4 → Rd 3 => (tetEdgeMatrix v).det) := by
      simp_rw [Matrix.det_fin_three]
      fun_prop (disch := intro _ _; exact hentry _ _)
    exact hdet_cont.abs.div_const 6
  have hvol_lim : Tendsto (fun n => (volume (convexHull ℝ (Set.range (vseq (φ n))))).toReal) atTop
      (𝓝 (volume (convexHull ℝ (Set.range vstar))).toReal) := by
    simp_rw [volume_convexHull_fin4]
    exact hvol_cont.continuousAt.tendsto.comp hφ_lim
  have hvol_le : (volume (convexHull ℝ (Set.range vstar))).toReal ≤ minEnclosingVol K := by
    have hupper : Tendsto (fun n => minEnclosingVol K + 1 / ((φ n : ℝ) + 1)) atTop (𝓝 (minEnclosingVol K)) := by
      have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using tendsto_const_nhds.add (h1.comp hφ_mono.tendsto_atTop)
    exact le_of_tendsto_of_tendsto hvol_lim hupper
      (Eventually.of_forall fun n => (hvol_seq (φ n)).le)
  -- Positivity: `Metric.ball c a ⊆ K ⊆ conv(vstar)` gives `0 < vol(conv(vstar))`, hence `AffineIndependent ℝ vstar`.
  have hvol_pos : 0 < (volume (convexHull ℝ (Set.range vstar))).toReal := by
    have hball_pos : 0 < volume (Metric.ball c a) := Metric.measure_ball_pos volume c ha
    have hsub_ball : Metric.ball c a ⊆ convexHull ℝ (Set.range vstar) :=
      Metric.ball_subset_closedBall.trans (hball.trans hK_sub_star)
    have hfin : volume (convexHull ℝ (Set.range vstar)) ≠ ⊤ :=
      ((Set.finite_range vstar).isCompact_convexHull (𝕜 := ℝ)).measure_lt_top.ne
    exact ENNReal.toReal_pos (hball_pos.trans_le (measure_mono hsub_ball)).ne' hfin
  have hAI_star : AffineIndependent ℝ vstar := by
    rw [affineIndependent_iff_tetEdgeMatrix_det_ne_zero]
    intro h0
    rw [volume_convexHull_fin4, h0, abs_zero, zero_div] at hvol_pos
    exact lt_irrefl 0 hvol_pos
  have hvol_ge : minEnclosingVol K ≤ (volume (convexHull ℝ (Set.range vstar))).toReal :=
    csInf_le hSbdd ⟨convexHull ℝ (Set.range vstar), ⟨vstar, hAI_star, rfl⟩, hK_sub_star, rfl⟩
  have hvol_eq : (volume (convexHull ℝ (Set.range vstar))).toReal = minEnclosingVol K :=
    le_antisymm hvol_le hvol_ge
  exact ⟨convexHull ℝ (Set.range vstar), ⟨vstar, hAI_star, rfl⟩, hK_sub_star, hvol_eq,
    hvol_eq ▸ hvol_pos⟩

/-! ### Lemma 2: Facet centroids of a minimum enclosing tetrahedron belong to `K` -/

/-- **Lemma 2 (Facet centroids):** Every facet centroid `(1/3) ∑_{j ≠ i} v j` of a minimum
enclosing tetrahedron `T = conv(v)` of a compact convex body `K` belongs to `K`. -/
theorem facet_centroids_mem_of_min {K : Set (Rd 3)} (hKcomp : IsCompact K) (hKconv : Convex ℝ K)
    {v : Fin 4 → Rd 3} (hAI : AffineIndependent ℝ v)
    (hsub : K ⊆ convexHull ℝ (Set.range v))
    (hmin : (volume (convexHull ℝ (Set.range v))).toReal = minEnclosingVol K)
    (i : Fin 4) :
    (1 / 3 : ℝ) • ∑ j ∈ Finset.univ.erase i, v j ∈ K := by
  by_contra hnot
  -- Separate the facet centroid `m_i` from the compact convex set `K` via Hahn–Banach.
  let m_i : Rd 3 := (1 / 3 : ℝ) • ∑ j ∈ Finset.univ.erase i, v j
  obtain ⟨f, s, hfs, hfK⟩ := geometric_hahn_banach_point_closed hKconv hKcomp.isClosed hnot
  -- Wait: `hfs : f m_i < s` and `hfK : ∀ x ∈ K, s < f x`!
  -- So `g x := s - f x` satisfies `g x < 0` on `K` and `g m_i > 0`!
  let g : Rd 3 → ℝ := fun x => s - f x
  have hgK : ∀ x ∈ K, g x ≤ 0 := fun x hx => by dsimp [g]; linarith [hfK x hx]
  have hgm : 0 < g m_i := by dsimp [g]; linarith
  let d : Fin 4 → ℝ := fun j => g (v j)
  have hsum_d : 0 < ∑ j ∈ Finset.univ.erase i, d j := by
    have h1 : g m_i = (1 / 3 : ℝ) * ∑ j ∈ Finset.univ.erase i, d j := by
      dsimp only [g, m_i, d]
      rw [map_smul, map_sum, smul_eq_mul, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      ring
    linarith
  -- Reorder vertices so that `v' 0 = v i` and `{v' 1, v' 2, v' 3} = {v j | j ≠ i}` via `Equiv.swap 0 i`.
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 i
  let v' : Fin 4 → Rd 3 := v ∘ σ
  have hAI' : AffineIndependent ℝ v' := hAI.comp_embedding σ.toEmbedding
  have hrange' : Set.range v' = Set.range v := by
    ext y; exact ⟨by rintro ⟨k, rfl⟩; exact ⟨σ k, rfl⟩,
      by rintro ⟨k, rfl⟩; exact ⟨σ.symm k, by simp [v']⟩⟩
  have hdet' : (tetEdgeMatrix v').det ≠ 0 := (affineIndependent_iff_tetEdgeMatrix_det_ne_zero v').mp hAI'
  let M := tetEdgeMap v'
  have hM_bij : Function.Bijective M := by
    have hinj : Function.Injective M := linearMap_injective_of_det_ne_zero (by rw [tetEdgeMap_det]; exact hdet')
    exact ⟨hinj, LinearMap.surjective_of_injective hinj⟩
  let M_eq : Rd 3 ≃ₗ[ℝ] Rd 3 := LinearEquiv.ofBijective M hM_bij
  -- In `u`-coordinates `x = v' 0 + M u`, `T = { u_0, u_1, u_2 ≥ 0, u_0 + u_1 + u_2 ≤ 1 }`,
  -- and `y_0 = 1 - u_0 - u_1 - u_2`, `y_1 = u_0`, `y_2 = u_1`, `y_3 = u_2`.
  let d' : Fin 4 → ℝ := d ∘ σ
  have hsum_d' : 0 < d' 1 + d' 2 + d' 3 := by
    have h1 : ∑ j ∈ Finset.univ.erase i, d j = d' 1 + d' 2 + d' 3 := by
      have htot : ∑ j : Fin 4, d j = ∑ k : Fin 4, d' k := (Equiv.sum_comp σ d).symm
      have hsplit1 := Finset.add_sum_erase Finset.univ d (Finset.mem_univ i)
      have hsplit2 : ∑ k : Fin 4, d' k = d' 0 + (d' 1 + d' 2 + d' 3) := by
        simp [Fin.sum_univ_four]; ring
      have hd0 : d' 0 = d i := by simp [d', σ]
      linarith
    linarith
  -- Choose `k > 0` small enough that `1 + k * d' j > 0` for all `j` and `∏_{j=1}^3 (1 + k * d' j) > 1`.
  have hk_ex : ∃ k : ℝ, 0 < k ∧ (∀ j : Fin 4, 0 < 1 + k * d' j) ∧
      1 < (1 + k * d' 1) * (1 + k * d' 2) * (1 + k * d' 3) := by
    let D : ℝ := |d' 0| + |d' 1| + |d' 2| + |d' 3| + 1
    have hD : 0 < D := by dsimp [D]; positivity
    let S1 : ℝ := d' 1 + d' 2 + d' 3
    let S2 : ℝ := d' 1 * d' 2 + d' 1 * d' 3 + d' 2 * d' 3
    let S3 : ℝ := d' 1 * d' 2 * d' 3
    let k : ℝ := min (1 / (2 * D)) (S1 / (2 * (|S2| + |S3| + 1)))
    have hk_pos : 0 < k := lt_min (by positivity) (div_pos hsum_d' (by positivity))
    have hk1 : k ≤ 1 / (2 * D) := min_le_left _ _
    have hk2 : k ≤ S1 / (2 * (|S2| + |S3| + 1)) := min_le_right _ _
    have hk_lt1 : k ≤ 1 := hk1.trans (div_le_one_of_le₀ (by dsimp [D]; linarith [abs_nonneg (d' 0), abs_nonneg (d' 1), abs_nonneg (d' 2), abs_nonneg (d' 3)]) (by positivity))
    refine ⟨k, hk_pos, ?_, ?_⟩
    · intro j
      have hdj : |d' j| ≤ D := by
        fin_cases j <;> dsimp [D] <;> linarith [abs_nonneg (d' 0), abs_nonneg (d' 1), abs_nonneg (d' 2), abs_nonneg (d' 3)]
      have hkd : k * |d' j| ≤ 1 / 2 := by
        calc k * |d' j| ≤ (1 / (2 * D)) * D := mul_le_mul hk1 hdj (abs_nonneg _) (by positivity)
          _ = 1 / 2 := by field_simp [hD.ne']
      linarith [(abs_le.mp (le_refl |d' j|)).1, neg_abs_le (d' j),
        show k * (-|d' j|) ≤ k * d' j from mul_le_mul_of_nonneg_left (neg_abs_le (d' j)) hk_pos.le]
    · have hexp : (1 + k * d' 1) * (1 + k * d' 2) * (1 + k * d' 3) - 1 =
          k * (S1 + k * S2 + k ^ 2 * S3) := by dsimp [S1, S2, S3]; ring
      have hinner : 0 < S1 + k * S2 + k ^ 2 * S3 := by
        have h2 : k * |S2| + k ^ 2 * |S3| ≤ k * (|S2| + |S3| + 1) := by
          have hk2_le : k ^ 2 ≤ k := by nlinarith
          nlinarith [abs_nonneg S2, abs_nonneg S3]
        have h3 : k * (|S2| + |S3| + 1) ≤ S1 / 2 := by
          have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (|S2| + |S3| + 1))).mp hk2
          linarith
        have hS2 : -|S2| ≤ S2 := neg_abs_le S2
        have hS3 : -|S3| ≤ S3 := neg_abs_le S3
        nlinarith [sq_nonneg k]
      nlinarith [mul_pos hk_pos hinner]
  obtain ⟨k, hk_pos, h1kd, hprod_gt1⟩ := hk_ex
  -- Define the scaled tetrahedron `T_k = conv(v_k)` where `v_k 0 = v' 0` and
  -- `v_k j = v' 0 + (1 + k * d' j)⁻¹ • (v' j - v' 0)` for `j = 1, 2, 3`!
  let vk : Fin 4 → Rd 3
    | 0 => v' 0
    | 1 => v' 0 + (1 + k * d' 1)⁻¹ • (v' 1 - v' 0)
    | 2 => v' 0 + (1 + k * d' 2)⁻¹ • (v' 2 - v' 0)
    | 3 => v' 0 + (1 + k * d' 3)⁻¹ • (v' 3 - v' 0)
  have hK_sub_Tk : K ⊆ convexHull ℝ (Set.range vk) := by
    intro x hx
    have hxT : x ∈ convexHull ℝ (Set.range v') := by rw [hrange']; exact hsub hx
    rw [convexHull_fin4_eq_vadd_image] at hxT ⊢
    rcases hxT with ⟨_, ⟨a, ⟨ha0, ha1, ha2, hasum⟩, rfl⟩, rfl⟩
    -- Compute `g (v' 0 + M a) = (1 - a 0 - a 1 - a 2) * d' 0 + a 0 * d' 1 + a 1 * d' 2 + a 2 * d' 3 ≤ 0`.
    have hgx : (1 - a 0 - a 1 - a 2) * d' 0 + a 0 * d' 1 + a 1 * d' 2 + a 2 * d' 3 ≤ 0 := by
      have hcomb : v' 0 +ᵥ M a = (1 - a 0 - a 1 - a 2) • v' 0 + a 0 • v' 1 + a 1 • v' 2 + a 2 • v' 3 := by
        ext r
        rw [vadd_eq_add, PiLp.add_apply, tetEdgeMap_apply, Fin.sum_univ_three]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
        have hs2 : Fin.succ (2 : Fin 3) = (3 : Fin 4) := rfl
        rw [hs2]
        ring
      have hge := hgK (v' 0 +ᵥ M a) hx
      rw [hcomb] at hge
      dsimp only [g, d', d, v', Function.comp_apply] at hge ⊢
      simp only [map_add, map_smul, smul_eq_mul] at hge
      linarith
    -- In `vk`-coordinates, `a' = ((1 + k d' 1) a 0, (1 + k d' 2) a 1, (1 + k d' 3) a 2) ∈ stdSimplex3`!
    let a' : Rd 3 := !₂[(1 + k * d' 1) * a 0, (1 + k * d' 2) * a 1, (1 + k * d' 3) * a 2]
    refine ⟨tetEdgeMap vk a', ⟨a', ?_, rfl⟩, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_⟩
      · exact mul_nonneg (h1kd 1).le ha0
      · exact mul_nonneg (h1kd 2).le ha1
      · exact mul_nonneg (h1kd 3).le ha2
      · change (1 + k * d' 1) * a 0 + (1 + k * d' 2) * a 1 + (1 + k * d' 3) * a 2 ≤ 1
        have h1 : (1 - a 0 - a 1 - a 2) * (1 + k * d' 0) ≥ 0 := mul_nonneg (by linarith) (h1kd 0).le
        nlinarith
    · ext r
      dsimp only
      rw [vadd_eq_add, vadd_eq_add, PiLp.add_apply, PiLp.add_apply, tetEdgeMap_apply, tetEdgeMap_apply,
        Fin.sum_univ_three, Fin.sum_univ_three]
      simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
      have hs2 : Fin.succ (2 : Fin 3) = (3 : Fin 4) := rfl
      rw [hs2]
      simp only [vk, a', PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, add_sub_cancel_left,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons]
      have h1 : (1 + k * d' 1)⁻¹ * (v' 1 r - v' 0 r) * ((1 + k * d' 1) * a 0) = (v' 1 r - v' 0 r) * a 0 := by
        field_simp [(h1kd 1).ne']
      have h2 : (1 + k * d' 2)⁻¹ * (v' 2 r - v' 0 r) * ((1 + k * d' 2) * a 1) = (v' 2 r - v' 0 r) * a 1 := by
        field_simp [(h1kd 2).ne']
      have h3 : (1 + k * d' 3)⁻¹ * (v' 3 r - v' 0 r) * ((1 + k * d' 3) * a 2) = (v' 3 r - v' 0 r) * a 2 := by
        field_simp [(h1kd 3).ne']
      linarith
  -- Compute `det(tetEdgeMatrix vk) = det(tetEdgeMatrix v') / ∏_{j=1}^3 (1 + k * d' j)`.
  have hdet_vk : (tetEdgeMatrix vk).det =
      ((1 + k * d' 1) * (1 + k * d' 2) * (1 + k * d' 3))⁻¹ * (tetEdgeMatrix v').det := by
    rw [Matrix.det_fin_three, Matrix.det_fin_three]
    simp only [tetEdgeMatrix, Matrix.of_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
    have hs2 : Fin.succ (2 : Fin 3) = (3 : Fin 4) := rfl
    rw [hs2]
    simp only [vk, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, add_sub_cancel_left]
    field_simp [(h1kd 1).ne', (h1kd 2).ne', (h1kd 3).ne']
  have hAI_vk : AffineIndependent ℝ vk := by
    rw [affineIndependent_iff_tetEdgeMatrix_det_ne_zero, hdet_vk]
    exact mul_ne_zero (inv_ne_zero (by positivity)) hdet'
  have hvol_vk : (volume (convexHull ℝ (Set.range vk))).toReal <
      (volume (convexHull ℝ (Set.range v))).toReal := by
    rw [← hrange', volume_convexHull_fin4, volume_convexHull_fin4, hdet_vk, abs_mul,
      abs_of_pos (inv_pos.mpr (by positivity))]
    have hdet_pos : 0 < |(tetEdgeMatrix v').det| := abs_pos.mpr hdet'
    have hinv_lt1 : ((1 + k * d' 1) * (1 + k * d' 2) * (1 + k * d' 3))⁻¹ < 1 :=
      (inv_lt_one_iff₀.mpr (Or.inr hprod_gt1))
    nlinarith
  have hSbdd : BddBelow { vol : ℝ | ∃ T, IsTetrahedron T ∧ K ⊆ T ∧ vol = (volume T).toReal } :=
    ⟨0, by rintro _ ⟨_, _, _, rfl⟩; exact ENNReal.toReal_nonneg⟩
  have hge := csInf_le hSbdd ⟨convexHull ℝ (Set.range vk), ⟨vk, hAI_vk, rfl⟩, hK_sub_Tk, rfl⟩
  change minEnclosingVol K ≤ (volume (convexHull ℝ (Set.range vk))).toReal at hge
  linarith

/-! ### Affine normalization (`P_tet ⊆ K' ⊆ S_tet`) and barycentric identities (eq. 3) -/

/-- `volume S_tet = 72`. -/
theorem volume_S_tet : (volume S_tet).toReal = 72 := by
  simp only [S_tet, Measure.addHaar_smul, finrank_euclideanSpace_fin]
  norm_num [ENNReal.toReal_mul, volume_P_tet]

/-- `S_tet = { x | ∀ i, ⟪vertP i, x⟫ ≤ 3 }`. -/
lemma S_tet_eq_setOf : S_tet = { x : Rd 3 | ∀ i : Fin 4, ⟪vertP i, x⟫ ≤ 3 } := by
  ext x; constructor
  · rintro ⟨p, hp, rfl⟩ i
    have hpi := hp i
    rw [inner_neg_left] at hpi
    rw [inner_smul_right]; linarith
  · intro hx
    refine ⟨(-3 : ℝ)⁻¹ • x, ?_, smul_inv_smul₀ (by norm_num) x⟩
    intro i
    rw [inner_neg_left, inner_smul_right]
    have := hx i; linarith

/-- Barycentric coordinates of `P_tet`: `z_i(x) = (1 + ⟪vertP i, x⟫) / 4`. -/
def baryP (i : Fin 4) (x : Rd 3) : ℝ := (1 + ⟪vertP i, x⟫) / 4

lemma sum_baryP (x : Rd 3) : ∑ i : Fin 4, baryP i x = 1 := by
  simp only [baryP, ← Finset.sum_div, Finset.sum_add_distrib, ← sum_inner, sum_vertP,
    inner_zero_left, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  norm_num

lemma baryP_le_one_of_mem_S_tet {x : Rd 3} (hx : x ∈ S_tet) (i : Fin 4) : baryP i x ≤ 1 := by
  rw [S_tet_eq_setOf] at hx
  dsimp [baryP]; linarith [hx i]

/-- `a_i(K) = -min_{x ∈ K} z_i(x) = (supportFun K (-vertP i) - 1) / 4`. -/
def aParam (K : Set (Rd 3)) (i : Fin 4) : ℝ :=
  (supportFun K (-vertP i) - 1) / 4

/-- `b_{ij}(K) = -min_{x ∈ K} (z_i(x) + z_j(x)) = (supportFun K (-(vertP i + vertP j)) - 2) / 4`. -/
def bParam (K : Set (Rd 3)) (i j : Fin 4) : ℝ :=
  (supportFun K (-(vertP i + vertP j)) - 2) / 4

lemma L_param_eq_one_add_sum_aParam (K : Set (Rd 3)) :
    L_param K = 1 + ∑ i : Fin 4, aParam K i := by
  simp only [L_param, aParam, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin]
  ring

lemma B_param_eq_three_add_sum_bParam {K : Set (Rd 3)} (hKcomp : IsCompact K) (hKne : K.Nonempty) :
    B_param K = 3 + (bParam K 0 1 + bParam K 0 2 + bParam K 0 3 +
      bParam K 1 2 + bParam K 1 3 + bParam K 2 3) := by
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
  simp only [B_param, bParam, Fin.sum_univ_three, h01, h02, h03, h12, h13, h23,
    supportFun_smul_dir hKcomp hKne (by norm_num : (0 : ℝ) ≤ 2)]
  ring

/-- **Affine normalization theorem:** Given any compact convex body `K ⊆ ℝ³` with nonempty interior,
there exists an affinely equivalent compact convex body `K'` such that:
1. `P_tet ⊆ K' ⊆ S_tet`,
2. `minEnclosingVol K' = 72`,
3. `minEnclosingVol K / (volume K).toReal = 27 / ((volume K').toReal / (8 / 3))`,
4. `∀ i, supportFun K' (vertP i) = 3`,
5. `3 ≤ L_param K' ∧ L_param K' ≤ (volume K').toReal / (8 / 3)`. -/
theorem exists_normalized_body {K : Set (Rd 3)}
    (hKcomp : IsCompact K) (hKconv : Convex ℝ K) (hKint : (interior K).Nonempty) :
    ∃ K' : Set (Rd 3),
      IsCompact K' ∧ Convex ℝ K' ∧ P_tet ⊆ K' ∧ K' ⊆ S_tet ∧
      minEnclosingVol K' = 72 ∧
      minEnclosingVol K / (volume K).toReal = 27 / ((volume K').toReal / (8 / 3)) ∧
      (∀ i : Fin 4, supportFun K' (vertP i) = 3) ∧
      3 ≤ L_param K' ∧ L_param K' ≤ (volume K').toReal / (8 / 3) := by
  obtain ⟨T, ⟨v, hAI, rfl⟩, hKT, hmin, hmin_pos⟩ := exists_min_enclosing_tetrahedron hKcomp hKint
  -- Build the invertible affine equivalence `A : Rd 3 ≃ᵃ[ℝ] Rd 3` sending `v i ↦ (-3) • vertP i`.
  let w : Fin 4 → Rd 3 := fun i => (-3 : ℝ) • vertP i
  have hM1_det : (tetEdgeMatrix v).det ≠ 0 := (affineIndependent_iff_tetEdgeMatrix_det_ne_zero v).mp hAI
  have hM2_det : (tetEdgeMatrix w).det ≠ 0 := by
    rw [Matrix.det_fin_three]; simp [tetEdgeMatrix, w, vertP]
  have hM1_bij : Function.Bijective (tetEdgeMap v) := by
    have hinj := linearMap_injective_of_det_ne_zero (by rw [tetEdgeMap_det]; exact hM1_det)
    exact ⟨hinj, LinearMap.surjective_of_injective hinj⟩
  have hM2_bij : Function.Bijective (tetEdgeMap w) := by
    have hinj := linearMap_injective_of_det_ne_zero (by rw [tetEdgeMap_det]; exact hM2_det)
    exact ⟨hinj, LinearMap.surjective_of_injective hinj⟩
  let L_eq : Rd 3 ≃ₗ[ℝ] Rd 3 :=
    (LinearEquiv.ofBijective (tetEdgeMap v) hM1_bij).symm.trans
      (LinearEquiv.ofBijective (tetEdgeMap w) hM2_bij)
  let A : Rd 3 ≃ᵃ[ℝ] Rd 3 :=
    { toFun := fun x => w 0 + L_eq (x - v 0)
      invFun := fun y => v 0 + L_eq.symm (y - w 0)
      left_inv := fun x => by simp
      right_inv := fun y => by simp
      linear := L_eq
      map_vadd' := fun p u => by
        change w 0 + L_eq ((u + p) - v 0) = L_eq u + (w 0 + L_eq (p - v 0))
        have : (u + p) - v 0 = u + (p - v 0) := by abel
        rw [this, map_add]; abel }
  have hAv : ∀ i : Fin 4, A (v i) = w i := by
    intro i
    match i with
    | 0 => simp [A]
    | 1 =>
      change w 0 + (LinearEquiv.ofBijective (tetEdgeMap w) hM2_bij)
        ((LinearEquiv.ofBijective (tetEdgeMap v) hM1_bij).symm (v 1 - v 0)) = w 1
      have h1 : (LinearEquiv.ofBijective (tetEdgeMap v) hM1_bij).symm (v 1 - v 0) =
          EuclideanSpace.single 0 (1 : ℝ) := by
        apply (LinearEquiv.ofBijective (tetEdgeMap v) hM1_bij).injective
        simp [tetEdgeMap_apply_single]
      rw [h1]; simp [tetEdgeMap_apply_single]
    | 2 =>
      change w 0 + (LinearEquiv.ofBijective (tetEdgeMap w) hM2_bij)
        ((LinearEquiv.ofBijective (tetEdgeMap v) hM1_bij).symm (v 2 - v 0)) = w 2
      have h1 : (LinearEquiv.ofBijective (tetEdgeMap v) hM1_bij).symm (v 2 - v 0) =
          EuclideanSpace.single 1 (1 : ℝ) := by
        apply (LinearEquiv.ofBijective (tetEdgeMap v) hM1_bij).injective
        simp [tetEdgeMap_apply_single]
      rw [h1]; simp [tetEdgeMap_apply_single]
    | 3 =>
      change w 0 + (LinearEquiv.ofBijective (tetEdgeMap w) hM2_bij)
        ((LinearEquiv.ofBijective (tetEdgeMap v) hM1_bij).symm (v 3 - v 0)) = w 3
      have h1 : (LinearEquiv.ofBijective (tetEdgeMap v) hM1_bij).symm (v 3 - v 0) =
          EuclideanSpace.single 2 (1 : ℝ) := by
        apply (LinearEquiv.ofBijective (tetEdgeMap v) hM1_bij).injective
        simp [tetEdgeMap_apply_single]
      rw [h1]; simp [tetEdgeMap_apply_single]
  let K' : Set (Rd 3) := A '' K
  have hA_cont : Continuous A := by
    have : (A : Rd 3 → Rd 3) = fun x => w 0 + L_eq (x - v 0) := rfl
    rw [this]
    exact continuous_const.add (L_eq.toContinuousLinearEquiv.continuous.comp (continuous_id.sub continuous_const))
  have hK'comp : IsCompact K' := hKcomp.image hA_cont
  have hK'conv : Convex ℝ K' := hKconv.affine_image A.toAffineMap
  have hAT : A '' convexHull ℝ (Set.range v) = S_tet := by
    rw [← AffineEquiv.coe_toAffineMap, AffineMap.image_convexHull, ← Set.range_comp]
    have hr : Set.range (A.toAffineMap ∘ v) = Set.range w := congrArg Set.range (funext hAv)
    rw [hr, S_tet, P_tet_eq_convexHull]
    have hsmul : ((-3 : ℝ) • (LinearMap.id : Rd 3 →ₗ[ℝ] Rd 3)) '' convexHull ℝ (Set.range vertP) =
        (-3 : ℝ) • convexHull ℝ (Set.range vertP) := by
      ext x; simp only [Set.mem_image, Set.mem_smul_set, LinearMap.smul_apply, LinearMap.id_apply]
    rw [← hsmul, LinearMap.image_convexHull, ← Set.range_comp]
    rfl
  have hK'S : K' ⊆ S_tet := hAT ▸ Set.image_mono hKT
  have hPK' : P_tet ⊆ K' := by
    rw [P_tet_eq_convexHull]
    refine convexHull_min ?_ hK'conv
    rintro _ ⟨i, rfl⟩
    have hm := facet_centroids_mem_of_min hKcomp hKconv hAI hKT hmin i
    refine ⟨(1 / 3 : ℝ) • ∑ j ∈ Finset.univ.erase i, v j, hm, ?_⟩
    -- Compute `A ((1/3) ∑_{j ≠ i} v j) = (1/3) ∑_{j ≠ i} (-3 • vertP j) = vertP i`.
    have hA_cent : A ((1 / 3 : ℝ) • ∑ j ∈ Finset.univ.erase i, v j) =
        (1 / 3 : ℝ) • ∑ j ∈ Finset.univ.erase i, A (v j) := by
      change w 0 + L_eq (((1 / 3 : ℝ) • ∑ j ∈ Finset.univ.erase i, v j) - v 0) =
        (1 / 3 : ℝ) • ∑ j ∈ Finset.univ.erase i, (w 0 + L_eq (v j - v 0))
      have hcard : (Finset.univ.erase i).card = 3 := by
        simp [Finset.card_erase_of_mem (Finset.mem_univ i)]
      have hsub_sum : ((1 / 3 : ℝ) • ∑ j ∈ Finset.univ.erase i, v j) - v 0 =
          (1 / 3 : ℝ) • ∑ j ∈ Finset.univ.erase i, (v j - v 0) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, hcard, smul_sub, ← Nat.cast_smul_eq_nsmul ℝ,
          smul_smul]
        norm_num
      rw [hsub_sum, map_smul, map_sum, Finset.sum_add_distrib, Finset.sum_const, hcard,
        smul_add, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
      norm_num
    rw [hA_cent]
    simp_rw [hAv, w, Finset.smul_sum, smul_smul]
    norm_num
    exact sum_vertP
  have hdetA_pos : 0 < |A.linear.toLinearMap.det| := by
    have hne : A.linear.toLinearMap.det ≠ 0 := by
      rw [← LinearEquiv.coe_det]
      exact A.linear.det.ne_zero
    exact abs_pos.mpr hne
  have hA_eq : ∀ x : Rd 3, A x = A 0 + A.linear x := fun x => by
    change w 0 + L_eq (x - v 0) = (w 0 + L_eq (0 - v 0)) + L_eq x
    rw [sub_eq_add_neg, zero_sub, map_add, map_neg]
    abel
  have hvolK' : (volume K').toReal = |A.linear.toLinearMap.det| * (volume K).toReal := by
    have heq : K' = A 0 +ᵥ (A.linear.toLinearMap '' K) := by
      ext y; constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨A.linear x, ⟨x, hx, rfl⟩, (hA_eq x).symm⟩
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨x, hx, hA_eq x⟩
    rw [heq, measure_vadd, Measure.addHaar_image_linearMap, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (abs_nonneg _)]
  have hminK' : minEnclosingVol K' = 72 := by
    rw [minEnclosingVol_image_affineEquiv, ← hmin]
    have heq : S_tet = A 0 +ᵥ (A.linear.toLinearMap '' convexHull ℝ (Set.range v)) := by
      rw [← hAT]
      ext y; constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨A.linear x, ⟨x, hx, rfl⟩, (hA_eq x).symm⟩
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨x, hx, hA_eq x⟩
    have h1 := congrArg (fun S => (volume S).toReal) heq
    rw [volume_S_tet, measure_vadd, Measure.addHaar_image_linearMap, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (abs_nonneg _)] at h1
    exact h1.symm
  have hratio : minEnclosingVol K / (volume K).toReal = 27 / ((volume K').toReal / (8 / 3)) := by
    have h1 : minEnclosingVol K' = |A.linear.toLinearMap.det| * minEnclosingVol K :=
      minEnclosingVol_image_affineEquiv A K
    rw [hminK'] at h1
    rw [hvolK']
    have hKvol_pos : 0 < (volume K).toReal := by
      obtain ⟨c, hc⟩ := hKint
      obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp isOpen_interior c hc
      exact ENNReal.toReal_pos
        ((Metric.measure_ball_pos volume c hr).trans_le (measure_mono (hb.trans interior_subset))).ne'
        hKcomp.measure_lt_top.ne
    field_simp [hdetA_pos.ne', hKvol_pos.ne']
    linarith
  have hsup_v : ∀ i : Fin 4, supportFun K' (vertP i) = 3 := by
    intro i
    refine le_antisymm ?_ ?_
    · rw [supportFun_le_iff hK'comp ⟨0, hPK' zero_mem_P_tet⟩]
      intro x hx; exact (S_tet_eq_setOf ▸ hK'S hx) i
    · have := inner_le_supportFun hK'comp (hPK' (vertP_mem_P_tet i)) (vertP i)
      rwa [vertP_inner_self] at this
  -- `3 ≤ L_param K'`: apply `volume_slack_tetrahedron` to the opposite supporting tetrahedron.
  have h3_le_L : 3 ≤ L_param K' := by
    let n_opp : Fin 4 → Rd 3 := fun i => -vertP i
    let h_opp : Fin 4 → ℝ := fun i => supportFun K' (-vertP i)
    have hsum_n : ∑ i : Fin 4, n_opp i = 0 := by
      simp [n_opp, Finset.sum_neg_distrib, sum_vertP]
    have hdet_n : (Matrix.of fun i j : Fin 3 => n_opp i.castSucc j).det = -4 := by
      rw [Matrix.det_fin_three]; simp [n_opp, vertP]; norm_num
    have hH_pos : 0 < ∑ i : Fin 4, h_opp i := by
      have h1 : ∀ i : Fin 4, (1 : ℝ) ≤ h_opp i := fun i => by
        have hP := P_tet_supportFun_neg_vertP i
        have hle := supportFun_mono hK'comp ⟨0, zero_mem_P_tet⟩ hPK' (-vertP i)
        linarith
      calc (0 : ℝ) < 4 := by norm_num
        _ = ∑ _i : Fin 4, (1 : ℝ) := by simp
        _ ≤ ∑ i : Fin 4, h_opp i := Finset.sum_le_sum fun i _ => h1 i
    obtain ⟨hT_opp, hvol_opp⟩ := volume_slack_tetrahedron n_opp h_opp hsum_n
      (by rw [hdet_n]; norm_num) hH_pos
    have hK'_sub_opp : K' ⊆ { x | ∀ i : Fin 4, ⟪n_opp i, x⟫ ≤ h_opp i } :=
      fun x hx i => inner_le_supportFun hK'comp hx (-vertP i)
    have hSbdd : BddBelow { vol : ℝ | ∃ T, IsTetrahedron T ∧ K' ⊆ T ∧ vol = (volume T).toReal } :=
      ⟨0, by rintro _ ⟨_, _, _, rfl⟩; exact ENNReal.toReal_nonneg⟩
    have hge : 72 ≤ (volume { x | ∀ i : Fin 4, ⟪n_opp i, x⟫ ≤ h_opp i }).toReal := by
      rw [← hminK']
      exact csInf_le hSbdd ⟨_, hT_opp, hK'_sub_opp, rfl⟩
    rw [hvol_opp, hdet_n, show |(-4 : ℝ)| = 4 by norm_num] at hge
    have hL4 : ∑ i : Fin 4, h_opp i = 4 * L_param K' := by simp [L_param, h_opp]
    rw [hL4] at hge
    have hcube : (3 : ℝ) ^ 3 ≤ (L_param K') ^ 3 := by linarith
    by_contra hlt
    push Not at hlt
    have hLpos : 0 < L_param K' := by linarith
    nlinarith [sq_nonneg (L_param K' - 3)]
  -- `L_param K' ≤ (volume K').toReal / (8/3)` via `mixedVolume_inclusion_bound`.
  have hL_le_r : L_param K' ≤ (volume K').toReal / (8 / 3) := by
    have hincl : (0 : Rd 3) +ᵥ ((1 : ℝ) • P_tet + (0 : ℝ) • (-P_tet)) ⊆
        K' + (0 : ℝ) • P_tet + (0 : ℝ) • (-P_tet) := by
      have h0P : (0 : ℝ) • P_tet = {0} := zero_smul_set_eq ⟨0, zero_mem_P_tet⟩
      have h0nP : (0 : ℝ) • (-P_tet) = {0} := zero_smul_set_eq ⟨0, by simp [zero_mem_P_tet]⟩
      simp only [zero_vadd, one_smul, h0P, h0nP, add_zero_singleton]
      exact hPK'
    have hbd := mixedVolume_inclusion_bound hK'comp hK'conv hPK' zero_le_one le_rfl le_rfl le_rfl hincl
    simpa using hbd
  exact ⟨K', hK'comp, hK'conv, hPK', hK'S, hminK', hratio, hsup_v, h3_le_L, hL_le_r⟩

end

end EnclosingTetrahedron
