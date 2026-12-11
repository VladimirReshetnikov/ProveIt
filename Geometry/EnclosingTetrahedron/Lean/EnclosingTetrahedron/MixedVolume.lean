import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Convex.Hull
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import EnclosingTetrahedron.PolytopeVolume

/-!
# Self-Contained 2D and 3D Polytope Mixed-Volume Theory

This module builds the 1D, 2D, and 3D mixed-volume theory for H-polytopes directly from
`PolytopeVolume.lean`, defines the reference regular tetrahedron `P_tet`, its opposite
enclosure `S_tet = -3 • P_tet`, its difference body `D_body = P_tet + (-P_tet)`, and the
parameters `L_param` and `B_param`, and proves the master mixed-volume inclusion inequality
for arbitrary compact convex bodies `K ⊆ ℝ³` containing `P_tet`.

## Main exports

- `volume_rd1_minkowski3`: 1D Minkowski length linearity.
- `V2`, `volume_rd2_minkowski3`: 2D mixed area and 3-body quadratic Minkowski expansion for
  all `HasHRep` polytopes in `ℝ²` (including degenerate faces).
- `V3`, `volume_rd3_minkowski3`, `V3_eq_sum_V2`: 3D mixed volume, 3-body cubic Minkowski
  expansion, symmetry, translation invariance, multilinearity, and monotonicity.
- `vertP`, `P_tet`, `S_tet`, `D_body`, `L_param`, `B_param`: reference geometry with
  `(volume P_tet).toReal = 8 / 3`, `V3 P_tet P_tet K = (8 / 3) * L_param K`, and
  `V3 P_tet (-P_tet) K = (8 / 3) * B_param K`.
- `mixedVolume_inclusion_bound`: if `P_tet ⊆ K` and
  `t +ᵥ (a • P_tet + b • (-P_tet)) ⊆ K + c • P_tet + d • (-P_tet)` (`a, b, c, d ≥ 0`)
  for any compact convex `K ⊆ ℝ³`, then
  `(a - c) * L_param K + (b - d) * B_param K ≤ (volume K).toReal / (8 / 3)`.
-/

open MeasureTheory Filter Topology Set
open scoped RealInnerProductSpace Pointwise

namespace EnclosingTetrahedron

noncomputable section

/-! ### Helper projections on `HasHRep` and support-function aliases -/

lemma HasHRep.isCompact {d : ℕ} {A : Set (Rd d)} (h : HasHRep A) : IsCompact A :=
  let ⟨_, hU⟩ := h; hU.isCompact

lemma HasHRep.convex {d : ℕ} {A : Set (Rd d)} (h : HasHRep A) : Convex ℝ A :=
  let ⟨_, hU⟩ := h; hU.convex

lemma HasHRep.nonempty {d : ℕ} {A : Set (Rd d)} (h : HasHRep A) : A.Nonempty :=
  let ⟨_, hU⟩ := h; hU.1

lemma HasHRep.faceSlice {d : ℕ} {A : Set (Rd (d + 1))} (h : HasHRep A)
    {u : Rd (d + 1)} (hu : ‖u‖ = 1) : HasHRep (faceSlice A u hu) :=
  let ⟨_, hU⟩ := h; faceSlice_hasHRep hU hu

lemma supportFun_attained {d : ℕ} {K : Set (Rd d)} (hcomp : IsCompact K) (hne : K.Nonempty)
    (u : Rd d) : ∃ x ∈ K, ⟪u, x⟫ = supportFun K u :=
  exists_mem_inner_eq_supportFun hcomp hne u

lemma zero_smul_set_eq {d : ℕ} {A : Set (Rd d)} (hAne : A.Nonempty) :
    (0 : ℝ) • A = {0} := by
  ext x
  simp only [Set.mem_smul_set, zero_smul, Set.mem_singleton_iff]
  constructor
  · rintro ⟨_, _, rfl⟩; rfl
  · rintro rfl; obtain ⟨a, ha⟩ := hAne; exact ⟨a, ha, rfl⟩

lemma add_zero_singleton {d : ℕ} (A : Set (Rd d)) : A + {0} = A := by ext x; simp

lemma zero_singleton_add {d : ℕ} (A : Set (Rd d)) : {0} + A = A := by ext x; simp

/-! ### 1D Minkowski length linearity -/

/-- Measure-preserving equivalence `Rd 1 ≃ᵐ ℝ` taking `x` to `x 0`. -/
private def coord0Equiv : Rd 1 ≃ᵐ ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)

private lemma coord0Equiv_apply (x : Rd 1) : coord0Equiv x = x 0 := rfl

private lemma volume_preserving_coord0Equiv : MeasurePreserving coord0Equiv volume volume :=
  (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1))

private lemma volume_rd1_eq_coord0_image (A : Set (Rd 1)) :
    volume A = volume (coord0Equiv '' A) := by
  have hpre : coord0Equiv ⁻¹' (coord0Equiv '' A) = A :=
    Set.preimage_image_eq A coord0Equiv.injective
  conv_lhs => rw [← hpre]
  exact volume_preserving_coord0Equiv.measure_preimage_equiv (coord0Equiv '' A)

/-- For any compact convex nonempty `A ⊆ ℝ¹`, its 1D volume equals `h_A(e₀) + h_A(-e₀)`. -/
theorem volume_rd1_eq {A : Set (Rd 1)}
    (hAcomp : IsCompact A) (hAconv : Convex ℝ A) (hAne : A.Nonempty) :
    (volume A).toReal = supportFun A (e0 0) + supportFun A (-e0 0) := by
  have himg : coord0Equiv '' A = Set.Icc (-supportFun A (-e0 0)) (supportFun A (e0 0)) := by
    ext t
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [coord0Equiv_apply]
      have h1 := inner_le_supportFun hAcomp hx (e0 0)
      have h2 := inner_le_supportFun hAcomp hx (-e0 0)
      rw [inner_e0_left] at h1
      rw [inner_neg_left, inner_e0_left] at h2
      exact ⟨by linarith, h1⟩
    · rintro ⟨hlo, hhi⟩
      obtain ⟨x_min, hx_min, hmin_eq⟩ := supportFun_attained hAcomp hAne (-e0 0)
      obtain ⟨x_max, hx_max, hmax_eq⟩ := supportFun_attained hAcomp hAne (e0 0)
      rw [inner_neg_left, inner_e0_left] at hmin_eq
      rw [inner_e0_left] at hmax_eq
      by_cases heq : x_min 0 = x_max 0
      · refine ⟨x_min, hx_min, ?_⟩
        rw [coord0Equiv_apply]
        linarith
      · have hlt : x_min 0 < x_max 0 := lt_of_le_of_ne (by linarith) heq
        let α : ℝ := (t - x_min 0) / (x_max 0 - x_min 0)
        have hα0 : 0 ≤ α := div_nonneg (by linarith) (sub_pos.mpr hlt).le
        have hα1 : α ≤ 1 := (div_le_one (sub_pos.mpr hlt)).mpr (by linarith)
        refine ⟨(1 - α) • x_min + α • x_max, hAconv hx_min hx_max (by linarith) hα0 (by ring), ?_⟩
        rw [coord0Equiv_apply]
        change (1 - α) * x_min 0 + α * x_max 0 = t
        dsimp only [α]
        field_simp [(sub_pos.mpr hlt).ne']
        ring
  rw [volume_rd1_eq_coord0_image, himg, Real.volume_Icc, sub_neg_eq_add]
  have hnonneg : 0 ≤ supportFun A (e0 0) + supportFun A (-e0 0) := by
    obtain ⟨x, hx⟩ := hAne
    have h1 := inner_le_supportFun hAcomp hx (e0 0)
    have h2 := inner_le_supportFun hAcomp hx (-e0 0)
    rw [inner_neg_left] at h2
    linarith
  exact ENNReal.toReal_ofReal hnonneg

lemma supportFun_smul_nonneg {d : ℕ} {A : Set (Rd d)}
    (hAcomp : IsCompact A) (hAne : A.Nonempty) {s : ℝ} (hs : 0 ≤ s) (u : Rd d) :
    supportFun (s • A) u = s * supportFun A u :=
  supportFun_smul hAcomp hAne hs u

/-- 1D Minkowski length linearity for 3 compact convex nonempty sets. -/
theorem volume_rd1_minkowski3 {A₁ A₂ A₃ : Set (Rd 1)}
    (hc₁ : IsCompact A₁) (hcv₁ : Convex ℝ A₁) (hne₁ : A₁.Nonempty)
    (hc₂ : IsCompact A₂) (hcv₂ : Convex ℝ A₂) (hne₂ : A₂.Nonempty)
    (hc₃ : IsCompact A₃) (hcv₃ : Convex ℝ A₃) (hne₃ : A₃.Nonempty)
    {s₁ s₂ s₃ : ℝ} (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂) (hs₃ : 0 ≤ s₃) :
    (volume (s₁ • A₁ + s₂ • A₂ + s₃ • A₃)).toReal =
      s₁ * (volume A₁).toReal + s₂ * (volume A₂).toReal + s₃ * (volume A₃).toReal := by
  have hsc₁ : IsCompact (s₁ • A₁) := hc₁.image (continuous_const_smul s₁)
  have hsc₂ : IsCompact (s₂ • A₂) := hc₂.image (continuous_const_smul s₂)
  have hsc₃ : IsCompact (s₃ • A₃) := hc₃.image (continuous_const_smul s₃)
  have hscv₁ : Convex ℝ (s₁ • A₁) := hcv₁.smul s₁
  have hscv₂ : Convex ℝ (s₂ • A₂) := hcv₂.smul s₂
  have hscv₃ : Convex ℝ (s₃ • A₃) := hcv₃.smul s₃
  have hsne₁ : (s₁ • A₁).Nonempty := hne₁.smul_set
  have hsne₂ : (s₂ • A₂).Nonempty := hne₂.smul_set
  have hsne₃ : (s₃ • A₃).Nonempty := hne₃.smul_set
  rw [volume_rd1_eq ((hsc₁.add hsc₂).add hsc₃) ((hscv₁.add hscv₂).add hscv₃) ((hsne₁.add hsne₂).add hsne₃),
    volume_rd1_eq hc₁ hcv₁ hne₁, volume_rd1_eq hc₂ hcv₂ hne₂, volume_rd1_eq hc₃ hcv₃ hne₃,
    supportFun_add (hsc₁.add hsc₂) (hsne₁.add hsne₂) hsc₃ hsne₃,
    supportFun_add hsc₁ hsne₁ hsc₂ hsne₂,
    supportFun_add (hsc₁.add hsc₂) (hsne₁.add hsne₂) hsc₃ hsne₃,
    supportFun_add hsc₁ hsne₁ hsc₂ hsne₂,
    supportFun_smul_nonneg hc₁ hne₁ hs₁, supportFun_smul_nonneg hc₂ hne₂ hs₂,
    supportFun_smul_nonneg hc₃ hne₃ hs₃, supportFun_smul_nonneg hc₁ hne₁ hs₁,
    supportFun_smul_nonneg hc₂ hne₂ hs₂, supportFun_smul_nonneg hc₃ hne₃ hs₃]
  ring

/-! ### Unit cube regularization helper -/

/-- The unit `ℓ∞` cube `[-1, 1]^d` in `Rd d`. -/
def unitCube (d : ℕ) : Set (Rd d) :=
  { x | ∀ i : Fin d, |x i| ≤ 1 }

lemma unitCube_convex (d : ℕ) : Convex ℝ (unitCube d) := by
  intro x hx y hy a b ha hb hab i
  change |a * x i + b * y i| ≤ 1
  calc |a * x i + b * y i| ≤ |a * x i| + |b * y i| := abs_add_le _ _
    _ = a * |x i| + b * |y i| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * 1 + b * 1 := by nlinarith [hx i, hy i]
    _ = 1 := by linarith

lemma zero_mem_interior_unitCube (d : ℕ) : (0 : Rd d) ∈ interior (unitCube d) := by
  refine interior_maximal ?_ Metric.isOpen_ball (Metric.mem_ball_self zero_lt_one)
  intro x hx i
  have hlt : ‖x‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hx
  exact (Real.norm_eq_abs (x i) ▸ PiLp.norm_apply_le x i).trans hlt.le

lemma unitCube_hasHRep (d : ℕ) : HasHRep (unitCube d) := by
  have hne : (unitCube d).Nonempty := ⟨0, fun i => by simp⟩
  have hbdd : Bornology.IsBounded (unitCube d) := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : Rd d)]
    refine ⟨Real.sqrt d, fun x hx => ?_⟩
    rw [mem_closedBall_zero_iff]
    have hsq : ‖x‖ ^ 2 ≤ d := by
      rw [EuclideanSpace.real_norm_sq_eq]
      calc ∑ i : Fin d, (x i) ^ 2 ≤ ∑ _i : Fin d, (1 : ℝ) :=
            Finset.sum_le_sum fun i _ => by nlinarith [abs_le.mp (hx i)]
        _ = d := by simp
    exact Real.le_sqrt_of_sq_le hsq
  refine hasHRep_of_list hne hbdd
    ((List.finRange d).flatMap fun i =>
      [(EuclideanSpace.single i (1 : ℝ), 1), (-EuclideanSpace.single i (1 : ℝ), 1)]) ?_
  ext x
  simp only [unitCube, Set.mem_setOf_eq, List.mem_flatMap, List.mem_finRange, true_and,
    List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · intro hx p ⟨i, hpi⟩
    rcases hpi with rfl | rfl
    · simp only [EuclideanSpace.inner_single_left, RCLike.conj_to_real, one_mul]
      exact (abs_le.mp (hx i)).2
    · simp only [inner_neg_left, EuclideanSpace.inner_single_left, RCLike.conj_to_real, one_mul]
      linarith [(abs_le.mp (hx i)).1]
  · intro hx i
    rw [abs_le]
    have h1 := hx _ ⟨i, Or.inl rfl⟩
    have h2 := hx _ ⟨i, Or.inr rfl⟩
    simp only [EuclideanSpace.inner_single_left, inner_neg_left, RCLike.conj_to_real,
      one_mul] at h1 h2
    exact ⟨by linarith, h1⟩

private lemma tendsto_volume_add_eps_unitCube {d : ℕ} {A : Set (Rd d)}
    (hAcomp : IsCompact A) {c : ℝ} (hc : 0 ≤ c) :
    Tendsto (fun n : ℕ => (volume (A + (c / ((n : ℝ) + 1)) • unitCube d)).toReal)
      atTop (𝓝 (volume A).toReal) := by
  rcases eq_or_lt_of_le hc with rfl | hcp
  · have hconst : ∀ n : ℕ, A + ((0 : ℝ) / ((n : ℝ) + 1)) • unitCube d = A := by
      intro n
      have h0 : ((0 : ℝ) / ((n : ℝ) + 1)) • unitCube d = {0} := by
        rw [zero_div]; exact zero_smul_set_eq ⟨0, fun i => by simp⟩
      rw [h0]; ext x; simp
    simp_rw [hconst]
    exact tendsto_const_nhds
  · have hQcomp : IsCompact (unitCube d) := (unitCube_hasHRep d).isCompact
    have hQconv : Convex ℝ (unitCube d) := unitCube_convex d
    have h0Q : (0 : Rd d) ∈ unitCube d := fun i => by simp
    let S : ℕ → Set (Rd d) := fun n => A + (c / ((n : ℝ) + 1)) • unitCube d
    have hScomp : ∀ n, IsCompact (S n) := fun n =>
      hAcomp.add (hQcomp.image (continuous_const_smul _))
    have hanti : Antitone S := by
      intro m n hmn x hx
      rcases hx with ⟨a, ha, _, ⟨q, hq, rfl⟩, rfl⟩
      have hle : c / ((n : ℝ) + 1) ≤ c / ((m : ℝ) + 1) :=
        div_le_div_of_nonneg_left hcp.le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
      have hratio : 0 ≤ (c / ((n : ℝ) + 1)) / (c / ((m : ℝ) + 1)) := by positivity
      have hratio1 : (c / ((n : ℝ) + 1)) / (c / ((m : ℝ) + 1)) ≤ 1 :=
        (div_le_one (by positivity)).mpr hle
      let r := (c / ((n : ℝ) + 1)) / (c / ((m : ℝ) + 1))
      have hrq : r • q ∈ unitCube d := by
        have := hQconv h0Q hq (sub_nonneg.mpr hratio1) hratio (by ring)
        simpa [smul_zero] using this
      refine ⟨a, ha, (c / ((m : ℝ) + 1)) • (r • q), ⟨r • q, hrq, rfl⟩, ?_⟩
      rw [smul_smul, mul_div_cancel₀ _ (by positivity)]
    have hinter : (⋂ n : ℕ, S n) = A := by
      ext x
      simp only [Set.mem_iInter, S]
      constructor
      · intro hx
        by_contra hxA
        obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hAcomp.isClosed.isOpen_compl x hxA
        obtain ⟨R, hR⟩ := hQcomp.isBounded.subset_closedBall (0 : Rd d)
        let R' := max R 0 + 1
        have hR' : 0 < R' := by dsimp [R']; positivity
        obtain ⟨n, hn⟩ := exists_nat_gt (c * R' / δ)
        obtain ⟨a, ha, _, ⟨q, hq, rfl⟩, hxeq⟩ := hx n
        have hdist : dist (a) x < δ := by
          rw [dist_eq_norm, ← hxeq]
          have : a - (a + (c / ((n : ℝ) + 1)) • q) = -(c / ((n : ℝ) + 1)) • q := by module
          rw [this, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)]
          have hqle : ‖q‖ ≤ R' :=
            (mem_closedBall_zero_iff.mp (hR hq)).trans ((le_max_left _ _).trans (by dsimp [R']; linarith))
          calc (c / ((n : ℝ) + 1)) * ‖q‖ ≤ (c / ((n : ℝ) + 1)) * R' :=
                mul_le_mul_of_nonneg_left hqle (by positivity)
            _ = c * R' / ((n : ℝ) + 1) := by ring
            _ < δ := by
                rw [div_lt_iff₀ (by positivity)]
                have : c * R' / δ < (n : ℝ) + 1 := hn.trans (by linarith)
                linarith [(div_lt_iff₀ hδ).mp this]
        exact hball (Metric.mem_ball.mpr hdist) ha
      · intro hx n
        exact ⟨x, hx, 0, ⟨0, h0Q, smul_zero _⟩, add_zero x⟩
    have hmeasS : ∀ n, NullMeasurableSet (S n) volume := fun n =>
      (hScomp n).isClosed.measurableSet.nullMeasurableSet
    have hfin0 : volume (S 0) ≠ ⊤ := (hScomp 0).measure_lt_top.ne
    have hent := tendsto_measure_iInter_atTop hmeasS hanti ⟨0, hfin0⟩
    rw [hinter] at hent
    exact (ENNReal.continuousAt_toReal hAcomp.measure_lt_top.ne).tendsto.comp hent

/-! ### 2D Mixed Area `V2` -/

/-- The 2D mixed area of two subsets of `ℝ²`, normalized so `V2 A A = vol(A)`. -/
def V2 (A B : Set (Rd 2)) : ℝ :=
  ((volume (A + B)).toReal - (volume A).toReal - (volume B).toReal) / 2

lemma V2_comm (A B : Set (Rd 2)) : V2 A B = V2 B A := by
  simp only [V2, add_comm A B]; ring

lemma V2_vadd_left (a : Rd 2) (A B : Set (Rd 2)) : V2 (a +ᵥ A) B = V2 A B := by
  simp only [V2, vadd_add_assoc, measure_vadd]

lemma V2_vadd_right (b : Rd 2) (A B : Set (Rd 2)) : V2 A (b +ᵥ B) = V2 A B := by
  rw [V2_comm, V2_vadd_left, V2_comm]

lemma V2_self {A : Set (Rd 2)} (hAconv : Convex ℝ A) : V2 A A = (volume A).toReal := by
  have hsum : A + A = (2 : ℝ) • A := by
    have := (Convex.add_smul hAconv (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) ≤ 1)).symm
    norm_num [one_smul] at this
    exact this
  simp only [V2, hsum, Measure.addHaar_smul, finrank_euclideanSpace_fin]
  norm_num [ENNReal.toReal_mul]
  ring

private lemma add_nonempty_interior {d : ℕ} {A B : Set (Rd d)}
    (hA : (interior A).Nonempty) (hB : B.Nonempty) : (interior (A + B)).Nonempty := by
  obtain ⟨a, ha⟩ := hA
  obtain ⟨b, hb⟩ := hB
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior a ha
  refine ⟨a + b, interior_maximal ?_ Metric.isOpen_ball (Metric.mem_ball_self hr)⟩
  intro z hz
  exact ⟨z - b, interior_subset (hball (by
    rw [Metric.mem_ball, dist_eq_norm] at hz ⊢
    have : z - b - a = z - (a + b) := by abel
    rwa [this])), b, hb, by abel⟩

private lemma smul_nonempty_interior {d : ℕ} {A : Set (Rd d)}
    (hA : (interior A).Nonempty) {s : ℝ} (hs : 0 < s) : (interior (s • A)).Nonempty := by
  obtain ⟨a, ha⟩ := hA
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior a ha
  refine ⟨s • a, interior_maximal ?_ Metric.isOpen_ball (Metric.mem_ball_self (mul_pos hs hr))⟩
  intro z hz
  refine ⟨s⁻¹ • z, interior_subset (hball ?_), smul_inv_smul₀ hs.ne' z⟩
  rw [Metric.mem_ball, dist_eq_norm] at hz ⊢
  have : s⁻¹ • z - a = s⁻¹ • (z - s • a) := by rw [smul_sub, inv_smul_smul₀ hs.ne']
  rw [this, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs)]
  exact (inv_mul_lt_iff₀ hs).mpr hz

private lemma faceSlice_convex {d : ℕ} {A : Set (Rd (d + 1))} (hAc : Convex ℝ A)
    {u : Rd (d + 1)} (hu : ‖u‖ = 1) : Convex ℝ (faceSlice A u hu) := by
  intro y₁ hy₁ y₂ hy₂ a b ha hb hab
  change (sliceEquiv u hu).symm (supportFun A u, a • y₁ + b • y₂) ∈ A
  have h1 : (sliceEquiv u hu).symm (supportFun A u, a • y₁ + b • y₂) =
      a • (sliceEquiv u hu).symm (supportFun A u, y₁) +
      b • (sliceEquiv u hu).symm (supportFun A u, y₂) := by
    rw [← sliceEquiv_symm_smul, ← sliceEquiv_symm_smul, ← sliceEquiv_symm_add]
    congr 1; refine Prod.ext ?_ rfl
    calc supportFun A u = (a + b) * supportFun A u := by rw [hab, one_mul]
      _ = a * supportFun A u + b * supportFun A u := by ring
  rw [h1]
  exact hAc hy₁ hy₂ ha hb hab

private lemma faceSlice_smul_nonneg {d : ℕ} {A : Set (Rd (d + 1))}
    (hAc : IsCompact A) (hAne : A.Nonempty) {s : ℝ} (hs : 0 ≤ s)
    {u : Rd (d + 1)} (hu : ‖u‖ = 1) :
    faceSlice (s • A) u hu = s • faceSlice A u hu := by
  rcases eq_or_lt_of_le hs with rfl | hsp
  · have h0A : (0 : ℝ) • A = {0} := by ext x; simp [hAne]
    have h0F : (0 : ℝ) • faceSlice A u hu = {0} := by
      ext y; simp [faceSlice_nonempty hAc hAne hu]
    rw [h0A, h0F]
    ext y
    simp only [faceSlice, Set.mem_setOf_eq, Set.mem_singleton_iff]
    have hsup0 : supportFun ({0} : Set (Rd (d + 1))) u = 0 := by simp [supportFun]
    rw [hsup0]
    constructor
    · intro h
      have h2 := congrArg (fun z => (sliceEquiv u hu z).2) h
      rw [MeasurableEquiv.apply_symm_apply, sliceEquiv_zero] at h2
      exact h2
    · rintro rfl
      apply (sliceEquiv u hu).injective
      rw [MeasurableEquiv.apply_symm_apply, sliceEquiv_zero]
  · exact faceSlice_smul hAc hAne hsp hu

private lemma faceSlice_minkowski3 {d : ℕ} {A₁ A₂ A₃ : Set (Rd (d + 1))}
    (hc₁ : IsCompact A₁) (hne₁ : A₁.Nonempty)
    (hc₂ : IsCompact A₂) (hne₂ : A₂.Nonempty)
    (hc₃ : IsCompact A₃) (hne₃ : A₃.Nonempty)
    {s₁ s₂ s₃ : ℝ} (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂) (hs₃ : 0 ≤ s₃)
    {u : Rd (d + 1)} (hu : ‖u‖ = 1) :
    faceSlice (s₁ • A₁ + s₂ • A₂ + s₃ • A₃) u hu =
      s₁ • faceSlice A₁ u hu + s₂ • faceSlice A₂ u hu + s₃ • faceSlice A₃ u hu := by
  have hsc₁ : IsCompact (s₁ • A₁) := hc₁.image (continuous_const_smul s₁)
  have hsc₂ : IsCompact (s₂ • A₂) := hc₂.image (continuous_const_smul s₂)
  have hsc₃ : IsCompact (s₃ • A₃) := hc₃.image (continuous_const_smul s₃)
  rw [faceSlice_add (hsc₁.add hsc₂) (hne₁.smul_set.add hne₂.smul_set) hsc₃ hne₃.smul_set hu,
    faceSlice_add hsc₁ hne₁.smul_set hsc₂ hne₂.smul_set hu,
    faceSlice_smul_nonneg hc₁ hne₁ hs₁ hu, faceSlice_smul_nonneg hc₂ hne₂ hs₂ hu,
    faceSlice_smul_nonneg hc₃ hne₃ hs₃ hu]

private lemma minkowski3_int {d : ℕ} {A₁ A₂ A₃ : Set (Rd d)}
    (hne₁ : A₁.Nonempty) (hne₂ : A₂.Nonempty) (hne₃ : A₃.Nonempty)
    (hInt₁ : (interior A₁).Nonempty) (hInt₂ : (interior A₂).Nonempty) (hInt₃ : (interior A₃).Nonempty)
    {s₁ s₂ s₃ : ℝ} (_hs₁ : 0 ≤ s₁) (_hs₂ : 0 ≤ s₂) (_hs₃ : 0 ≤ s₃) (hpos : 0 < s₁ + s₂ + s₃) :
    (interior (s₁ • A₁ + s₂ • A₂ + s₃ • A₃)).Nonempty := by
  have hor : 0 < s₁ ∨ 0 < s₂ ∨ 0 < s₃ := by by_contra h; push Not at h; linarith
  rcases hor with h1 | h2 | h3
  · exact add_nonempty_interior (add_nonempty_interior (smul_nonempty_interior hInt₁ h1) hne₂.smul_set) hne₃.smul_set
  · have h12 : (interior (s₁ • A₁ + s₂ • A₂)).Nonempty := by
      rw [add_comm]; exact add_nonempty_interior (smul_nonempty_interior hInt₂ h2) hne₁.smul_set
    exact add_nonempty_interior h12 hne₃.smul_set
  · rw [add_comm (s₁ • A₁ + s₂ • A₂)]
    exact add_nonempty_interior (smul_nonempty_interior hInt₃ h3) (hne₁.smul_set.add hne₂.smul_set)

/-- 3-body 2D quadratic Minkowski expansion for H-polytopes with nonempty interior. -/
private theorem volume_rd2_minkowski3_int {A₁ A₂ A₃ : Set (Rd 2)}
    (hA₁ : HasHRep A₁) (hA₂ : HasHRep A₂) (hA₃ : HasHRep A₃)
    (hInt₁ : (interior A₁).Nonempty) (hInt₂ : (interior A₂).Nonempty) (hInt₃ : (interior A₃).Nonempty)
    {s₁ s₂ s₃ : ℝ} (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂) (hs₃ : 0 ≤ s₃) :
    (volume (s₁ • A₁ + s₂ • A₂ + s₃ • A₃)).toReal =
      s₁ ^ 2 * (volume A₁).toReal + s₂ ^ 2 * (volume A₂).toReal + s₃ ^ 2 * (volume A₃).toReal +
      2 * s₁ * s₂ * V2 A₁ A₂ + 2 * s₁ * s₃ * V2 A₁ A₃ + 2 * s₂ * s₃ * V2 A₂ A₃ := by
  obtain ⟨U, hSum⟩ := (hA₁.add hA₂).add hA₃
  have hpoly : ∀ (t₁ t₂ t₃ : ℝ), 0 ≤ t₁ → 0 ≤ t₂ → 0 ≤ t₃ →
      2 * (volume (t₁ • A₁ + t₂ • A₂ + t₃ • A₃)).toReal =
        t₁ ^ 2 * (∑ u ∈ U.attach, supportFun A₁ u.1 * faceVol A₁ u.1 (hSum.2.2.1 u.1 u.2)) +
        t₂ ^ 2 * (∑ u ∈ U.attach, supportFun A₂ u.1 * faceVol A₂ u.1 (hSum.2.2.1 u.1 u.2)) +
        t₃ ^ 2 * (∑ u ∈ U.attach, supportFun A₃ u.1 * faceVol A₃ u.1 (hSum.2.2.1 u.1 u.2)) +
        t₁ * t₂ * (∑ u ∈ U.attach, (supportFun A₁ u.1 * faceVol A₂ u.1 (hSum.2.2.1 u.1 u.2) +
          supportFun A₂ u.1 * faceVol A₁ u.1 (hSum.2.2.1 u.1 u.2))) +
        t₁ * t₃ * (∑ u ∈ U.attach, (supportFun A₁ u.1 * faceVol A₃ u.1 (hSum.2.2.1 u.1 u.2) +
          supportFun A₃ u.1 * faceVol A₁ u.1 (hSum.2.2.1 u.1 u.2))) +
        t₂ * t₃ * (∑ u ∈ U.attach, (supportFun A₂ u.1 * faceVol A₃ u.1 (hSum.2.2.1 u.1 u.2) +
          supportFun A₃ u.1 * faceVol A₂ u.1 (hSum.2.2.1 u.1 u.2))) := by
    intro t₁ t₂ t₃ ht₁ ht₂ ht₃
    by_cases hzero : t₁ + t₂ + t₃ = 0
    · have h1 : t₁ = 0 := by linarith
      have h2 : t₂ = 0 := by linarith
      have h3 : t₃ = 0 := by linarith
      subst h1; subst h2; subst h3
      have hset : (0 : ℝ) • A₁ + (0 : ℝ) • A₂ + (0 : ℝ) • A₃ = {0} := by
        rw [zero_smul_set_eq hA₁.nonempty, zero_smul_set_eq hA₂.nonempty, zero_smul_set_eq hA₃.nonempty]
        ext x; simp
      rw [hset, measure_singleton]
      simp
    · have hpos : 0 < t₁ + t₂ + t₃ := lt_of_le_of_ne (by linarith) (Ne.symm hzero)
      have hH := common_normals_minkowski3 hA₁ hA₂ hA₃ hInt₁ hInt₂ hInt₃ hSum ht₁ ht₂ ht₃ hpos
      have hI := minkowski3_int hA₁.nonempty hA₂.nonempty hA₃.nonempty hInt₁ hInt₂ hInt₃ ht₁ ht₂ ht₃ hpos
      have hpyr := volume_hPolytope_eq_sum_faceVol hH hI
      norm_num at hpyr
      rw [hpyr]
      have hterm : ∀ u : {u // u ∈ U},
          supportFun (t₁ • A₁ + t₂ • A₂ + t₃ • A₃) u.1 *
            faceVol (t₁ • A₁ + t₂ • A₂ + t₃ • A₃) u.1 (hH.2.2.1 u.1 u.2) =
          t₁ ^ 2 * (supportFun A₁ u.1 * faceVol A₁ u.1 (hSum.2.2.1 u.1 u.2)) +
          t₂ ^ 2 * (supportFun A₂ u.1 * faceVol A₂ u.1 (hSum.2.2.1 u.1 u.2)) +
          t₃ ^ 2 * (supportFun A₃ u.1 * faceVol A₃ u.1 (hSum.2.2.1 u.1 u.2)) +
          t₁ * t₂ * (supportFun A₁ u.1 * faceVol A₂ u.1 (hSum.2.2.1 u.1 u.2) +
            supportFun A₂ u.1 * faceVol A₁ u.1 (hSum.2.2.1 u.1 u.2)) +
          t₁ * t₃ * (supportFun A₁ u.1 * faceVol A₃ u.1 (hSum.2.2.1 u.1 u.2) +
            supportFun A₃ u.1 * faceVol A₁ u.1 (hSum.2.2.1 u.1 u.2)) +
          t₂ * t₃ * (supportFun A₂ u.1 * faceVol A₃ u.1 (hSum.2.2.1 u.1 u.2) +
            supportFun A₃ u.1 * faceVol A₂ u.1 (hSum.2.2.1 u.1 u.2)) := by
        intro u
        let hu := hSum.2.2.1 u.1 u.2
        have hsc₁ : IsCompact (t₁ • A₁) := hA₁.isCompact.image (continuous_const_smul t₁)
        have hsc₂ : IsCompact (t₂ • A₂) := hA₂.isCompact.image (continuous_const_smul t₂)
        have hsc₃ : IsCompact (t₃ • A₃) := hA₃.isCompact.image (continuous_const_smul t₃)
        have hsup : supportFun (t₁ • A₁ + t₂ • A₂ + t₃ • A₃) u.1 =
            t₁ * supportFun A₁ u.1 + t₂ * supportFun A₂ u.1 + t₃ * supportFun A₃ u.1 := by
          rw [supportFun_add (hsc₁.add hsc₂) (hA₁.nonempty.smul_set.add hA₂.nonempty.smul_set) hsc₃ hA₃.nonempty.smul_set,
            supportFun_add hsc₁ hA₁.nonempty.smul_set hsc₂ hA₂.nonempty.smul_set,
            supportFun_smul_nonneg hA₁.isCompact hA₁.nonempty ht₁,
            supportFun_smul_nonneg hA₂.isCompact hA₂.nonempty ht₂,
            supportFun_smul_nonneg hA₃.isCompact hA₃.nonempty ht₃]
        have hfv : faceVol (t₁ • A₁ + t₂ • A₂ + t₃ • A₃) u.1 hu =
            t₁ * faceVol A₁ u.1 hu + t₂ * faceVol A₂ u.1 hu + t₃ * faceVol A₃ u.1 hu := by
          simp only [faceVol]
          rw [faceSlice_minkowski3 hA₁.isCompact hA₁.nonempty hA₂.isCompact hA₂.nonempty
            hA₃.isCompact hA₃.nonempty ht₁ ht₂ ht₃ hu]
          exact volume_rd1_minkowski3
            (faceSlice_isCompact hA₁.isCompact hu) (faceSlice_convex hA₁.convex hu) (faceSlice_nonempty hA₁.isCompact hA₁.nonempty hu)
            (faceSlice_isCompact hA₂.isCompact hu) (faceSlice_convex hA₂.convex hu) (faceSlice_nonempty hA₂.isCompact hA₂.nonempty hu)
            (faceSlice_isCompact hA₃.isCompact hu) (faceSlice_convex hA₃.convex hu) (faceSlice_nonempty hA₃.isCompact hA₃.nonempty hu)
            ht₁ ht₂ ht₃
        rw [hsup, hfv]
        ring
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
        Finset.sum_add_distrib, Finset.sum_add_distrib]
      simp_rw [← Finset.mul_sum]
  have h01 : (0 : ℝ) • A₁ = {0} := zero_smul_set_eq hA₁.nonempty
  have h02 : (0 : ℝ) • A₂ = {0} := zero_smul_set_eq hA₂.nonempty
  have h03 : (0 : ℝ) • A₃ = {0} := zero_smul_set_eq hA₃.nonempty
  have h100 := hpoly 1 0 0 zero_le_one le_rfl le_rfl
  have h010 := hpoly 0 1 0 le_rfl zero_le_one le_rfl
  have h001 := hpoly 0 0 1 le_rfl le_rfl zero_le_one
  have h110 := hpoly 1 1 0 zero_le_one zero_le_one le_rfl
  have h101 := hpoly 1 0 1 zero_le_one le_rfl zero_le_one
  have h011 := hpoly 0 1 1 le_rfl zero_le_one zero_le_one
  have hs := hpoly s₁ s₂ s₃ hs₁ hs₂ hs₃
  simp only [one_smul, h01, h02, h03, add_zero, zero_add, add_zero_singleton, zero_singleton_add,
    one_pow, zero_pow (by norm_num : 2 ≠ 0), one_mul, zero_mul, mul_zero] at h100 h010 h001 h110 h101 h011
  have hc12 : ∑ u ∈ U.attach, (supportFun A₁ u.1 * faceVol A₂ u.1 (hSum.2.2.1 u.1 u.2) +
      supportFun A₂ u.1 * faceVol A₁ u.1 (hSum.2.2.1 u.1 u.2)) = 4 * V2 A₁ A₂ := by
    simp only [V2]; linarith
  have hc13 : ∑ u ∈ U.attach, (supportFun A₁ u.1 * faceVol A₃ u.1 (hSum.2.2.1 u.1 u.2) +
      supportFun A₃ u.1 * faceVol A₁ u.1 (hSum.2.2.1 u.1 u.2)) = 4 * V2 A₁ A₃ := by
    simp only [V2]; linarith
  have hc23 : ∑ u ∈ U.attach, (supportFun A₂ u.1 * faceVol A₃ u.1 (hSum.2.2.1 u.1 u.2) +
      supportFun A₃ u.1 * faceVol A₂ u.1 (hSum.2.2.1 u.1 u.2)) = 4 * V2 A₂ A₃ := by
    simp only [V2]; linarith
  rw [← h100, ← h010, ← h001, hc12, hc13, hc23] at hs
  linarith

/-- **3-body 2D quadratic Minkowski expansion** for arbitrary `HasHRep` polytopes in `ℝ²`
(including degenerate polytopes such as segments and points). -/
theorem volume_rd2_minkowski3 {A₁ A₂ A₃ : Set (Rd 2)}
    (hA₁ : HasHRep A₁) (hA₂ : HasHRep A₂) (hA₃ : HasHRep A₃)
    {s₁ s₂ s₃ : ℝ} (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂) (hs₃ : 0 ≤ s₃) :
    (volume (s₁ • A₁ + s₂ • A₂ + s₃ • A₃)).toReal =
      s₁ ^ 2 * (volume A₁).toReal + s₂ ^ 2 * (volume A₂).toReal + s₃ ^ 2 * (volume A₃).toReal +
      2 * s₁ * s₂ * V2 A₁ A₂ + 2 * s₁ * s₃ * V2 A₁ A₃ + 2 * s₂ * s₃ * V2 A₂ A₃ := by
  let Q := unitCube 2
  have hQrep : HasHRep Q := unitCube_hasHRep 2
  have hQconv : Convex ℝ Q := unitCube_convex 2
  have hQint : (interior Q).Nonempty := ⟨0, zero_mem_interior_unitCube 2⟩
  let eps : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have heps : ∀ n, 0 < eps n := fun n => by dsimp [eps]; positivity
  let B₁ : ℕ → Set (Rd 2) := fun n => A₁ + eps n • Q
  let B₂ : ℕ → Set (Rd 2) := fun n => A₂ + eps n • Q
  let B₃ : ℕ → Set (Rd 2) := fun n => A₃ + eps n • Q
  have hEq : ∀ n, (volume (s₁ • B₁ n + s₂ • B₂ n + s₃ • B₃ n)).toReal =
      s₁ ^ 2 * (volume (B₁ n)).toReal + s₂ ^ 2 * (volume (B₂ n)).toReal + s₃ ^ 2 * (volume (B₃ n)).toReal +
      2 * s₁ * s₂ * V2 (B₁ n) (B₂ n) + 2 * s₁ * s₃ * V2 (B₁ n) (B₃ n) + 2 * s₂ * s₃ * V2 (B₂ n) (B₃ n) := by
    intro n
    have hrep1 : HasHRep (B₁ n) := hA₁.add (hQrep.smul (heps n))
    have hrep2 : HasHRep (B₂ n) := hA₂.add (hQrep.smul (heps n))
    have hrep3 : HasHRep (B₃ n) := hA₃.add (hQrep.smul (heps n))
    have hint1 : (interior (B₁ n)).Nonempty := by
      dsimp only [B₁]; rw [add_comm]; exact add_nonempty_interior (smul_nonempty_interior hQint (heps n)) hA₁.nonempty
    have hint2 : (interior (B₂ n)).Nonempty := by
      dsimp only [B₂]; rw [add_comm]; exact add_nonempty_interior (smul_nonempty_interior hQint (heps n)) hA₂.nonempty
    have hint3 : (interior (B₃ n)).Nonempty := by
      dsimp only [B₃]; rw [add_comm]; exact add_nonempty_interior (smul_nonempty_interior hQint (heps n)) hA₃.nonempty
    exact volume_rd2_minkowski3_int hrep1 hrep2 hrep3 hint1 hint2 hint3 hs₁ hs₂ hs₃
  -- Rewrite sums of `B_i n` as `(...) + c / (n+1) • Q` using convexity of `Q`.
  have hQsum : ∀ {c₁ c₂ : ℝ}, 0 ≤ c₁ → 0 ≤ c₂ → c₁ • Q + c₂ • Q = (c₁ + c₂) • Q :=
    fun h1 h2 => (Convex.add_smul hQconv h1 h2).symm
  have hB12 : ∀ n, B₁ n + B₂ n = (A₁ + A₂) + (2 / ((n : ℝ) + 1)) • Q := by
    intro n
    have : (A₁ + eps n • Q) + (A₂ + eps n • Q) = (A₁ + A₂) + (eps n • Q + eps n • Q) := by
      ext x; constructor
      · rintro ⟨_, ⟨a₁, ha₁, q₁, hq₁, rfl⟩, _, ⟨a₂, ha₂, q₂, hq₂, rfl⟩, rfl⟩
        exact ⟨a₁ + a₂, Set.add_mem_add ha₁ ha₂, q₁ + q₂, Set.add_mem_add hq₁ hq₂, by dsimp only; abel⟩
      · rintro ⟨_, ⟨a₁, ha₁, a₂, ha₂, rfl⟩, _, ⟨q₁, hq₁, q₂, hq₂, rfl⟩, rfl⟩
        exact ⟨a₁ + q₁, Set.add_mem_add ha₁ hq₁, a₂ + q₂, Set.add_mem_add ha₂ hq₂, by dsimp only; abel⟩
    rw [show B₁ n + B₂ n = (A₁ + eps n • Q) + (A₂ + eps n • Q) from rfl, this,
      hQsum (heps n).le (heps n).le]
    congr 2; dsimp [eps]; ring
  have hB13 : ∀ n, B₁ n + B₃ n = (A₁ + A₃) + (2 / ((n : ℝ) + 1)) • Q := by
    intro n
    have : (A₁ + eps n • Q) + (A₃ + eps n • Q) = (A₁ + A₃) + (eps n • Q + eps n • Q) := by
      ext x; constructor
      · rintro ⟨_, ⟨a₁, ha₁, q₁, hq₁, rfl⟩, _, ⟨a₃, ha₃, q₃, hq₃, rfl⟩, rfl⟩
        exact ⟨a₁ + a₃, Set.add_mem_add ha₁ ha₃, q₁ + q₃, Set.add_mem_add hq₁ hq₃, by dsimp only; abel⟩
      · rintro ⟨_, ⟨a₁, ha₁, a₃, ha₃, rfl⟩, _, ⟨q₁, hq₁, q₃, hq₃, rfl⟩, rfl⟩
        exact ⟨a₁ + q₁, Set.add_mem_add ha₁ hq₁, a₃ + q₃, Set.add_mem_add ha₃ hq₃, by dsimp only; abel⟩
    rw [show B₁ n + B₃ n = (A₁ + eps n • Q) + (A₃ + eps n • Q) from rfl, this,
      hQsum (heps n).le (heps n).le]
    congr 2; dsimp [eps]; ring
  have hB23 : ∀ n, B₂ n + B₃ n = (A₂ + A₃) + (2 / ((n : ℝ) + 1)) • Q := by
    intro n
    have : (A₂ + eps n • Q) + (A₃ + eps n • Q) = (A₂ + A₃) + (eps n • Q + eps n • Q) := by
      ext x; constructor
      · rintro ⟨_, ⟨a₂, ha₂, q₂, hq₂, rfl⟩, _, ⟨a₃, ha₃, q₃, hq₃, rfl⟩, rfl⟩
        exact ⟨a₂ + a₃, Set.add_mem_add ha₂ ha₃, q₂ + q₃, Set.add_mem_add hq₂ hq₃, by dsimp only; abel⟩
      · rintro ⟨_, ⟨a₂, ha₂, a₃, ha₃, rfl⟩, _, ⟨q₂, hq₂, q₃, hq₃, rfl⟩, rfl⟩
        exact ⟨a₂ + q₂, Set.add_mem_add ha₂ hq₂, a₃ + q₃, Set.add_mem_add ha₃ hq₃, by dsimp only; abel⟩
    rw [show B₂ n + B₃ n = (A₂ + eps n • Q) + (A₃ + eps n • Q) from rfl, this,
      hQsum (heps n).le (heps n).le]
    congr 2; dsimp [eps]; ring
  have hBsum : ∀ n, s₁ • B₁ n + s₂ • B₂ n + s₃ • B₃ n =
      (s₁ • A₁ + s₂ • A₂ + s₃ • A₃) + ((s₁ + s₂ + s₃) / ((n : ℝ) + 1)) • Q := by
    intro n
    have hsm : ∀ (s : ℝ) (A : Set (Rd 2)), s • (A + eps n • Q) = s • A + (s * eps n) • Q := by
      intro s A
      ext x; constructor
      · rintro ⟨_, ⟨a, ha, _, ⟨q, hq, rfl⟩, rfl⟩, rfl⟩
        exact ⟨s • a, ⟨a, ha, rfl⟩, (s * eps n) • q, ⟨q, hq, rfl⟩, by dsimp only; rw [smul_add, smul_smul]⟩
      · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨q, hq, rfl⟩, rfl⟩
        exact ⟨a + eps n • q, ⟨a, ha, eps n • q, ⟨q, hq, rfl⟩, rfl⟩, by dsimp only; rw [smul_add, smul_smul]⟩
    rw [show s₁ • B₁ n + s₂ • B₂ n + s₃ • B₃ n =
      (s₁ • A₁ + (s₁ * eps n) • Q) + (s₂ • A₂ + (s₂ * eps n) • Q) + (s₃ • A₃ + (s₃ * eps n) • Q) by
      simp only [B₁, B₂, B₃, hsm]]
    have hrearr : (s₁ • A₁ + (s₁ * eps n) • Q) + (s₂ • A₂ + (s₂ * eps n) • Q) + (s₃ • A₃ + (s₃ * eps n) • Q) =
        (s₁ • A₁ + s₂ • A₂ + s₃ • A₃) + ((s₁ * eps n) • Q + (s₂ * eps n) • Q + (s₃ * eps n) • Q) := by
      ext x; constructor
      · rintro ⟨_, ⟨_, ⟨a₁, ha₁, q₁, hq₁, rfl⟩, _, ⟨a₂, ha₂, q₂, hq₂, rfl⟩, rfl⟩, _, ⟨a₃, ha₃, q₃, hq₃, rfl⟩, rfl⟩
        exact ⟨a₁ + a₂ + a₃, Set.add_mem_add (Set.add_mem_add ha₁ ha₂) ha₃,
          q₁ + q₂ + q₃, Set.add_mem_add (Set.add_mem_add hq₁ hq₂) hq₃, by dsimp only; abel⟩
      · rintro ⟨_, ⟨_, ⟨a₁, ha₁, a₂, ha₂, rfl⟩, a₃, ha₃, rfl⟩, _, ⟨_, ⟨q₁, hq₁, q₂, hq₂, rfl⟩, q₃, hq₃, rfl⟩, rfl⟩
        exact ⟨(a₁ + q₁) + (a₂ + q₂), Set.add_mem_add (Set.add_mem_add ha₁ hq₁) (Set.add_mem_add ha₂ hq₂),
          a₃ + q₃, Set.add_mem_add ha₃ hq₃, by dsimp only; abel⟩
    rw [hrearr, hQsum (mul_nonneg hs₁ (heps n).le) (mul_nonneg hs₂ (heps n).le),
      hQsum (add_nonneg (mul_nonneg hs₁ (heps n).le) (mul_nonneg hs₂ (heps n).le)) (mul_nonneg hs₃ (heps n).le)]
    congr 2; dsimp [eps]; ring
  have hlimL : Tendsto (fun n => (volume (s₁ • B₁ n + s₂ • B₂ n + s₃ • B₃ n)).toReal) atTop
      (𝓝 (volume (s₁ • A₁ + s₂ • A₂ + s₃ • A₃)).toReal) := by
    simp_rw [hBsum]
    have hcomp : IsCompact (s₁ • A₁ + s₂ • A₂ + s₃ • A₃) :=
      ((hA₁.isCompact.image (continuous_const_smul _)).add
        (hA₂.isCompact.image (continuous_const_smul _))).add
        (hA₃.isCompact.image (continuous_const_smul _))
    exact tendsto_volume_add_eps_unitCube hcomp (by linarith)
  have hlim1 : Tendsto (fun n => (volume (B₁ n)).toReal) atTop (𝓝 (volume A₁).toReal) :=
    tendsto_volume_add_eps_unitCube hA₁.isCompact zero_le_one
  have hlim2 : Tendsto (fun n => (volume (B₂ n)).toReal) atTop (𝓝 (volume A₂).toReal) :=
    tendsto_volume_add_eps_unitCube hA₂.isCompact zero_le_one
  have hlim3 : Tendsto (fun n => (volume (B₃ n)).toReal) atTop (𝓝 (volume A₃).toReal) :=
    tendsto_volume_add_eps_unitCube hA₃.isCompact zero_le_one
  have hlim12 : Tendsto (fun n => V2 (B₁ n) (B₂ n)) atTop (𝓝 (V2 A₁ A₂)) := by
    simp only [V2, hB12]
    exact (((tendsto_volume_add_eps_unitCube (hA₁.isCompact.add hA₂.isCompact) (by norm_num)).sub hlim1).sub hlim2).div_const 2
  have hlim13 : Tendsto (fun n => V2 (B₁ n) (B₃ n)) atTop (𝓝 (V2 A₁ A₃)) := by
    simp only [V2, hB13]
    exact (((tendsto_volume_add_eps_unitCube (hA₁.isCompact.add hA₃.isCompact) (by norm_num)).sub hlim1).sub hlim3).div_const 2
  have hlim23 : Tendsto (fun n => V2 (B₂ n) (B₃ n)) atTop (𝓝 (V2 A₂ A₃)) := by
    simp only [V2, hB23]
    exact (((tendsto_volume_add_eps_unitCube (hA₂.isCompact.add hA₃.isCompact) (by norm_num)).sub hlim2).sub hlim3).div_const 2
  have hlimR : Tendsto (fun n =>
      s₁ ^ 2 * (volume (B₁ n)).toReal + s₂ ^ 2 * (volume (B₂ n)).toReal + s₃ ^ 2 * (volume (B₃ n)).toReal +
      2 * s₁ * s₂ * V2 (B₁ n) (B₂ n) + 2 * s₁ * s₃ * V2 (B₁ n) (B₃ n) + 2 * s₂ * s₃ * V2 (B₂ n) (B₃ n))
      atTop (𝓝 (s₁ ^ 2 * (volume A₁).toReal + s₂ ^ 2 * (volume A₂).toReal + s₃ ^ 2 * (volume A₃).toReal +
      2 * s₁ * s₂ * V2 A₁ A₂ + 2 * s₁ * s₃ * V2 A₁ A₃ + 2 * s₂ * s₃ * V2 A₂ A₃)) :=
    (((((tendsto_const_nhds.mul hlim1).add (tendsto_const_nhds.mul hlim2)).add
      (tendsto_const_nhds.mul hlim3)).add (tendsto_const_nhds.mul hlim12)).add
      (tendsto_const_nhds.mul hlim13)).add (tendsto_const_nhds.mul hlim23)
  exact tendsto_nhds_unique hlimL (hlimR.congr fun n => (hEq n).symm)

/-- 2-body specialization of `volume_rd2_minkowski3`. -/
theorem volume_rd2_minkowski2 {A B : Set (Rd 2)} (hA : HasHRep A) (hB : HasHRep B)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (volume (s • A + t • B)).toReal =
      s ^ 2 * (volume A).toReal + 2 * s * t * V2 A B + t ^ 2 * (volume B).toReal := by
  have h := volume_rd2_minkowski3 hA hB hA hs ht le_rfl
  have h0A : (0 : ℝ) • A = {0} := zero_smul_set_eq hA.nonempty
  simp only [h0A, add_zero_singleton, zero_pow (by norm_num : 2 ≠ 0), zero_mul, mul_zero,
    add_zero] at h
  linarith

/-- Nonnegativity of the 2D mixed area `V2 A B` for H-polytopes. -/
theorem V2_nonneg {A B : Set (Rd 2)} (hA : HasHRep A) (hB : HasHRep B) : 0 ≤ V2 A B := by
  obtain ⟨b, hb⟩ := hB.nonempty
  by_contra hneg
  push Not at hneg
  have hle : ∀ t : ℝ, 0 < t → 0 ≤ 2 * V2 A B + t * (volume B).toReal := by
    intro t ht
    have hsub : (t • b) +ᵥ A ⊆ A + t • B := by
      rintro _ ⟨a, ha, rfl⟩
      exact ⟨a, ha, t • b, ⟨b, hb, rfl⟩, by dsimp only [vadd_eq_add]; abel⟩
    have hvol : (volume A).toReal ≤ (volume (A + t • B)).toReal := by
      rw [← measure_vadd volume (t • b) A]
      exact ENNReal.toReal_mono
        (hA.isCompact.add (hB.isCompact.image (continuous_const_smul t))).measure_lt_top.ne
        (measure_mono hsub)
    have hexp := volume_rd2_minkowski2 hA hB zero_le_one ht.le
    rw [one_smul] at hexp
    have h1 : 0 ≤ t * (2 * V2 A B + t * (volume B).toReal) := by nlinarith
    exact nonneg_of_mul_nonneg_right h1 ht
  let t : ℝ := (-V2 A B) / ((volume B).toReal + 1)
  have ht : 0 < t := div_pos (by linarith) (by positivity)
  have h1 := hle t ht
  have h2 : t * (volume B).toReal ≤ -V2 A B := by
    dsimp only [t]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [ENNReal.toReal_nonneg (a := volume B)]
  linarith

/-! ### 3D Mixed Volume `V3` -/

/-- The 3D mixed volume of three subsets of `ℝ³`, defined via polarization (inclusion-exclusion)
and normalized so `V3 K K K = vol(K)`. -/
def V3 (K₁ K₂ K₃ : Set (Rd 3)) : ℝ :=
  ((volume (K₁ + K₂ + K₃)).toReal
    - (volume (K₁ + K₂)).toReal - (volume (K₁ + K₃)).toReal - (volume (K₂ + K₃)).toReal
    + (volume K₁).toReal + (volume K₂).toReal + (volume K₃).toReal) / 6

lemma V3_comm_12 (K₁ K₂ K₃ : Set (Rd 3)) : V3 K₁ K₂ K₃ = V3 K₂ K₁ K₃ := by
  simp only [V3, add_comm K₁ K₂]; ring

lemma V3_comm_23 (K₁ K₂ K₃ : Set (Rd 3)) : V3 K₁ K₂ K₃ = V3 K₁ K₃ K₂ := by
  simp only [V3, add_right_comm K₁ K₂ K₃, add_comm K₂ K₃]; ring

lemma V3_comm_13 (K₁ K₂ K₃ : Set (Rd 3)) : V3 K₁ K₂ K₃ = V3 K₃ K₂ K₁ := by
  rw [V3_comm_12, V3_comm_23, V3_comm_12]

lemma V3_vadd_1 (a : Rd 3) (K₁ K₂ K₃ : Set (Rd 3)) : V3 (a +ᵥ K₁) K₂ K₃ = V3 K₁ K₂ K₃ := by
  simp only [V3, vadd_add_assoc, measure_vadd]

lemma V3_vadd_2 (a : Rd 3) (K₁ K₂ K₃ : Set (Rd 3)) : V3 K₁ (a +ᵥ K₂) K₃ = V3 K₁ K₂ K₃ := by
  rw [V3_comm_12, V3_vadd_1, V3_comm_12]

lemma V3_vadd_3 (a : Rd 3) (K₁ K₂ K₃ : Set (Rd 3)) : V3 K₁ K₂ (a +ᵥ K₃) = V3 K₁ K₂ K₃ := by
  rw [V3_comm_13, V3_vadd_1, V3_comm_13]

lemma V3_self {K : Set (Rd 3)} (hKconv : Convex ℝ K) : V3 K K K = (volume K).toReal := by
  have h2 : K + K = (2 : ℝ) • K := by
    have := (Convex.add_smul hKconv (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) ≤ 1)).symm
    norm_num [one_smul] at this; exact this
  have h3 : K + K + K = (3 : ℝ) • K := by
    rw [h2]
    have := (Convex.add_smul hKconv (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) ≤ 1)).symm
    norm_num [one_smul] at this; exact this
  unfold V3
  rw [h3, h2]
  simp only [Measure.addHaar_smul, finrank_euclideanSpace_fin]
  norm_num [ENNReal.toReal_mul]
  ring

/-- **3-body 3D cubic Minkowski expansion** for H-polytopes with nonempty interior. -/
theorem volume_rd3_minkowski3 {K₁ K₂ K₃ : Set (Rd 3)}
    (hK₁ : HasHRep K₁) (hK₂ : HasHRep K₂) (hK₃ : HasHRep K₃)
    (hInt₁ : (interior K₁).Nonempty) (hInt₂ : (interior K₂).Nonempty) (hInt₃ : (interior K₃).Nonempty)
    {s₁ s₂ s₃ : ℝ} (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂) (hs₃ : 0 ≤ s₃) :
    (volume (s₁ • K₁ + s₂ • K₂ + s₃ • K₃)).toReal =
      s₁ ^ 3 * (volume K₁).toReal + s₂ ^ 3 * (volume K₂).toReal + s₃ ^ 3 * (volume K₃).toReal +
      3 * s₁ ^ 2 * s₂ * V3 K₁ K₁ K₂ + 3 * s₁ * s₂ ^ 2 * V3 K₁ K₂ K₂ +
      3 * s₁ ^ 2 * s₃ * V3 K₁ K₁ K₃ + 3 * s₁ * s₃ ^ 2 * V3 K₁ K₃ K₃ +
      3 * s₂ ^ 2 * s₃ * V3 K₂ K₂ K₃ + 3 * s₂ * s₃ ^ 2 * V3 K₂ K₃ K₃ +
      6 * s₁ * s₂ * s₃ * V3 K₁ K₂ K₃ := by
  obtain ⟨U, hSum⟩ := (hK₁.add hK₂).add hK₃
  let h₁ : {u // u ∈ U} → ℝ := fun u => supportFun K₁ u.1
  let h₂ : {u // u ∈ U} → ℝ := fun u => supportFun K₂ u.1
  let h₃ : {u // u ∈ U} → ℝ := fun u => supportFun K₃ u.1
  let f₁ : {u // u ∈ U} → ℝ := fun u => faceVol K₁ u.1 (hSum.2.2.1 u.1 u.2)
  let f₂ : {u // u ∈ U} → ℝ := fun u => faceVol K₂ u.1 (hSum.2.2.1 u.1 u.2)
  let f₃ : {u // u ∈ U} → ℝ := fun u => faceVol K₃ u.1 (hSum.2.2.1 u.1 u.2)
  let v₁₂ : {u // u ∈ U} → ℝ := fun u =>
    V2 (faceSlice K₁ u.1 (hSum.2.2.1 u.1 u.2)) (faceSlice K₂ u.1 (hSum.2.2.1 u.1 u.2))
  let v₁₃ : {u // u ∈ U} → ℝ := fun u =>
    V2 (faceSlice K₁ u.1 (hSum.2.2.1 u.1 u.2)) (faceSlice K₃ u.1 (hSum.2.2.1 u.1 u.2))
  let v₂₃ : {u // u ∈ U} → ℝ := fun u =>
    V2 (faceSlice K₂ u.1 (hSum.2.2.1 u.1 u.2)) (faceSlice K₃ u.1 (hSum.2.2.1 u.1 u.2))
  let c₁₁₁ := ∑ u ∈ U.attach, h₁ u * f₁ u
  let c₂₂₂ := ∑ u ∈ U.attach, h₂ u * f₂ u
  let c₃₃₃ := ∑ u ∈ U.attach, h₃ u * f₃ u
  let c₁₁₂ := ∑ u ∈ U.attach, (h₂ u * f₁ u + 2 * h₁ u * v₁₂ u)
  let c₁₂₂ := ∑ u ∈ U.attach, (h₁ u * f₂ u + 2 * h₂ u * v₁₂ u)
  let c₁₁₃ := ∑ u ∈ U.attach, (h₃ u * f₁ u + 2 * h₁ u * v₁₃ u)
  let c₁₃₃ := ∑ u ∈ U.attach, (h₁ u * f₃ u + 2 * h₃ u * v₁₃ u)
  let c₂₂₃ := ∑ u ∈ U.attach, (h₃ u * f₂ u + 2 * h₂ u * v₂₃ u)
  let c₂₃₃ := ∑ u ∈ U.attach, (h₂ u * f₃ u + 2 * h₃ u * v₂₃ u)
  let c₁₂₃ := ∑ u ∈ U.attach, (2 * h₁ u * v₂₃ u + 2 * h₂ u * v₁₃ u + 2 * h₃ u * v₁₂ u)
  have hpoly : ∀ (t₁ t₂ t₃ : ℝ), 0 ≤ t₁ → 0 ≤ t₂ → 0 ≤ t₃ →
      3 * (volume (t₁ • K₁ + t₂ • K₂ + t₃ • K₃)).toReal =
        t₁ ^ 3 * c₁₁₁ + t₂ ^ 3 * c₂₂₂ + t₃ ^ 3 * c₃₃₃ +
        t₁ ^ 2 * t₂ * c₁₁₂ + t₁ * t₂ ^ 2 * c₁₂₂ +
        t₁ ^ 2 * t₃ * c₁₁₃ + t₁ * t₃ ^ 2 * c₁₃₃ +
        t₂ ^ 2 * t₃ * c₂₂₃ + t₂ * t₃ ^ 2 * c₂₃₃ +
        t₁ * t₂ * t₃ * c₁₂₃ := by
    intro t₁ t₂ t₃ ht₁ ht₂ ht₃
    by_cases hzero : t₁ + t₂ + t₃ = 0
    · have h1 : t₁ = 0 := by linarith
      have h2 : t₂ = 0 := by linarith
      have h3 : t₃ = 0 := by linarith
      subst h1; subst h2; subst h3
      have hset : (0 : ℝ) • K₁ + (0 : ℝ) • K₂ + (0 : ℝ) • K₃ = {0} := by
        rw [zero_smul_set_eq hK₁.nonempty, zero_smul_set_eq hK₂.nonempty, zero_smul_set_eq hK₃.nonempty]
        ext x; simp
      rw [hset, measure_singleton]; simp
    · have hpos : 0 < t₁ + t₂ + t₃ := lt_of_le_of_ne (by linarith) (Ne.symm hzero)
      have hH := common_normals_minkowski3 hK₁ hK₂ hK₃ hInt₁ hInt₂ hInt₃ hSum ht₁ ht₂ ht₃ hpos
      have hI := minkowski3_int hK₁.nonempty hK₂.nonempty hK₃.nonempty hInt₁ hInt₂ hInt₃ ht₁ ht₂ ht₃ hpos
      have hpyr := volume_hPolytope_eq_sum_faceVol hH hI
      norm_num at hpyr
      rw [hpyr]
      have hterm : ∀ u : {u // u ∈ U},
          supportFun (t₁ • K₁ + t₂ • K₂ + t₃ • K₃) u.1 *
            faceVol (t₁ • K₁ + t₂ • K₂ + t₃ • K₃) u.1 (hH.2.2.1 u.1 u.2) =
          t₁ ^ 3 * (h₁ u * f₁ u) + t₂ ^ 3 * (h₂ u * f₂ u) + t₃ ^ 3 * (h₃ u * f₃ u) +
          t₁ ^ 2 * t₂ * (h₂ u * f₁ u + 2 * h₁ u * v₁₂ u) +
          t₁ * t₂ ^ 2 * (h₁ u * f₂ u + 2 * h₂ u * v₁₂ u) +
          t₁ ^ 2 * t₃ * (h₃ u * f₁ u + 2 * h₁ u * v₁₃ u) +
          t₁ * t₃ ^ 2 * (h₁ u * f₃ u + 2 * h₃ u * v₁₃ u) +
          t₂ ^ 2 * t₃ * (h₃ u * f₂ u + 2 * h₂ u * v₂₃ u) +
          t₂ * t₃ ^ 2 * (h₂ u * f₃ u + 2 * h₃ u * v₂₃ u) +
          t₁ * t₂ * t₃ * (2 * h₁ u * v₂₃ u + 2 * h₂ u * v₁₃ u + 2 * h₃ u * v₁₂ u) := by
        intro u
        let hu := hSum.2.2.1 u.1 u.2
        have hsc₁ : IsCompact (t₁ • K₁) := hK₁.isCompact.image (continuous_const_smul t₁)
        have hsc₂ : IsCompact (t₂ • K₂) := hK₂.isCompact.image (continuous_const_smul t₂)
        have hsc₃ : IsCompact (t₃ • K₃) := hK₃.isCompact.image (continuous_const_smul t₃)
        have hsup : supportFun (t₁ • K₁ + t₂ • K₂ + t₃ • K₃) u.1 =
            t₁ * h₁ u + t₂ * h₂ u + t₃ * h₃ u := by
          rw [supportFun_add (hsc₁.add hsc₂) (hK₁.nonempty.smul_set.add hK₂.nonempty.smul_set) hsc₃ hK₃.nonempty.smul_set,
            supportFun_add hsc₁ hK₁.nonempty.smul_set hsc₂ hK₂.nonempty.smul_set,
            supportFun_smul_nonneg hK₁.isCompact hK₁.nonempty ht₁,
            supportFun_smul_nonneg hK₂.isCompact hK₂.nonempty ht₂,
            supportFun_smul_nonneg hK₃.isCompact hK₃.nonempty ht₃]
        have hfv : faceVol (t₁ • K₁ + t₂ • K₂ + t₃ • K₃) u.1 hu =
            t₁ ^ 2 * f₁ u + t₂ ^ 2 * f₂ u + t₃ ^ 2 * f₃ u +
            2 * t₁ * t₂ * v₁₂ u + 2 * t₁ * t₃ * v₁₃ u + 2 * t₂ * t₃ * v₂₃ u := by
          simp only [faceVol, f₁, f₂, f₃, v₁₂, v₁₃, v₂₃]
          rw [faceSlice_minkowski3 hK₁.isCompact hK₁.nonempty hK₂.isCompact hK₂.nonempty
            hK₃.isCompact hK₃.nonempty ht₁ ht₂ ht₃ hu]
          exact volume_rd2_minkowski3 (hK₁.faceSlice hu) (hK₂.faceSlice hu)
            (hK₃.faceSlice hu) ht₁ ht₂ ht₃
        rw [hsup, hfv]
        ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
      rfl
  have h01 : (0 : ℝ) • K₁ = {0} := zero_smul_set_eq hK₁.nonempty
  have h02 : (0 : ℝ) • K₂ = {0} := zero_smul_set_eq hK₂.nonempty
  have h03 : (0 : ℝ) • K₃ = {0} := zero_smul_set_eq hK₃.nonempty
  have h2K₁ : (2 : ℝ) • K₁ = K₁ + K₁ := by
    have := Convex.add_smul hK₁.convex (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) ≤ 1)
    norm_num [one_smul] at this; exact this
  have h2K₂ : (2 : ℝ) • K₂ = K₂ + K₂ := by
    have := Convex.add_smul hK₂.convex (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) ≤ 1)
    norm_num [one_smul] at this; exact this
  have h2K₃ : (2 : ℝ) • K₃ = K₃ + K₃ := by
    have := Convex.add_smul hK₃.convex (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) ≤ 1)
    norm_num [one_smul] at this; exact this
  -- Evaluate at integer triples to identify every coefficient with `V3`.
  have e100 := hpoly 1 0 0 zero_le_one le_rfl le_rfl
  have e010 := hpoly 0 1 0 le_rfl zero_le_one le_rfl
  have e001 := hpoly 0 0 1 le_rfl le_rfl zero_le_one
  have e200 := hpoly 2 0 0 (by norm_num) le_rfl le_rfl
  have e020 := hpoly 0 2 0 le_rfl (by norm_num) le_rfl
  have e002 := hpoly 0 0 2 le_rfl le_rfl (by norm_num)
  have e110 := hpoly 1 1 0 zero_le_one zero_le_one le_rfl
  have e210 := hpoly 2 1 0 (by norm_num) zero_le_one le_rfl
  have e120 := hpoly 1 2 0 zero_le_one (by norm_num) le_rfl
  have e101 := hpoly 1 0 1 zero_le_one le_rfl zero_le_one
  have e201 := hpoly 2 0 1 (by norm_num) le_rfl zero_le_one
  have e102 := hpoly 1 0 2 zero_le_one le_rfl (by norm_num)
  have e011 := hpoly 0 1 1 le_rfl zero_le_one zero_le_one
  have e021 := hpoly 0 2 1 le_rfl (by norm_num) zero_le_one
  have e012 := hpoly 0 1 2 le_rfl zero_le_one (by norm_num)
  have e111 := hpoly 1 1 1 zero_le_one zero_le_one zero_le_one
  have es := hpoly s₁ s₂ s₃ hs₁ hs₂ hs₃
  simp only [one_smul, h01, h02, h03, h2K₁, h2K₂, h2K₃, add_zero_singleton, zero_singleton_add] at e100 e010 e001 e200 e020 e002 e110 e210 e120 e101 e201 e102 e011 e021 e012 e111
  have h120' : K₁ + (K₂ + K₂) = K₂ + K₂ + K₁ := by rw [add_comm]
  have h102' : K₁ + (K₃ + K₃) = K₃ + K₃ + K₁ := by rw [add_comm]
  have h012' : K₂ + (K₃ + K₃) = K₃ + K₃ + K₂ := by rw [add_comm]
  rw [h120'] at e120
  rw [h102'] at e102
  rw [h012'] at e012
  have hc111 : c₁₁₁ = 3 * (volume K₁).toReal := by linarith
  have hc222 : c₂₂₂ = 3 * (volume K₂).toReal := by linarith
  have hc333 : c₃₃₃ = 3 * (volume K₃).toReal := by linarith
  have hc112 : c₁₁₂ = 9 * V3 K₁ K₁ K₂ := by simp only [V3]; linarith
  have hc122 : c₁₂₂ = 9 * V3 K₁ K₂ K₂ := by
    rw [V3_comm_13]; simp only [V3]; rw [add_comm K₂ K₁]; linarith
  have hc113 : c₁₁₃ = 9 * V3 K₁ K₁ K₃ := by simp only [V3]; linarith
  have hc133 : c₁₃₃ = 9 * V3 K₁ K₃ K₃ := by
    rw [V3_comm_13]; simp only [V3]; rw [add_comm K₃ K₁]; linarith
  have hc223 : c₂₂₃ = 9 * V3 K₂ K₂ K₃ := by simp only [V3]; linarith
  have hc233 : c₂₃₃ = 9 * V3 K₂ K₃ K₃ := by
    rw [V3_comm_13]; simp only [V3]; rw [add_comm K₃ K₂]; linarith
  have hc123 : c₁₂₃ = 18 * V3 K₁ K₂ K₃ := by simp only [V3]; linarith
  rw [hc111, hc222, hc333, hc112, hc122, hc113, hc133, hc223, hc233, hc123] at es
  linarith

/-- 2-body specialization of `common_normals_minkowski3`: if `U` defines `K₁ + K₂`, then `U`
defines `s₁ • K₁ + s₂ • K₂` for all `s₁, s₂ ≥ 0` with `s₁ + s₂ > 0`. -/
lemma common_normals_minkowski2 {d : ℕ} {U : Finset (Rd (d + 1))} {K₁ K₂ : Set (Rd (d + 1))}
    (hK₁ : HasHRep K₁) (hK₂ : HasHRep K₂)
    (hInt₁ : (interior K₁).Nonempty) (hInt₂ : (interior K₂).Nonempty)
    (hSum : IsHPolytope U (K₁ + K₂))
    {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂) (hpos : 0 < s₁ + s₂) :
    IsHPolytope U (s₁ • K₁ + s₂ • K₂) := by
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  have hK₁h : HasHRep ((1 / 2 : ℝ) • K₁) := hK₁.smul hhalf
  have hInt₁h : (interior ((1 / 2 : ℝ) • K₁)).Nonempty := smul_nonempty_interior hInt₁ hhalf
  have heqSum : (1 / 2 : ℝ) • K₁ + (1 / 2 : ℝ) • K₁ + K₂ = K₁ + K₂ := by
    have h1 : (1 / 2 : ℝ) • K₁ + (1 / 2 : ℝ) • K₁ = K₁ := by
      rw [(Convex.add_smul hK₁.convex hhalf.le hhalf.le).symm]; norm_num
    rw [h1]
  have heqS : s₁ • ((1 / 2 : ℝ) • K₁) + s₁ • ((1 / 2 : ℝ) • K₁) + s₂ • K₂ = s₁ • K₁ + s₂ • K₂ := by
    have h1 : s₁ • ((1 / 2 : ℝ) • K₁) + s₁ • ((1 / 2 : ℝ) • K₁) = s₁ • K₁ := by
      simp_rw [smul_smul]
      rw [(Convex.add_smul hK₁.convex (mul_nonneg hs₁ hhalf.le) (mul_nonneg hs₁ hhalf.le)).symm]
      congr 1; ring
    rw [h1]
  rw [← heqS]
  exact common_normals_minkowski3 hK₁h hK₁h hK₂ hInt₁h hInt₁h hInt₂
    (heqSum.symm ▸ hSum) hs₁ hs₁ hs₂ (by linarith)

/-- **Face-sum representation of `V3`**: if `U` defines `K₁ + K₂` (with nonempty interiors),
then for every `HasHRep` polytope `K₃` with nonempty interior,
`3 * V3 K₁ K₂ K₃ = ∑ u ∈ U, supportFun K₃ u * V2 (faceSlice K₁ u) (faceSlice K₂ u)`. -/
theorem V3_eq_sum_V2 {U : Finset (Rd 3)} {K₁ K₂ K₃ : Set (Rd 3)}
    (hK₁ : HasHRep K₁) (hK₂ : HasHRep K₂) (hK₃ : HasHRep K₃)
    (hInt₁ : (interior K₁).Nonempty) (hInt₂ : (interior K₂).Nonempty) (hInt₃ : (interior K₃).Nonempty)
    (hSum : IsHPolytope U (K₁ + K₂)) :
    3 * V3 K₁ K₂ K₃ =
      ∑ u ∈ U.attach, supportFun K₃ u.1 *
        V2 (faceSlice K₁ u.1 (hSum.2.2.1 u.1 u.2)) (faceSlice K₂ u.1 (hSum.2.2.1 u.1 u.2)) := by
  have hquad : ∀ (s₁ s₂ : ℝ), 0 < s₁ → 0 < s₂ →
      3 * s₁ ^ 2 * V3 K₁ K₁ K₃ + 6 * s₁ * s₂ * V3 K₁ K₂ K₃ + 3 * s₂ ^ 2 * V3 K₂ K₂ K₃ =
        s₁ ^ 2 * (∑ u ∈ U.attach, supportFun K₃ u.1 * faceVol K₁ u.1 (hSum.2.2.1 u.1 u.2)) +
        2 * s₁ * s₂ * (∑ u ∈ U.attach, supportFun K₃ u.1 *
          V2 (faceSlice K₁ u.1 (hSum.2.2.1 u.1 u.2)) (faceSlice K₂ u.1 (hSum.2.2.1 u.1 u.2))) +
        s₂ ^ 2 * (∑ u ∈ U.attach, supportFun K₃ u.1 * faceVol K₂ u.1 (hSum.2.2.1 u.1 u.2)) := by
    intro s₁ s₂ hs₁ hs₂
    let A := s₁ • K₁ + s₂ • K₂
    have hA : IsHPolytope U A := common_normals_minkowski2 hK₁ hK₂ hInt₁ hInt₂ hSum hs₁.le hs₂.le (by linarith)
    have hAint : (interior A).Nonempty :=
      add_nonempty_interior (smul_nonempty_interior hInt₁ hs₁) hK₂.nonempty.smul_set
    have hlim₁ := tendsto_volume_add_smul_sub_div hA hAint hK₃.isCompact hK₃.convex hK₃.nonempty
    -- Compute the same right derivative from the 3D cubic expansion of `vol(s₁•K₁ + s₂•K₂ + t•K₃)`.
    have h0K₃ : (0 : ℝ) • K₃ = {0} := zero_smul_set_eq hK₃.nonempty
    have hvolA : (volume A).toReal =
        s₁ ^ 3 * (volume K₁).toReal + s₂ ^ 3 * (volume K₂).toReal +
        3 * s₁ ^ 2 * s₂ * V3 K₁ K₁ K₂ + 3 * s₁ * s₂ ^ 2 * V3 K₁ K₂ K₂ := by
      have h := volume_rd3_minkowski3 hK₁ hK₂ hK₃ hInt₁ hInt₂ hInt₃ hs₁.le hs₂.le le_rfl
      simp only [h0K₃, add_zero_singleton, zero_pow (by norm_num : 3 ≠ 0),
        zero_pow (by norm_num : 2 ≠ 0), zero_mul, mul_zero, add_zero] at h
      exact h
    let c₁ : ℝ := 3 * s₁ ^ 2 * V3 K₁ K₁ K₃ + 6 * s₁ * s₂ * V3 K₁ K₂ K₃ + 3 * s₂ ^ 2 * V3 K₂ K₂ K₃
    let c₂ : ℝ := 3 * s₁ * V3 K₁ K₃ K₃ + 3 * s₂ * V3 K₂ K₃ K₃
    let c₃ : ℝ := (volume K₃).toReal
    have hlim₂ : Tendsto (fun t : ℝ => ((volume (A + t • K₃)).toReal - (volume A).toReal) / t)
        (𝓝[>] 0) (𝓝 c₁) := by
      have hpoly_lim : Tendsto (fun t : ℝ => c₁ + t * c₂ + t ^ 2 * c₃) (𝓝[>] 0) (𝓝 c₁) := by
        have hcont : Continuous (fun t : ℝ => c₁ + t * c₂ + t ^ 2 * c₃) := by fun_prop
        have h0 := (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
        simpa using h0
      refine hpoly_lim.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      have h := volume_rd3_minkowski3 hK₁ hK₂ hK₃ hInt₁ hInt₂ hInt₃ hs₁.le hs₂.le ht.le
      change c₁ + t * c₂ + t ^ 2 * c₃ = ((volume (s₁ • K₁ + s₂ • K₂ + t • K₃)).toReal - (volume A).toReal) / t
      rw [h, hvolA]
      field_simp [ht.ne']
      dsimp only [c₁, c₂, c₃]
      ring
    have heq := tendsto_nhds_unique hlim₂ hlim₁
    -- Expand `faceVol (s₁•K₁ + s₂•K₂) u` via `volume_rd2_minkowski2`.
    have hsum_eq : ∑ u ∈ U.attach, supportFun K₃ u.1 * faceVol A u.1 (hA.2.2.1 u.1 u.2) =
        s₁ ^ 2 * (∑ u ∈ U.attach, supportFun K₃ u.1 * faceVol K₁ u.1 (hSum.2.2.1 u.1 u.2)) +
        2 * s₁ * s₂ * (∑ u ∈ U.attach, supportFun K₃ u.1 *
          V2 (faceSlice K₁ u.1 (hSum.2.2.1 u.1 u.2)) (faceSlice K₂ u.1 (hSum.2.2.1 u.1 u.2))) +
        s₂ ^ 2 * (∑ u ∈ U.attach, supportFun K₃ u.1 * faceVol K₂ u.1 (hSum.2.2.1 u.1 u.2)) := by
      have hterm : ∀ u : {u // u ∈ U},
          supportFun K₃ u.1 * faceVol A u.1 (hA.2.2.1 u.1 u.2) =
            s₁ ^ 2 * (supportFun K₃ u.1 * faceVol K₁ u.1 (hSum.2.2.1 u.1 u.2)) +
            2 * s₁ * s₂ * (supportFun K₃ u.1 *
              V2 (faceSlice K₁ u.1 (hSum.2.2.1 u.1 u.2)) (faceSlice K₂ u.1 (hSum.2.2.1 u.1 u.2))) +
            s₂ ^ 2 * (supportFun K₃ u.1 * faceVol K₂ u.1 (hSum.2.2.1 u.1 u.2)) := by
        intro u
        let hu := hSum.2.2.1 u.1 u.2
        have hfv : faceVol A u.1 hu =
            s₁ ^ 2 * faceVol K₁ u.1 hu +
            2 * s₁ * s₂ * V2 (faceSlice K₁ u.1 hu) (faceSlice K₂ u.1 hu) +
            s₂ ^ 2 * faceVol K₂ u.1 hu := by
          simp only [faceVol, A]
          rw [faceSlice_add (hK₁.isCompact.smul s₁) hK₁.nonempty.smul_set
              (hK₂.isCompact.smul s₂) hK₂.nonempty.smul_set hu,
            faceSlice_smul hK₁.isCompact hK₁.nonempty hs₁ hu,
            faceSlice_smul hK₂.isCompact hK₂.nonempty hs₂ hu]
          exact volume_rd2_minkowski2 (hK₁.faceSlice hu) (hK₂.faceSlice hu) hs₁.le hs₂.le
        rw [hfv]; ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsum_eq] at heq
    exact heq
  have h11 := hquad 1 1 zero_lt_one zero_lt_one
  have h21 := hquad 2 1 (by norm_num) zero_lt_one
  have h12 := hquad 1 2 zero_lt_one (by norm_num)
  linarith

/-- Diagonal face-sum formula: `3 * V3 A A K = ∑ u ∈ U, supportFun K u * faceVol A u`. -/
theorem V3_diag_eq_sum_faceVol {U : Finset (Rd 3)} {A K : Set (Rd 3)}
    (hA : IsHPolytope U A) (hAint : (interior A).Nonempty)
    (hK : HasHRep K) (hKint : (interior K).Nonempty) :
    3 * V3 A A K = ∑ u ∈ U.attach, supportFun K u.1 * faceVol A u.1 (hA.2.2.1 u.1 u.2) := by
  have h2A : A + A = (2 : ℝ) • A := by
    have := (Convex.add_smul hA.convex (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) ≤ 1)).symm
    norm_num [one_smul] at this; exact this
  have hSum : IsHPolytope U (A + A) := by
    rw [h2A]; exact hA.smul (by norm_num : (0 : ℝ) < 2)
  have h := V3_eq_sum_V2 ⟨U, hA⟩ ⟨U, hA⟩ hK hAint hAint hKint hSum
  rw [h]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [V2_self (faceSlice_convex hA.convex (hA.2.2.1 u.1 u.2))]
  rfl

/-- Additivity of `V3` in the third argument (for H-polytopes with nonempty interior). -/
theorem V3_add_right {K₁ K₂ A B : Set (Rd 3)}
    (hK₁ : HasHRep K₁) (hK₂ : HasHRep K₂) (hA : HasHRep A) (hB : HasHRep B)
    (hInt₁ : (interior K₁).Nonempty) (hInt₂ : (interior K₂).Nonempty)
    (hIntA : (interior A).Nonempty) (hIntB : (interior B).Nonempty) :
    V3 K₁ K₂ (A + B) = V3 K₁ K₂ A + V3 K₁ K₂ B := by
  obtain ⟨U, hSum⟩ := hK₁.add hK₂
  have hAB := V3_eq_sum_V2 hK₁ hK₂ (hA.add hB) hInt₁ hInt₂
    (add_nonempty_interior hIntA hB.nonempty) hSum
  have hA' := V3_eq_sum_V2 hK₁ hK₂ hA hInt₁ hInt₂ hIntA hSum
  have hB' := V3_eq_sum_V2 hK₁ hK₂ hB hInt₁ hInt₂ hIntB hSum
  have hsum : ∑ u ∈ U.attach, supportFun (A + B) u.1 *
        V2 (faceSlice K₁ u.1 (hSum.2.2.1 u.1 u.2)) (faceSlice K₂ u.1 (hSum.2.2.1 u.1 u.2)) =
      (∑ u ∈ U.attach, supportFun A u.1 *
        V2 (faceSlice K₁ u.1 (hSum.2.2.1 u.1 u.2)) (faceSlice K₂ u.1 (hSum.2.2.1 u.1 u.2))) +
      (∑ u ∈ U.attach, supportFun B u.1 *
        V2 (faceSlice K₁ u.1 (hSum.2.2.1 u.1 u.2)) (faceSlice K₂ u.1 (hSum.2.2.1 u.1 u.2))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [supportFun_add hA.isCompact hA.nonempty hB.isCompact hB.nonempty]; ring
  linarith

/-- Positive homogeneity of `V3` in the third argument (for H-polytopes with nonempty interior). -/
theorem V3_smul_right {K₁ K₂ A : Set (Rd 3)}
    (hK₁ : HasHRep K₁) (hK₂ : HasHRep K₂) (hA : HasHRep A)
    (hInt₁ : (interior K₁).Nonempty) (hInt₂ : (interior K₂).Nonempty) (hIntA : (interior A).Nonempty)
    {c : ℝ} (hc : 0 < c) :
    V3 K₁ K₂ (c • A) = c * V3 K₁ K₂ A := by
  obtain ⟨U, hSum⟩ := hK₁.add hK₂
  have hcA := V3_eq_sum_V2 hK₁ hK₂ (hA.smul hc) hInt₁ hInt₂ (smul_nonempty_interior hIntA hc) hSum
  have hA' := V3_eq_sum_V2 hK₁ hK₂ hA hInt₁ hInt₂ hIntA hSum
  have hsum : ∑ u ∈ U.attach, supportFun (c • A) u.1 *
        V2 (faceSlice K₁ u.1 (hSum.2.2.1 u.1 u.2)) (faceSlice K₂ u.1 (hSum.2.2.1 u.1 u.2)) =
      c * ∑ u ∈ U.attach, supportFun A u.1 *
        V2 (faceSlice K₁ u.1 (hSum.2.2.1 u.1 u.2)) (faceSlice K₂ u.1 (hSum.2.2.1 u.1 u.2)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [supportFun_smul hA.isCompact hA.nonempty hc.le]; ring
  nlinarith

/-- Monotonicity of `V3` in the third argument (for H-polytopes with nonempty interior). -/
theorem V3_mono_right {K₁ K₂ A B : Set (Rd 3)}
    (hK₁ : HasHRep K₁) (hK₂ : HasHRep K₂) (hA : HasHRep A) (hB : HasHRep B)
    (hInt₁ : (interior K₁).Nonempty) (hInt₂ : (interior K₂).Nonempty)
    (hIntA : (interior A).Nonempty) (hIntB : (interior B).Nonempty)
    (hsub : A ⊆ B) :
    V3 K₁ K₂ A ≤ V3 K₁ K₂ B := by
  obtain ⟨U, hSum⟩ := hK₁.add hK₂
  have hA' := V3_eq_sum_V2 hK₁ hK₂ hA hInt₁ hInt₂ hIntA hSum
  have hB' := V3_eq_sum_V2 hK₁ hK₂ hB hInt₁ hInt₂ hIntB hSum
  have hle : ∑ u ∈ U.attach, supportFun A u.1 *
        V2 (faceSlice K₁ u.1 (hSum.2.2.1 u.1 u.2)) (faceSlice K₂ u.1 (hSum.2.2.1 u.1 u.2)) ≤
      ∑ u ∈ U.attach, supportFun B u.1 *
        V2 (faceSlice K₁ u.1 (hSum.2.2.1 u.1 u.2)) (faceSlice K₂ u.1 (hSum.2.2.1 u.1 u.2)) := by
    refine Finset.sum_le_sum fun u _ => ?_
    have hv := V2_nonneg (hK₁.faceSlice (hSum.2.2.1 u.1 u.2))
      (hK₂.faceSlice (hSum.2.2.1 u.1 u.2))
    exact mul_le_mul_of_nonneg_right (supportFun_mono hB.isCompact hA.nonempty hsub u.1) hv
  linarith

/-! ### Standard 3-simplex volume (`1/6`) and linear-isometry invariance of `faceVol` -/

/-- The standard 3-simplex `{ x : Rd 3 | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 0 ≤ x 2 ∧ x 0 + x 1 + x 2 ≤ 1 }`. -/
def stdSimplex3 : Set (Rd 3) :=
  { x | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 0 ≤ x 2 ∧ x 0 + x 1 + x 2 ≤ 1 }

private lemma sliceEquiv_e0_symm_succ {d : ℕ} (t : ℝ) (y : Rd d) (i : Fin d) :
    ((sliceEquiv (e0 d) (norm_e0 d)).symm (t, y)) i.succ = -(y i) := by
  have h1 : ∀ z : Rd (d + 1), (alignToE0 (e0 d) (norm_e0 d) z) i.succ = -(z i.succ) := by
    intro z
    have hne : e0 d + e0 d ≠ 0 := by
      intro h0
      have := congrArg (fun v : Rd (d + 1) => v 0) h0
      simp [e0] at this
    dsimp only [alignToE0]
    rw [dif_neg hne]
    simp [halfTurnD, e0]
  have h2 := congrArg (fun p => p.2 i) ((sliceEquiv (e0 d) (norm_e0 d)).apply_symm_apply (t, y))
  rw [sliceEquiv_snd_apply, h1] at h2
  linarith

private lemma volume_neg_set {d : ℕ} (S : Set (Rd d)) : volume (-S) = volume S := by
  let N := LinearIsometryEquiv.neg ℝ (E := Rd d)
  have hpre : (N.toHomeomorph.toMeasurableEquiv) ⁻¹' S = -S := by ext x; simp [N]
  rw [← hpre]
  exact N.measurePreserving.measure_preimage_equiv S

/-- The 3D Lebesgue volume of the standard 3-simplex is `1 / 6`. -/
theorem volume_stdSimplex3 : (volume stdSimplex3).toReal = 1 / 6 := by
  -- Map `Rd 3` measure-preservingly to `ℝ × (ℝ × ℝ)` via `sliceEquiv (e0 2)` and `sliceEquiv (e0 1)`.
  have hmeas3 : MeasurableSet stdSimplex3 := by
    have h0 : IsClosed { x : Rd 3 | 0 ≤ x 0 } := isClosed_le continuous_const (PiLp.continuous_apply 2 _ 0)
    have h1 : IsClosed { x : Rd 3 | 0 ≤ x 1 } := isClosed_le continuous_const (PiLp.continuous_apply 2 _ 1)
    have h2 : IsClosed { x : Rd 3 | 0 ≤ x 2 } := isClosed_le continuous_const (PiLp.continuous_apply 2 _ 2)
    have h3 : IsClosed { x : Rd 3 | x 0 + x 1 + x 2 ≤ 1 } :=
      isClosed_le (((PiLp.continuous_apply 2 _ 0).add (PiLp.continuous_apply 2 _ 1)).add
        (PiLp.continuous_apply 2 _ 2)) continuous_const
    have heq : stdSimplex3 = { x : Rd 3 | 0 ≤ x 0 } ∩ ({ x : Rd 3 | 0 ≤ x 1 } ∩
        ({ x : Rd 3 | 0 ≤ x 2 } ∩ { x : Rd 3 | x 0 + x 1 + x 2 ≤ 1 })) := by ext x; simp [stdSimplex3]
    rw [heq]; exact (h0.inter (h1.inter (h2.inter h3))).measurableSet
  rw [volume_eq_lintegral_slices (norm_e0 2) hmeas3]
  have hinner : ∀ x : ℝ,
      volume { y : Rd 2 | (sliceEquiv (e0 2) (norm_e0 2)).symm (x, y) ∈ stdSimplex3 } =
        if x ∈ Set.Icc (0 : ℝ) 1 then ENNReal.ofReal ((1 - x) ^ 2 / 2) else 0 := by
    intro x
    let S2 : Set (Rd 2) := { y : Rd 2 | (sliceEquiv (e0 2) (norm_e0 2)).symm (x, y) ∈ stdSimplex3 }
    have hS2_eq : S2 = -{ y : Rd 2 | 0 ≤ x ∧ 0 ≤ y 0 ∧ 0 ≤ y 1 ∧ x + y 0 + y 1 ≤ 1 } := by
      ext y
      simp only [S2, stdSimplex3, Set.mem_neg, Set.mem_setOf_eq, PiLp.neg_apply]
      have h0 : ((sliceEquiv (e0 2) (norm_e0 2)).symm (x, y)) 0 = x := by
        rw [← inner_e0_left, sliceEquiv_symm_inner]
      have h1 : ((sliceEquiv (e0 2) (norm_e0 2)).symm (x, y)) 1 = -(y 0) :=
        sliceEquiv_e0_symm_succ x y 0
      have h2 : ((sliceEquiv (e0 2) (norm_e0 2)).symm (x, y)) 2 = -(y 1) :=
        sliceEquiv_e0_symm_succ x y 1
      rw [h0, h1, h2]
    change volume S2 = _
    rw [hS2_eq, volume_neg_set]
    split_ifs with hx
    · have hmeas2 : MeasurableSet { y : Rd 2 | 0 ≤ x ∧ 0 ≤ y 0 ∧ 0 ≤ y 1 ∧ x + y 0 + y 1 ≤ 1 } := by
        have ha : IsClosed { y : Rd 2 | 0 ≤ y 0 } := isClosed_le continuous_const (PiLp.continuous_apply 2 _ 0)
        have hb : IsClosed { y : Rd 2 | 0 ≤ y 1 } := isClosed_le continuous_const (PiLp.continuous_apply 2 _ 1)
        have hc : IsClosed { y : Rd 2 | x + y 0 + y 1 ≤ 1 } :=
          isClosed_le ((continuous_const.add (PiLp.continuous_apply 2 _ 0)).add
            (PiLp.continuous_apply 2 _ 1)) continuous_const
        have heq : { y : Rd 2 | 0 ≤ x ∧ 0 ≤ y 0 ∧ 0 ≤ y 1 ∧ x + y 0 + y 1 ≤ 1 } =
            { y : Rd 2 | 0 ≤ y 0 } ∩ ({ y : Rd 2 | 0 ≤ y 1 } ∩ { y : Rd 2 | x + y 0 + y 1 ≤ 1 }) := by
          ext y; simp [hx.1]
        rw [heq]; exact (ha.inter (hb.inter hc)).measurableSet
      rw [volume_eq_lintegral_slices (norm_e0 1) hmeas2]
      have hslice1 : ∀ t : ℝ,
          volume { z : Rd 1 | (sliceEquiv (e0 1) (norm_e0 1)).symm (t, z) ∈
            { y : Rd 2 | 0 ≤ x ∧ 0 ≤ y 0 ∧ 0 ≤ y 1 ∧ x + y 0 + y 1 ≤ 1 } } =
          (Set.Icc (0 : ℝ) (1 - x)).indicator (fun t => ENNReal.ofReal (1 - x - t)) t := by
        intro t
        have heq1 : { z : Rd 1 | (sliceEquiv (e0 1) (norm_e0 1)).symm (t, z) ∈
              { y : Rd 2 | 0 ≤ x ∧ 0 ≤ y 0 ∧ 0 ≤ y 1 ∧ x + y 0 + y 1 ≤ 1 } } =
            -{ z : Rd 1 | 0 ≤ x ∧ 0 ≤ t ∧ 0 ≤ z 0 ∧ x + t + z 0 ≤ 1 } := by
          ext z; simp only [Set.mem_neg, Set.mem_setOf_eq, PiLp.neg_apply]
          have h0 : ((sliceEquiv (e0 1) (norm_e0 1)).symm (t, z)) 0 = t := by
            rw [← inner_e0_left, sliceEquiv_symm_inner]
          have h1 : ((sliceEquiv (e0 1) (norm_e0 1)).symm (t, z)) 1 = -(z 0) :=
            sliceEquiv_e0_symm_succ t z 0
          rw [h0, h1]
        rw [heq1, volume_neg_set, volume_rd1_eq_coord0_image, Set.indicator_apply]
        split_ifs with ht
        · have himg : coord0Equiv '' { z : Rd 1 | 0 ≤ x ∧ 0 ≤ t ∧ 0 ≤ z 0 ∧ x + t + z 0 ≤ 1 } =
              Set.Icc (0 : ℝ) (1 - x - t) := by
            ext u
            constructor
            · rintro ⟨z, ⟨_, _, hz0, hsum⟩, rfl⟩
              rw [coord0Equiv_apply]; exact ⟨hz0, by linarith⟩
            · rintro ⟨hu0, hu1⟩
              refine ⟨WithLp.toLp 2 (fun _ : Fin 1 => u), ⟨hx.1, ht.1, hu0, by linarith⟩, rfl⟩
          rw [himg, Real.volume_Icc, sub_zero]
        · have hemp : { z : Rd 1 | 0 ≤ x ∧ 0 ≤ t ∧ 0 ≤ z 0 ∧ x + t + z 0 ≤ 1 } = ∅ := by
            ext z; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
            rintro ⟨_, ht0, hz0, hsum⟩
            exact ht ⟨ht0, by linarith⟩
          rw [hemp, Set.image_empty, measure_empty]
      simp_rw [hslice1, lintegral_indicator measurableSet_Icc]
      have hcont : ContinuousOn (fun t : ℝ => 1 - x - t) (Set.Icc 0 (1 - x)) := by fun_prop
      have hnn : ∀ t ∈ Set.Icc (0 : ℝ) (1 - x), 0 ≤ 1 - x - t := fun t ht => by linarith [ht.2]
      rw [← ofReal_integral_eq_lintegral_ofReal hcont.integrableOn_Icc
        (ae_restrict_of_forall_mem measurableSet_Icc hnn)]
      congr 1
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith [hx.2])]
      have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) (1 - x),
          HasDerivAt (fun s : ℝ => -(1 - x - s) ^ 2 / 2) (1 - x - t) t := by
        intro t _
        have h1 : HasDerivAt (fun s : ℝ => 1 - x - s) (-1) t :=
          HasDerivAt.const_sub (1 - x) (hasDerivAt_id t)
        have h2 := ((HasDerivAt.pow h1 2).neg).div_const 2
        exact h2.congr_deriv (by ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((by fun_prop : Continuous (fun t : ℝ => 1 - x - t)).intervalIntegrable _ _)]
      ring
    · have hemp : { y : Rd 2 | 0 ≤ x ∧ 0 ≤ y 0 ∧ 0 ≤ y 1 ∧ x + y 0 + y 1 ≤ 1 } = ∅ := by
        ext y; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨hx0, hy0, hy1, hsum⟩
        exact hx ⟨hx0, by linarith⟩
      rw [hemp, measure_empty]
  simp_rw [hinner]
  have hind : (fun x : ℝ => if x ∈ Set.Icc (0 : ℝ) 1 then ENNReal.ofReal ((1 - x) ^ 2 / 2) else 0) =
      (Set.Icc (0 : ℝ) 1).indicator (fun x => ENNReal.ofReal ((1 - x) ^ 2 / 2)) := by
    ext x; simp [Set.indicator_apply]
  rw [hind, lintegral_indicator measurableSet_Icc]
  have hcont : ContinuousOn (fun x : ℝ => (1 - x) ^ 2 / 2) (Set.Icc 0 1) := by fun_prop
  have hnn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ (1 - x) ^ 2 / 2 := fun x _ => by positivity
  rw [← ofReal_integral_eq_lintegral_ofReal hcont.integrableOn_Icc
    (ae_restrict_of_forall_mem measurableSet_Icc hnn),
    ENNReal.toReal_ofReal (integral_nonneg fun x => by positivity)]
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ => -(1 - s) ^ 3 / 6) ((1 - x) ^ 2 / 2) x := by
    intro x _
    have h1 : HasDerivAt (fun s : ℝ => 1 - s) (-1) x :=
      HasDerivAt.const_sub (1 : ℝ) (hasDerivAt_id x)
    have h2 := ((HasDerivAt.pow h1 3).neg).div_const 6
    exact h2.congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous (fun x : ℝ => (1 - x) ^ 2 / 2)).intervalIntegrable _ _)]
  norm_num

/-- `faceVol` is invariant under linear isometries `T : Rd (d + 1) ≃ₗᵢ[ℝ] Rd (d + 1)`. -/
theorem faceVol_linearIsometryEquiv {d : ℕ} (T : Rd (d + 1) ≃ₗᵢ[ℝ] Rd (d + 1))
    (A : Set (Rd (d + 1))) {u : Rd (d + 1)} (hu : ‖u‖ = 1) :
    faceVol (T '' A) (T u) (by rw [T.norm_map, hu]) = faceVol A u hu := by
  let hv : ‖T u‖ = 1 := by rw [T.norm_map, hu]
  have hsup : supportFun (T '' A) (T u) = supportFun A u := by
    simp only [supportFun]
    congr 1; ext r; constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨a, ha, (T.inner_map_map u a).symm⟩
    · rintro ⟨a, ha, rfl⟩; exact ⟨T a, ⟨a, ha, rfl⟩, T.inner_map_map u a⟩
  -- Build the induced linear isometry `S : Rd d ≃ₗᵢ[ℝ] Rd d` on the orthogonal slice.
  let f : Rd d →ₗ[ℝ] Rd d :=
    { toFun := fun y => (sliceEquiv (T u) hv (T ((sliceEquiv u hu).symm (0, y)))).2
      map_add' := fun y₁ y₂ => by
        have h1 : (sliceEquiv u hu).symm (0, y₁ + y₂) =
            (sliceEquiv u hu).symm (0, y₁) + (sliceEquiv u hu).symm (0, y₂) := by
          rw [← sliceEquiv_symm_add]; simp
        rw [h1, map_add, sliceEquiv_add]
      map_smul' := fun c y => by
        have h1 : (sliceEquiv u hu).symm (0, c • y) = c • (sliceEquiv u hu).symm (0, y) := by
          rw [← sliceEquiv_symm_smul]; simp
        rw [h1, map_smul, sliceEquiv_smul]; rfl }
  have hf_norm : ∀ y : Rd d, ‖f y‖ = ‖y‖ := by
    intro y
    have hsq : ‖f y‖ ^ 2 = ‖y‖ ^ 2 := by
      let z := (sliceEquiv u hu).symm (0, y)
      have hz0 : ⟪u, z⟫ = 0 := sliceEquiv_symm_inner hu 0 y
      have hTz0 : ⟪T u, T z⟫ = 0 := by rw [T.inner_map_map, hz0]
      have hnorm_z : ‖z‖ ^ 2 = ‖y‖ ^ 2 := by
        rw [← (alignToE0 u hu).norm_map z, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ]
        have ha0 : (alignToE0 u hu z) 0 = 0 := by
          rw [← inner_e0_left, ← alignToE0_apply_self hu, LinearIsometryEquiv.inner_map_map, hz0]
        simp only [ha0, sq, zero_mul, zero_add]
        rw [← sq, EuclideanSpace.real_norm_sq_eq]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hi : (alignToE0 u hu z) i.succ = y i :=
          congrArg (fun p => p.2 i) ((sliceEquiv u hu).apply_symm_apply (0, y))
        rw [hi, sq]
      have hnorm_Tz : ‖T z‖ ^ 2 = ‖f y‖ ^ 2 := by
        rw [← (alignToE0 (T u) hv).norm_map (T z), EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ]
        have ha0 : (alignToE0 (T u) hv (T z)) 0 = 0 := by
          rw [← inner_e0_left, ← alignToE0_apply_self hv, LinearIsometryEquiv.inner_map_map, hTz0]
        simp only [ha0, sq, zero_mul, zero_add]
        rw [← sq, EuclideanSpace.real_norm_sq_eq]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [sq]; rfl
      rw [← hnorm_Tz, T.norm_map, hnorm_z]
    nlinarith [norm_nonneg (f y), norm_nonneg y]
  let S_iso : Rd d →ₗᵢ[ℝ] Rd d := ⟨f, hf_norm⟩
  have hS_surj : Function.Surjective S_iso := by
    have hinj : Function.Injective S_iso.toLinearMap := S_iso.injective
    exact LinearMap.surjective_of_injective hinj
  let S : Rd d ≃ₗᵢ[ℝ] Rd d := LinearIsometryEquiv.ofSurjective S_iso hS_surj
  -- Show `faceSlice (T '' A) (T u) hv = c +ᵥ (S '' faceSlice A u hu)` where `c` is the shift of `(h, 0)`.
  let c : Rd d := (sliceEquiv (T u) hv (T ((sliceEquiv u hu).symm (supportFun A u, 0)))).2
  have himg : faceSlice (T '' A) (T u) hv = c +ᵥ (S '' faceSlice A u hu) := by
    ext w
    constructor
    · intro hw
      rcases hw with ⟨a, ha, hTa⟩
      let y := (sliceEquiv u hu a).2
      have hfa : (sliceEquiv u hu a).1 = supportFun A u := by
        rw [sliceEquiv_fst hu, ← T.inner_map_map u a, hTa, sliceEquiv_symm_inner, hsup]
      have hy : y ∈ faceSlice A u hu := by
        change (sliceEquiv u hu).symm (supportFun A u, y) ∈ A
        have heq : (sliceEquiv u hu).symm (supportFun A u, y) = a := by
          apply (sliceEquiv u hu).injective
          rw [MeasurableEquiv.apply_symm_apply]
          exact Prod.ext hfa.symm rfl
        rwa [heq]
      refine ⟨S y, ⟨y, hy, rfl⟩, ?_⟩
      have ha_split : a = (sliceEquiv u hu).symm (supportFun A u, 0) + (sliceEquiv u hu).symm (0, y) := by
        rw [← sliceEquiv_symm_add]
        apply (sliceEquiv u hu).injective
        rw [MeasurableEquiv.apply_symm_apply]
        exact Prod.ext (by simp [hfa]) (by simp [y])
      have h1 := congrArg (fun z => (sliceEquiv (T u) hv z).2) hTa
      rw [MeasurableEquiv.apply_symm_apply, ha_split, map_add, sliceEquiv_add] at h1
      exact h1
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      change (sliceEquiv (T u) hv).symm (supportFun (T '' A) (T u), c + S y) ∈ T '' A
      refine ⟨(sliceEquiv u hu).symm (supportFun A u, y), hy, ?_⟩
      apply (sliceEquiv (T u) hv).injective
      rw [MeasurableEquiv.apply_symm_apply]
      have ha_split : (sliceEquiv u hu).symm (supportFun A u, y) =
          (sliceEquiv u hu).symm (supportFun A u, 0) + (sliceEquiv u hu).symm (0, y) := by
        rw [← sliceEquiv_symm_add]; simp
      refine Prod.ext ?_ ?_
      · rw [sliceEquiv_fst hv, T.inner_map_map, sliceEquiv_symm_inner, hsup]
      · rw [ha_split, map_add, sliceEquiv_add]; rfl
  simp only [faceVol, himg, measure_vadd]
  have hpre : (S.toHomeomorph.toMeasurableEquiv) ⁻¹' (S '' faceSlice A u hu) = faceSlice A u hu :=
    Set.preimage_image_eq _ S.injective
  have hmp : MeasurePreserving S.toHomeomorph.toMeasurableEquiv volume volume := S.measurePreserving
  have heq : volume (S '' faceSlice A u hu) = volume (faceSlice A u hu) := by
    conv_rhs => rw [← hpre]
    exact (hmp.measure_preimage_equiv (S '' faceSlice A u hu)).symm
  rw [heq]

/-! ### Reference regular tetrahedron `P_tet`, `S_tet`, `D_body`, `L_param`, `B_param` -/

/-- The four vertices of the reference regular tetrahedron `P`:
`v₀ = (1,1,1)`, `v₁ = (1,-1,-1)`, `v₂ = (-1,1,-1)`, `v₃ = (-1,-1,1)`. -/
def vertP : Fin 4 → Rd 3
  | 0 => !₂[(1 : ℝ), 1, 1]
  | 1 => !₂[(1 : ℝ), -1, -1]
  | 2 => !₂[(-1 : ℝ), 1, -1]
  | 3 => !₂[(-1 : ℝ), -1, 1]

lemma vertP_norm (i : Fin 4) : ‖vertP i‖ = Real.sqrt 3 := by
  have hsq : ‖vertP i‖ ^ 2 = 3 := by
    fin_cases i <;>
    · rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      simp [vertP]
      norm_num
  have h := congrArg Real.sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _)] at h

lemma vertP_inner_self (i : Fin 4) : ⟪vertP i, vertP i⟫ = 3 := by
  rw [real_inner_self_eq_norm_sq, vertP_norm, Real.sq_sqrt (by norm_num)]

lemma vertP_inner_ne {i j : Fin 4} (hij : i ≠ j) : ⟪vertP i, vertP j⟫ = -1 := by
  fin_cases i <;> fin_cases j <;> simp_all [vertP, PiLp.inner_apply, Fin.sum_univ_three]

lemma sum_vertP : ∑ i : Fin 4, vertP i = 0 := by
  ext k
  fin_cases k <;> simp [Fin.sum_univ_four, vertP]

/-- The reference regular tetrahedron `P = { x : Rd 3 | ∀ i, ⟪-vertP i, x⟫ ≤ 1 }`. -/
def P_tet : Set (Rd 3) :=
  { x | ∀ i : Fin 4, ⟪-vertP i, x⟫ ≤ 1 }

/-- The opposite normalized enclosing tetrahedron `S = -3 • P`. -/
def S_tet : Set (Rd 3) := (-3 : ℝ) • P_tet

/-- The difference body (cuboctahedron) `D = P + (-P)`. -/
def D_body : Set (Rd 3) := P_tet + (-P_tet)

/-- The opposite-tetrahedron scale parameter `L(K) = (1/4) ∑ i, h_K(-vertP i)`. -/
def L_param (K : Set (Rd 3)) : ℝ :=
  (1 / 4) * ∑ i : Fin 4, supportFun K (-vertP i)

/-- The mixed-volume width parameter `B(K) = (1/2) ∑ j, (h_K(e_j) + h_K(-e_j))`. -/
def B_param (K : Set (Rd 3)) : ℝ :=
  (1 / 2) * ∑ j : Fin 3,
    (supportFun K (EuclideanSpace.single j (1 : ℝ)) + supportFun K (-EuclideanSpace.single j (1 : ℝ)))

lemma zero_mem_P_tet : (0 : Rd 3) ∈ P_tet := fun i => by simp

lemma vertP_mem_P_tet (i : Fin 4) : vertP i ∈ P_tet := by
  intro j
  rw [inner_neg_left]
  by_cases h : j = i
  · subst h; rw [vertP_inner_self]; norm_num
  · rw [vertP_inner_ne h]; norm_num

lemma zero_mem_interior_P_tet : (0 : Rd 3) ∈ interior P_tet := by
  refine interior_maximal ?_ Metric.isOpen_ball (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2))
  intro x hx i
  have hlt : ‖x‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hx
  calc ⟪-vertP i, x⟫ ≤ ‖-vertP i‖ * ‖x‖ := real_inner_le_norm _ _
    _ = Real.sqrt 3 * ‖x‖ := by rw [norm_neg, vertP_norm]
    _ ≤ 2 * (1 / 2) := by
        have hsqrt : Real.sqrt 3 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
        nlinarith [norm_nonneg x]
    _ = 1 := by norm_num

lemma inner_vertP_eq (i : Fin 4) (x : Rd 3) :
    ⟪vertP i, x⟫ = match i with
      | 0 => x 0 + x 1 + x 2
      | 1 => x 0 - x 1 - x 2
      | 2 => -x 0 + x 1 - x 2
      | 3 => -x 0 - x 1 + x 2 := by
  fin_cases i <;>
  · simp [vertP, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply]
    try ring

lemma P_tet_coord_abs_le {x : Rd 3} (hx : x ∈ P_tet) (j : Fin 3) : |x j| ≤ 1 := by
  have h0 := hx 0; have h1 := hx 1; have h2 := hx 2; have h3 := hx 3
  simp only [inner_neg_left, inner_vertP_eq] at h0 h1 h2 h3
  match j with
  | 0 => rw [abs_le]; constructor <;> linarith
  | 1 => rw [abs_le]; constructor <;> linarith
  | 2 => rw [abs_le]; constructor <;> linarith

lemma P_tet_isBounded : Bornology.IsBounded P_tet := by
  rw [Metric.isBounded_iff_subset_closedBall (0 : Rd 3)]
  refine ⟨2, fun x hx => ?_⟩
  rw [mem_closedBall_zero_iff]
  have hsq : ‖x‖ ^ 2 ≤ 4 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    have h0 := abs_le.mp (P_tet_coord_abs_le hx 0)
    have h1 := abs_le.mp (P_tet_coord_abs_le hx 1)
    have h2 := abs_le.mp (P_tet_coord_abs_le hx 2)
    nlinarith
  nlinarith [norm_nonneg x]

/-- The 4 outward unit normals of `P_tet`. -/
def normalP (i : Fin 4) : Rd 3 := (-(1 / Real.sqrt 3)) • vertP i

lemma normalP_norm (i : Fin 4) : ‖normalP i‖ = 1 := by
  rw [normalP, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity), vertP_norm]
  field_simp

lemma normalP_inj : Function.Injective normalP := by
  intro i j h
  have h1 : vertP i = vertP j := by
    have hsc := congrArg (fun v => (-Real.sqrt 3) • v) h
    simp only [normalP, smul_smul] at hsc
    have hmul : -Real.sqrt 3 * -(1 / Real.sqrt 3) = 1 := by field_simp
    rwa [hmul, one_smul, one_smul] at hsc
  by_contra hij
  have := vertP_inner_ne hij
  rw [h1, vertP_inner_self] at this
  norm_num at this

/-- The defining unit normal finset of `P_tet`. -/
def U_P : Finset (Rd 3) := Finset.univ.image normalP

lemma P_tet_supportFun_neg_vertP (i : Fin 4) : supportFun P_tet (-vertP i) = 1 := by
  have hcomp : IsCompact P_tet := by
    have hcl : IsClosed P_tet := by
      have heq : P_tet = ⋂ i : Fin 4, { x : Rd 3 | ⟪-vertP i, x⟫ ≤ 1 } := by ext x; simp [P_tet]
      rw [heq]; exact isClosed_iInter fun i => isClosed_le (continuous_const.inner continuous_id) continuous_const
    exact Metric.isCompact_of_isClosed_isBounded hcl P_tet_isBounded
  refine le_antisymm ?_ ?_
  · rw [supportFun_le_iff hcomp ⟨0, zero_mem_P_tet⟩]
    intro x hx; exact hx i
  · obtain ⟨j, hj⟩ : ∃ j : Fin 4, j ≠ i := by
      fin_cases i
      · exact ⟨1, by decide⟩
      · exact ⟨0, by decide⟩
      · exact ⟨0, by decide⟩
      · exact ⟨0, by decide⟩
    have hle := inner_le_supportFun hcomp (vertP_mem_P_tet j) (-vertP i)
    rw [inner_neg_left, vertP_inner_ne hj.symm] at hle
    linarith

lemma P_tet_supportFun_vertP (i : Fin 4) : supportFun P_tet (vertP i) = 3 := by
  have hcomp : IsCompact P_tet := by
    have hcl : IsClosed P_tet := by
      have heq : P_tet = ⋂ i : Fin 4, { x : Rd 3 | ⟪-vertP i, x⟫ ≤ 1 } := by ext x; simp [P_tet]
      rw [heq]; exact isClosed_iInter fun i => isClosed_le (continuous_const.inner continuous_id) continuous_const
    exact Metric.isCompact_of_isClosed_isBounded hcl P_tet_isBounded
  refine le_antisymm ?_ ?_
  · rw [supportFun_le_iff hcomp ⟨0, zero_mem_P_tet⟩]
    intro x hx
    have hsum : ∑ j : Fin 4, ⟪-vertP j, x⟫ = 0 := by
      rw [← sum_inner]
      have : ∑ j : Fin 4, -vertP j = 0 := by rw [Finset.sum_neg_distrib, sum_vertP, neg_zero]
      rw [this, inner_zero_left]
    have hothers : ∑ j ∈ Finset.univ.erase i, ⟪-vertP j, x⟫ ≤ 3 := by
      calc ∑ j ∈ Finset.univ.erase i, ⟪-vertP j, x⟫
          ≤ ∑ _j ∈ Finset.univ.erase i, (1 : ℝ) := Finset.sum_le_sum fun j _ => hx j
        _ = 3 := by simp
    have hsplit := Finset.add_sum_erase Finset.univ (fun j => ⟪-vertP j, x⟫) (Finset.mem_univ i)
    rw [inner_neg_left] at hsplit
    linarith
  · have hle := inner_le_supportFun hcomp (vertP_mem_P_tet i) (vertP i)
    rwa [vertP_inner_self] at hle

lemma P_tet_isCompact : IsCompact P_tet := by
  have hcl : IsClosed P_tet := by
    have heq : P_tet = ⋂ i : Fin 4, { x : Rd 3 | ⟪-vertP i, x⟫ ≤ 1 } := by ext x; simp [P_tet]
    rw [heq]; exact isClosed_iInter fun i => isClosed_le (continuous_const.inner continuous_id) continuous_const
  exact Metric.isCompact_of_isClosed_isBounded hcl P_tet_isBounded

lemma P_tet_isHPolytope : IsHPolytope U_P P_tet := by
  refine ⟨⟨0, zero_mem_P_tet⟩, P_tet_isBounded, ?_, ?_⟩
  · intro u hu
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
    exact normalP_norm i
  · ext x
    simp only [U_P, Set.mem_setOf_eq, Finset.mem_image, Finset.mem_univ, true_and,
      forall_exists_index, forall_apply_eq_imp_iff]
    change (∀ i : Fin 4, ⟪-vertP i, x⟫ ≤ 1) ↔ ∀ i : Fin 4, ⟪normalP i, x⟫ ≤ supportFun P_tet (normalP i)
    refine forall_congr' fun i => ?_
    have hsup : supportFun P_tet (normalP i) = 1 / Real.sqrt 3 := by
      have h1 : normalP i = (1 / Real.sqrt 3) • (-vertP i) := by
        simp only [normalP, smul_neg, neg_smul]
      rw [h1, supportFun_smul_dir P_tet_isCompact ⟨0, zero_mem_P_tet⟩ (by positivity),
        P_tet_supportFun_neg_vertP, mul_one]
    rw [hsup]
    have h1 : ⟪normalP i, x⟫ = (1 / Real.sqrt 3) * ⟪-vertP i, x⟫ := by
      have : normalP i = (1 / Real.sqrt 3) • (-vertP i) := by
        simp only [normalP, smul_neg, neg_smul]
      rw [this, inner_smul_left, RCLike.conj_to_real]
    rw [h1]
    constructor
    · intro h
      simpa [mul_one] using mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ 1 / Real.sqrt 3)
    · intro h
      have hpos : (0 : ℝ) < 1 / Real.sqrt 3 := by positivity
      exact le_of_mul_le_mul_left (by simpa [mul_one] using h) hpos

lemma P_tet_hasHRep : HasHRep P_tet := ⟨U_P, P_tet_isHPolytope⟩

lemma P_tet_eq_convexHull : P_tet = convexHull ℝ (Set.range vertP) := by
  refine le_antisymm ?_ ?_
  · intro x hx
    -- Barycentric coordinates `z_i(x) = (1 + ⟪vertP i, x⟫) / 4 ≥ 0`, summing to `1`, with `∑ z_i • vertP i = x`.
    let w : Fin 4 → ℝ := fun i => (1 + ⟪vertP i, x⟫) / 4
    have hw0 : ∀ i ∈ (Finset.univ : Finset (Fin 4)), 0 ≤ w i := by
      intro i _
      have hi := hx i
      rw [inner_neg_left] at hi
      dsimp only [w]; linarith
    have hw1 : ∑ i ∈ (Finset.univ : Finset (Fin 4)), w i = 1 := by
      simp only [w, ← Finset.sum_div, Finset.sum_add_distrib, ← sum_inner, sum_vertP,
        inner_zero_left, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      norm_num
    have hcomb : Finset.univ.centerMass w vertP = x := by
      rw [Finset.centerMass_eq_of_sum_1 _ _ hw1]
      ext k
      match k with
      | 0 =>
        simp only [Fin.sum_univ_four, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, w, inner_vertP_eq]
        simp only [vertP, WithLp.ofLp_toLp, Matrix.cons_val_zero]
        ring
      | 1 =>
        simp only [Fin.sum_univ_four, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, w, inner_vertP_eq]
        simp only [vertP, WithLp.ofLp_toLp, Matrix.cons_val_one, Matrix.cons_val_zero]
        ring
      | 2 =>
        simp only [Fin.sum_univ_four, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, w, inner_vertP_eq]
        simp only [vertP, WithLp.ofLp_toLp, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
        ring
    rw [← hcomb]
    exact Finset.centerMass_mem_convexHull _ hw0 (by linarith) (fun i _ => Set.mem_range_self i)
  · exact convexHull_min (Set.range_subset_iff.mpr vertP_mem_P_tet) P_tet_isHPolytope.convex

/-- The 3D volume of `P_tet` is `8 / 3`. -/
theorem volume_P_tet : (volume P_tet).toReal = 8 / 3 := by
  -- Affine bijection `x ↦ vertP 0 + M x` sends `stdSimplex3` onto `P_tet`, with `|det M| = 16`.
  let M_mat : Matrix (Fin 3) (Fin 3) ℝ := !![0, -2, -2; -2, 0, -2; -2, -2, 0]
  let e3 : Rd 3 ≃ₗ[ℝ] (Fin 3 → ℝ) := EuclideanSpace.equiv (Fin 3) ℝ
  let M : Rd 3 →ₗ[ℝ] Rd 3 := e3.symm.toLinearMap.comp ((Matrix.toLin' M_mat).comp e3.toLinearMap)
  have hdet : M.det = -16 := by
    have hconj : M.det = (Matrix.toLin' M_mat).det := LinearMap.det_conj (Matrix.toLin' M_mat) e3.symm
    rw [hconj, LinearMap.det_toLin', Matrix.det_fin_three]
    simp [M_mat]
    norm_num
  have himg : P_tet = vertP 0 +ᵥ (M '' stdSimplex3) := by
    ext x
    constructor
    · intro hx
      let a : Rd 3 := !₂[(1 + ⟪vertP 1, x⟫) / 4, (1 + ⟪vertP 2, x⟫) / 4, (1 + ⟪vertP 3, x⟫) / 4]
      refine ⟨M a, ⟨a, ?_, rfl⟩, ?_⟩
      · have h0 := hx 0; have h1 := hx 1; have h2 := hx 2; have h3 := hx 3
        simp only [inner_neg_left, inner_vertP_eq] at h0 h1 h2 h3
        refine ⟨?_, ?_, ?_, ?_⟩ <;>
        · simp only [a, inner_vertP_eq, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
          linarith
      · ext k
        have hM : ∀ z : Rd 3, (M z) 0 = -2 * z 1 - 2 * z 2 ∧ (M z) 1 = -2 * z 0 - 2 * z 2 ∧
            (M z) 2 = -2 * z 0 - 2 * z 1 := fun z => by
          refine ⟨?_, ?_, ?_⟩ <;>
          · change (Matrix.mulVec M_mat z.ofLp) _ = _
            simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, M_mat]; ring
        fin_cases k
        · change vertP 0 0 + (M a) 0 = x 0
          rw [(hM a).1]
          simp only [a, inner_vertP_eq]; simp [vertP]; ring
        · change vertP 0 1 + (M a) 1 = x 1
          rw [(hM a).2.1]
          simp only [a, inner_vertP_eq]; simp [vertP]; ring
        · change vertP 0 2 + (M a) 2 = x 2
          rw [(hM a).2.2]
          simp only [a, inner_vertP_eq]; simp [vertP]; ring
    · rintro ⟨_, ⟨a, ⟨ha0, ha1, ha2, hasum⟩, rfl⟩, rfl⟩
      have hM : ∀ z : Rd 3, (M z) 0 = -2 * z 1 - 2 * z 2 ∧ (M z) 1 = -2 * z 0 - 2 * z 2 ∧
          (M z) 2 = -2 * z 0 - 2 * z 1 := fun z => by
        refine ⟨?_, ?_, ?_⟩ <;>
        · change (Matrix.mulVec M_mat z.ofLp) _ = _
          simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, M_mat]; ring
      intro i
      rw [inner_neg_left, inner_vertP_eq]
      fin_cases i <;>
      · simp only [vadd_eq_add, PiLp.add_apply, (hM a).1, (hM a).2.1, (hM a).2.2, vertP,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
          Matrix.tail_cons]
        linarith
  rw [himg, measure_vadd, Measure.addHaar_image_linearMap, hdet]
  rw [show |(-16 : ℝ)| = 16 by norm_num, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num),
    volume_stdSimplex3]
  norm_num

/-- Sign-change linear isometry of `Rd 3` multiplying coordinate `j` by `s j ∈ {±1}`. -/
private def signIso (s : Fin 3 → ℝ) (hs : ∀ j, |s j| = 1) : Rd 3 ≃ₗᵢ[ℝ] Rd 3 :=
  LinearIsometryEquiv.ofSurjective
    { toLinearMap :=
        { toFun := fun x => WithLp.toLp 2 (fun j => s j * x j)
          map_add' := fun x y => by ext j; change s j * (x j + y j) = s j * x j + s j * y j; ring
          map_smul' := fun c x => by ext j; change s j * (c * x j) = c * (s j * x j); ring }
      norm_map' := fun x => by
        have hsq : ‖WithLp.toLp 2 (fun j : Fin 3 => s j * x j)‖ ^ 2 = ‖x‖ ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
          refine Finset.sum_congr rfl fun j _ => ?_
          change (s j * x j) ^ 2 = (x j) ^ 2
          have hs2 : (s j) ^ 2 = 1 := by
            have := congrArg (· ^ 2) (hs j)
            simpa [sq_abs] using this
          rw [mul_pow, hs2, one_mul]
        change ‖WithLp.toLp 2 (fun j : Fin 3 => s j * x j)‖ = ‖x‖
        nlinarith [norm_nonneg (WithLp.toLp 2 (fun j : Fin 3 => s j * x j)), norm_nonneg x] }
    (fun y => ⟨WithLp.toLp 2 (fun j => s j * y j), by
      ext j
      change s j * (s j * y j) = y j
      have hs2 : (s j) ^ 2 = 1 := by
        have := congrArg (· ^ 2) (hs j)
        simpa [sq_abs] using this
      rw [← mul_assoc, ← sq, hs2, one_mul]⟩)

/-- Every facet of `P_tet` has 2D area `2√3`. -/
theorem faceVol_P_tet (i : Fin 4) : faceVol P_tet (normalP i) (normalP_norm i) = 2 * Real.sqrt 3 := by
  have heq : ∀ j : Fin 4, faceVol P_tet (normalP j) (normalP_norm j) =
      faceVol P_tet (normalP 0) (normalP_norm 0) := by
    intro j
    let s : Fin 3 → ℝ := fun k => vertP j k
    have hs : ∀ k, |s k| = 1 := fun k => by fin_cases j <;> fin_cases k <;> simp [s, vertP]
    let T := signIso s hs
    have hTP : T '' P_tet = P_tet := by
      have hTvert : ∀ a : Fin 4, ∃ b : Fin 4, T (vertP a) = vertP b := by
        intro a; fin_cases j <;> fin_cases a
        · exact ⟨0, by ext k; fin_cases k <;> simp [T, signIso, s, vertP]⟩
        · exact ⟨1, by ext k; fin_cases k <;> simp [T, signIso, s, vertP]⟩
        · exact ⟨2, by ext k; fin_cases k <;> simp [T, signIso, s, vertP]⟩
        · exact ⟨3, by ext k; fin_cases k <;> simp [T, signIso, s, vertP]⟩
        · exact ⟨1, by ext k; fin_cases k <;> simp [T, signIso, s, vertP]⟩
        · exact ⟨0, by ext k; fin_cases k <;> simp [T, signIso, s, vertP]⟩
        · exact ⟨3, by ext k; fin_cases k <;> simp [T, signIso, s, vertP]⟩
        · exact ⟨2, by ext k; fin_cases k <;> simp [T, signIso, s, vertP]⟩
        · exact ⟨2, by ext k; fin_cases k <;> simp [T, signIso, s, vertP]⟩
        · exact ⟨3, by ext k; fin_cases k <;> simp [T, signIso, s, vertP]⟩
        · exact ⟨0, by ext k; fin_cases k <;> simp [T, signIso, s, vertP]⟩
        · exact ⟨1, by ext k; fin_cases k <;> simp [T, signIso, s, vertP]⟩
        · exact ⟨3, by ext k; fin_cases k <;> simp [T, signIso, s, vertP]⟩
        · exact ⟨2, by ext k; fin_cases k <;> simp [T, signIso, s, vertP]⟩
        · exact ⟨1, by ext k; fin_cases k <;> simp [T, signIso, s, vertP]⟩
        · exact ⟨0, by ext k; fin_cases k <;> simp [T, signIso, s, vertP]⟩
      have hTinv : ∀ x : Rd 3, T (T x) = x := by
        intro x; ext k
        change s k * (s k * x k) = x k
        have hs2 : (s k) ^ 2 = 1 := by
          have := congrArg (· ^ 2) (hs k); simpa [sq_abs] using this
        rw [← mul_assoc, ← sq, hs2, one_mul]
      have hTmem : ∀ x ∈ P_tet, T x ∈ P_tet := by
        intro x hx a
        obtain ⟨b, hb⟩ := hTvert a
        have h1 : ⟪-vertP a, T x⟫ = ⟪-vertP b, x⟫ := by
          rw [← hb, ← map_neg, ← T.inner_map_map (-(vertP a)) (T x), hTinv]
        rw [h1]; exact hx b
      ext x; constructor
      · rintro ⟨y, hy, rfl⟩; exact hTmem y hy
      · intro hx; exact ⟨T x, hTmem x hx, hTinv x⟩
    have hT0 : T (normalP 0) = normalP j := by
      ext k; fin_cases j <;> fin_cases k <;> simp [T, signIso, s, normalP, vertP]
    have hfv := faceVol_linearIsometryEquiv T P_tet (normalP_norm 0)
    simp only [hTP, hT0] at hfv
    exact hfv
  have hpyr := volume_hPolytope_eq_sum_faceVol P_tet_isHPolytope ⟨0, zero_mem_interior_P_tet⟩
  norm_num [volume_P_tet] at hpyr
  have hsum : ∑ u ∈ U_P.attach, supportFun P_tet u.1 * faceVol P_tet u.1 (P_tet_isHPolytope.2.2.1 u.1 u.2) =
      (4 / Real.sqrt 3) * faceVol P_tet (normalP 0) (normalP_norm 0) := by
    have h1 : ∑ u ∈ U_P.attach, supportFun P_tet u.1 * faceVol P_tet u.1 (P_tet_isHPolytope.2.2.1 u.1 u.2) =
        ∑ i : Fin 4, supportFun P_tet (normalP i) * faceVol P_tet (normalP i) (normalP_norm i) := by
      let g : Rd 3 → ℝ := fun u => if h : ‖u‖ = 1 then supportFun P_tet u * faceVol P_tet u h else 0
      have hLHS : ∑ u ∈ U_P.attach, supportFun P_tet u.1 * faceVol P_tet u.1 (P_tet_isHPolytope.2.2.1 u.1 u.2) =
          ∑ u ∈ U_P, g u := by
        rw [← Finset.sum_attach (s := U_P)]
        refine Finset.sum_congr rfl fun u _ => ?_
        simp [g, P_tet_isHPolytope.2.2.1 u.1 u.2]
      rw [hLHS, U_P, Finset.sum_image (fun a _ b _ h => normalP_inj h)]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [g, normalP_norm i]
    rw [h1]
    have hterm : ∀ j : Fin 4,
        supportFun P_tet (normalP j) * faceVol P_tet (normalP j) (normalP_norm j) =
          (1 / Real.sqrt 3) * faceVol P_tet (normalP 0) (normalP_norm 0) := by
      intro j
      have hsup : supportFun P_tet (normalP j) = 1 / Real.sqrt 3 := by
        have : normalP j = (1 / Real.sqrt 3) • (-vertP j) := by simp [normalP, smul_neg, neg_smul]
        rw [this, supportFun_smul_dir P_tet_isCompact ⟨0, zero_mem_P_tet⟩ (by positivity),
          P_tet_supportFun_neg_vertP, mul_one]
      rw [hsup, heq j]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    ring
  rw [hsum, volume_P_tet] at hpyr
  rw [heq i]
  have hmul : (4 / Real.sqrt 3) * (2 * Real.sqrt 3) = 8 := by field_simp; ring
  have hpyr' : (4 / Real.sqrt 3) * faceVol P_tet (normalP 0) (normalP_norm 0) =
      (4 / Real.sqrt 3) * (2 * Real.sqrt 3) := by linarith
  exact mul_left_cancel₀ (by positivity : (4 / Real.sqrt 3) ≠ 0) hpyr'

/-- For any `HasHRep` polytope `K` with nonempty interior, `V3 P_tet P_tet K = (8/3) * L_param K`. -/
theorem V3_P_P_eq {K : Set (Rd 3)} (hK : HasHRep K) (hKint : (interior K).Nonempty) :
    V3 P_tet P_tet K = (8 / 3) * L_param K := by
  have h := V3_diag_eq_sum_faceVol P_tet_isHPolytope ⟨0, zero_mem_interior_P_tet⟩ hK hKint
  have hsum : ∑ u ∈ U_P.attach, supportFun K u.1 * faceVol P_tet u.1 (P_tet_isHPolytope.2.2.1 u.1 u.2) =
      2 * ∑ i : Fin 4, supportFun K (-vertP i) := by
    have h1 : ∑ u ∈ U_P.attach, supportFun K u.1 * faceVol P_tet u.1 (P_tet_isHPolytope.2.2.1 u.1 u.2) =
        ∑ i : Fin 4, supportFun K (normalP i) * faceVol P_tet (normalP i) (normalP_norm i) := by
      let g : Rd 3 → ℝ := fun u => if h : ‖u‖ = 1 then supportFun K u * faceVol P_tet u h else 0
      have hLHS : ∑ u ∈ U_P.attach, supportFun K u.1 * faceVol P_tet u.1 (P_tet_isHPolytope.2.2.1 u.1 u.2) =
          ∑ u ∈ U_P, g u := by
        rw [← Finset.sum_attach (s := U_P)]
        refine Finset.sum_congr rfl fun u _ => ?_
        simp [g, P_tet_isHPolytope.2.2.1 u.1 u.2]
      rw [hLHS, U_P, Finset.sum_image (fun a _ b _ h => normalP_inj h)]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [g, normalP_norm i]
    rw [h1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [faceVol_P_tet i]
    have : normalP i = (1 / Real.sqrt 3) • (-vertP i) := by simp [normalP, smul_neg, neg_smul]
    rw [this, supportFun_smul_dir hK.isCompact hK.nonempty (by positivity)]
    field_simp
  rw [hsum] at h
  simp only [L_param]
  linarith

/-! ### Difference body `D_body = P_tet + (-P_tet)` and `V3 P_tet (-P_tet) K = (8/3) * B_param K` -/

/-- Coordinate-permutation linear isometry of `Rd 3`. -/
private def permIso (σ : Equiv.Perm (Fin 3)) : Rd 3 ≃ₗᵢ[ℝ] Rd 3 :=
  LinearIsometryEquiv.ofSurjective
    { toLinearMap :=
        { toFun := fun x => WithLp.toLp 2 (fun j => x (σ j))
          map_add' := fun _ _ => by ext j; rfl
          map_smul' := fun _ _ => by ext j; rfl }
      norm_map' := fun x => by
        have hsq : ‖WithLp.toLp 2 (fun j : Fin 3 => x (σ j))‖ ^ 2 = ‖x‖ ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
          exact Equiv.sum_comp σ (fun j => (x j) ^ 2)
        change ‖WithLp.toLp 2 (fun j : Fin 3 => x (σ j))‖ = ‖x‖
        nlinarith [norm_nonneg (WithLp.toLp 2 (fun j : Fin 3 => x (σ j))), norm_nonneg x] }
    (fun y => ⟨WithLp.toLp 2 (fun j => y (σ.symm j)), by ext j; simp⟩)

/-- Explicit H-representation of the cuboctahedron `D_body = P_tet + (-P_tet)`:
`D_body = { x | (∀ j, |x j| ≤ 2) ∧ |x 0| + |x 1| + |x 2| ≤ 4 }`. -/
theorem D_body_eq_setOf :
    D_body = { x : Rd 3 | (∀ j : Fin 3, |x j| ≤ 2) ∧ |x 0| + |x 1| + |x 2| ≤ 4 } := by
  ext x
  constructor
  · rintro ⟨p, hp, q', hq', rfl⟩
    let q : Rd 3 := -q'
    have hq : q ∈ P_tet := hq'
    have hq'eq : q' = -q := (neg_neg q').symm
    rw [hq'eq]
    refine ⟨fun j => ?_, ?_⟩
    · have hpj := P_tet_coord_abs_le hp j
      have hqj := P_tet_coord_abs_le hq j
      change |p j + -q j| ≤ 2
      calc |p j + -q j| ≤ |p j| + |-q j| := abs_add_le _ _
        _ = |p j| + |q j| := by rw [abs_neg]
        _ ≤ 2 := by linarith
    · -- For any sign choice `ε₀, ε₁, ε₂ ∈ {±1}`, `∑ ε_j (p_j - q_j) ≤ 4`.
      have hsign : ∀ s₀ s₁ s₂ : ℝ, (s₀ = 1 ∨ s₀ = -1) → (s₁ = 1 ∨ s₁ = -1) → (s₂ = 1 ∨ s₂ = -1) →
          s₀ * (p 0 - q 0) + s₁ * (p 1 - q 1) + s₂ * (p 2 - q 2) ≤ 4 := by
        intro s₀ s₁ s₂ hs₀ hs₁ hs₂
        have hp0 := hp 0; have hp1 := hp 1; have hp2 := hp 2; have hp3 := hp 3
        have hq0 := hq 0; have hq1 := hq 1; have hq2 := hq 2; have hq3 := hq 3
        simp only [inner_neg_left, inner_vertP_eq] at hp0 hp1 hp2 hp3 hq0 hq1 hq2 hq3
        rcases hs₀ with rfl | rfl <;> rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl <;> linarith
      change |p 0 + -q 0| + |p 1 + -q 1| + |p 2 + -q 2| ≤ 4
      simp only [← sub_eq_add_neg]
      rcases le_total 0 (p 0 - q 0) with h0 | h0 <;>
      rcases le_total 0 (p 1 - q 1) with h1 | h1 <;>
      rcases le_total 0 (p 2 - q 2) with h2 | h2
      · rw [abs_of_nonneg h0, abs_of_nonneg h1, abs_of_nonneg h2]
        have := hsign 1 1 1 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl); linarith
      · rw [abs_of_nonneg h0, abs_of_nonneg h1, abs_of_nonpos h2]
        have := hsign 1 1 (-1) (Or.inl rfl) (Or.inl rfl) (Or.inr rfl); linarith
      · rw [abs_of_nonneg h0, abs_of_nonpos h1, abs_of_nonneg h2]
        have := hsign 1 (-1) 1 (Or.inl rfl) (Or.inr rfl) (Or.inl rfl); linarith
      · rw [abs_of_nonneg h0, abs_of_nonpos h1, abs_of_nonpos h2]
        have := hsign 1 (-1) (-1) (Or.inl rfl) (Or.inr rfl) (Or.inr rfl); linarith
      · rw [abs_of_nonpos h0, abs_of_nonneg h1, abs_of_nonneg h2]
        have := hsign (-1) 1 1 (Or.inr rfl) (Or.inl rfl) (Or.inl rfl); linarith
      · rw [abs_of_nonpos h0, abs_of_nonneg h1, abs_of_nonpos h2]
        have := hsign (-1) 1 (-1) (Or.inr rfl) (Or.inl rfl) (Or.inr rfl); linarith
      · rw [abs_of_nonpos h0, abs_of_nonpos h1, abs_of_nonneg h2]
        have := hsign (-1) (-1) 1 (Or.inr rfl) (Or.inr rfl) (Or.inl rfl); linarith
      · rw [abs_of_nonpos h0, abs_of_nonpos h1, abs_of_nonpos h2]
        have := hsign (-1) (-1) (-1) (Or.inr rfl) (Or.inr rfl) (Or.inr rfl); linarith
  · rintro ⟨hinf, hl1⟩
    -- First handle the ordered nonnegative case `2 ≥ a ≥ b ≥ c ≥ 0, a + b + c ≤ 4`.
    have hsorted : ∀ (a b c : ℝ), 0 ≤ c → c ≤ b → b ≤ a → a ≤ 2 → a + b + c ≤ 4 →
        !₂[a, b, c] ∈ D_body := by
      intro a b c hc hcb hba ha hsum
      let u : ℝ := min 1 ((2 - a + b + c) / 2)
      let p : Rd 3 := !₂[(1 : ℝ), u, u]
      let q : Rd 3 := !₂[1 - a, u - b, u - c]
      have hu1 : u ≤ 1 := min_le_left _ _
      have hu2 : u ≤ (2 - a + b + c) / 2 := min_le_right _ _
      have hu3 : -1 ≤ u := le_min (by norm_num) (by linarith)
      have hu4 : (a + b + c - 2) / 2 ≤ u := le_min (by linarith) (by linarith)
      have hp : p ∈ P_tet := by
        intro i; rw [inner_neg_left, inner_vertP_eq]
        fin_cases i <;> (simp only [p, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; linarith)
      have hq : q ∈ P_tet := by
        intro i; rw [inner_neg_left, inner_vertP_eq]
        fin_cases i <;> (simp only [q, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; linarith)
      refine ⟨p, hp, -q, by simpa using hq, ?_⟩
      ext k; fin_cases k <;> simp [p, q]
    -- `D_body` is invariant under arbitrary sign flips and coordinate permutations.
    have hD_sign : ∀ (s : Fin 3 → ℝ) (hs : ∀ j, |s j| = 1) (y : Rd 3), y ∈ D_body →
        signIso s hs y ∈ D_body := by
      rintro s hs y ⟨p, hp, q', hq', rfl⟩
      let q : Rd 3 := -q'
      have hq : q ∈ P_tet := hq'
      have hq'eq : q' = -q := (neg_neg q').symm
      rw [hq'eq]
      have hprod : s 0 * s 1 * s 2 = 1 ∨ s 0 * s 1 * s 2 = -1 := by
        have h0 := abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp (hs 0)
        have h1 := abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp (hs 1)
        have h2 := abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp (hs 2)
        rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
          simp [h0, h1, h2]
      have hP_even : s 0 * s 1 * s 2 = 1 → ∀ z ∈ P_tet, signIso s hs z ∈ P_tet := by
        intro heven z hz i
        have h0 := abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp (hs 0)
        have h1 := abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp (hs 1)
        have h2 := abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp (hs 2)
        have hz0 := hz 0; have hz1 := hz 1; have hz2 := hz 2; have hz3 := hz 3
        simp only [inner_neg_left, inner_vertP_eq] at hz0 hz1 hz2 hz3 ⊢
        have hc : ∀ j : Fin 3, (signIso s hs z) j = s j * z j := fun _ => rfl
        rw [hc 0, hc 1, hc 2]
        rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
          fin_cases i <;> (rw [h0, h1, h2] at heven ⊢; linarith)
      have hP_odd : s 0 * s 1 * s 2 = -1 → ∀ z ∈ P_tet, -(signIso s hs z) ∈ P_tet := by
        intro hodd z hz i
        have h0 := abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp (hs 0)
        have h1 := abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp (hs 1)
        have h2 := abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp (hs 2)
        have hz0 := hz 0; have hz1 := hz 1; have hz2 := hz 2; have hz3 := hz 3
        simp only [inner_neg_left, inner_vertP_eq] at hz0 hz1 hz2 hz3 ⊢
        have hc : ∀ j : Fin 3, (-(signIso s hs z)) j = -(s j * z j) := fun _ => rfl
        rw [hc 0, hc 1, hc 2]
        rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
          fin_cases i <;> (rw [h0, h1, h2] at hodd ⊢; linarith)
      rcases hprod with heven | hodd
      · refine ⟨signIso s hs p, hP_even heven p hp, -(signIso s hs q), by simpa using hP_even heven q hq, ?_⟩
        simp [q, map_add, map_neg]
      · refine ⟨-(signIso s hs q), hP_odd hodd q hq, -(-(signIso s hs p)),
          by simpa using hP_odd hodd p hp, ?_⟩
        simp [q, map_add, map_neg, add_comm]
    have hD_perm : ∀ (σ : Equiv.Perm (Fin 3)) (y : Rd 3), y ∈ D_body → permIso σ y ∈ D_body := by
      rintro σ y ⟨p, hp, q', hq', rfl⟩
      let q : Rd 3 := -q'
      have hq : q ∈ P_tet := hq'
      have hq'eq : q' = -q := (neg_neg q').symm
      rw [hq'eq]
      have hP_perm : ∀ z ∈ P_tet, permIso σ z ∈ P_tet := by
        intro z hz i
        have hz0 := hz 0; have hz1 := hz 1; have hz2 := hz 2; have hz3 := hz 3
        simp only [inner_neg_left, inner_vertP_eq] at hz0 hz1 hz2 hz3 ⊢
        have hc : ∀ j : Fin 3, (permIso σ z) j = z (σ j) := fun _ => rfl
        rw [hc 0, hc 1, hc 2]
        have hsum_perm : z (σ 0) + z (σ 1) + z (σ 2) = z 0 + z 1 + z 2 := by
          have := Equiv.sum_comp σ (fun j : Fin 3 => z j)
          simpa [Fin.sum_univ_three] using this
        match i with
        | 0 => dsimp only; linarith
        | 1 =>
          dsimp only
          generalize h0 : σ 0 = a0
          match a0 with
          | 0 => rw [h0] at hsum_perm; linarith
          | 1 => rw [h0] at hsum_perm; linarith
          | 2 => rw [h0] at hsum_perm; linarith
        | 2 =>
          dsimp only
          generalize h1 : σ 1 = a1
          match a1 with
          | 0 => rw [h1] at hsum_perm; linarith
          | 1 => rw [h1] at hsum_perm; linarith
          | 2 => rw [h1] at hsum_perm; linarith
        | 3 =>
          dsimp only
          generalize h2 : σ 2 = a2
          match a2 with
          | 0 => rw [h2] at hsum_perm; linarith
          | 1 => rw [h2] at hsum_perm; linarith
          | 2 => rw [h2] at hsum_perm; linarith
      refine ⟨permIso σ p, hP_perm p hp, -(permIso σ q), by simpa using hP_perm q hq, ?_⟩
      simp [q, map_add, map_neg]
    -- Reduce `x` to `(!₂[|x 0|, |x 1|, |x 2|])`, then sort its 3 coordinates.
    let s : Fin 3 → ℝ := fun j => if 0 ≤ x j then 1 else -1
    have hs : ∀ j, |s j| = 1 := fun j => by dsimp [s]; split_ifs <;> norm_num
    have hxs : signIso s hs !₂[|x 0|, |x 1|, |x 2|] = x := by
      ext j
      change s j * (!₂[|x 0|, |x 1|, |x 2|] : Rd 3) j = x j
      fin_cases j <;> (dsimp [s]; split_ifs with h <;> simp [abs_of_nonneg, abs_of_nonpos, h, le_of_not_ge])
    rw [← hxs]
    apply hD_sign s hs
    have hnonneg : ∀ (a b c : ℝ), 0 ≤ a → 0 ≤ b → 0 ≤ c → a ≤ 2 → b ≤ 2 → c ≤ 2 → a + b + c ≤ 4 →
        !₂[a, b, c] ∈ D_body := by
      intro a b c ha0 hb0 hc0 ha2 hb2 hc2 hsum
      have hswap : ∀ (σ : Equiv.Perm (Fin 3)) (u v w : ℝ), !₂[u, v, w] ∈ D_body →
          permIso σ !₂[u, v, w] ∈ D_body := fun σ _ _ _ h => hD_perm σ _ h
      rcases le_total a b with hab | hba <;>
      rcases le_total b c with hbc | hcb <;>
      rcases le_total a c with hac | hca
      · -- a ≤ b ≤ c
        have := hswap (Equiv.swap 0 2) c b a (hsorted c b a ha0 hab hbc hc2 (by linarith))
        convert this using 1; ext j; fin_cases j <;> simp [permIso, Equiv.swap_apply_def]
      · exact hsorted a b c hc0 (by linarith) (by linarith) ha2 hsum
      · -- a ≤ c ≤ b
        let σ : Equiv.Perm (Fin 3) := Equiv.swap 1 2 * Equiv.swap 0 1
        have := hswap σ b c a (hsorted b c a ha0 hac hcb hb2 (by linarith))
        convert this using 1; ext j; fin_cases j <;> simp [permIso, σ, Equiv.swap_apply_def]
      · -- c ≤ a ≤ b
        let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
        have := hswap σ b a c (hsorted b a c hc0 hca hab hb2 (by linarith))
        convert this using 1; ext j; fin_cases j <;> simp [permIso, σ, Equiv.swap_apply_def]
      · -- b ≤ a ≤ c
        let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
        have := hswap σ c a b (hsorted c a b hb0 hba hac hc2 (by linarith))
        convert this using 1; ext j; fin_cases j <;> simp [permIso, σ, Equiv.swap_apply_def]
      · -- b ≤ c ≤ a
        let σ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
        have := hswap σ a c b (hsorted a c b hb0 hbc hca ha2 (by linarith))
        convert this using 1; ext j; fin_cases j <;> simp [permIso, σ, Equiv.swap_apply_def]
      · exact hsorted a b c hc0 (by linarith) (by linarith) ha2 hsum
      · -- c ≤ b ≤ a
        exact hsorted a b c hc0 hcb hba ha2 hsum
    exact hnonneg |x 0| |x 1| |x 2| (abs_nonneg _) (abs_nonneg _) (abs_nonneg _)
      (hinf 0) (hinf 1) (hinf 2) hl1

/-- The 14 unit facet normals of `D_body`: 4 from `P_tet`, 4 from `-P_tet`, and 6 coordinate axes `±e_j`. -/
def U_D : Finset (Rd 3) :=
  U_P ∪ U_P.image (fun u => -u) ∪
    (Finset.univ.image (fun j : Fin 3 => EuclideanSpace.single j (1 : ℝ)) ∪
     Finset.univ.image (fun j : Fin 3 => -EuclideanSpace.single j (1 : ℝ)))

lemma D_body_isHPolytope : IsHPolytope U_D D_body := by
  have hDrep := P_tet_hasHRep.add P_tet_hasHRep.neg
  have hDcomp : IsCompact D_body := hDrep.isCompact
  have hDne : D_body.Nonempty := hDrep.nonempty
  have hUnorm : ∀ u ∈ U_D, ‖u‖ = 1 := by
    intro u hu
    simp only [U_D, U_P, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hu
    rcases hu with ((⟨i, rfl⟩ | ⟨_, ⟨i, rfl⟩, rfl⟩) | (⟨j, rfl⟩ | ⟨j, rfl⟩))
    · exact normalP_norm i
    · rw [norm_neg]; exact normalP_norm i
    · simp
    · rw [norm_neg]; simp
  refine ⟨hDne, hDcomp.isBounded, hUnorm, ?_⟩
  ext x
  constructor
  · intro hx u _; exact inner_le_supportFun hDcomp hx u
  · intro hx
    rw [D_body_eq_setOf]
    have hsup_e : ∀ j : Fin 3, supportFun D_body (EuclideanSpace.single j (1 : ℝ)) ≤ 2 := by
      intro j
      rw [supportFun_le_iff hDcomp hDne]
      intro y hy
      rw [D_body_eq_setOf] at hy
      simp only [EuclideanSpace.inner_single_left, RCLike.conj_to_real, one_mul]
      exact (abs_le.mp (hy.1 j)).2
    have hsup_ne : ∀ j : Fin 3, supportFun D_body (-EuclideanSpace.single j (1 : ℝ)) ≤ 2 := by
      intro j
      rw [supportFun_le_iff hDcomp hDne]
      intro y hy
      rw [D_body_eq_setOf] at hy
      simp only [inner_neg_left, EuclideanSpace.inner_single_left, RCLike.conj_to_real, one_mul]
      linarith [(abs_le.mp (hy.1 j)).1]
    have hsup_n : ∀ i : Fin 4, supportFun D_body (normalP i) ≤ 4 / Real.sqrt 3 := by
      intro i
      rw [supportFun_le_iff hDcomp hDne]
      intro y hy
      rw [D_body_eq_setOf] at hy
      have h1 : normalP i = (1 / Real.sqrt 3) • (-vertP i) := by simp [normalP, smul_neg, neg_smul]
      rw [h1, inner_smul_left, RCLike.conj_to_real]
      have hle4 : ⟪-vertP i, y⟫ ≤ 4 := by
        rw [inner_neg_left, inner_vertP_eq]
        have h0 := abs_le.mp (le_refl |y 0|)
        have h1 := abs_le.mp (le_refl |y 1|)
        have h2 := abs_le.mp (le_refl |y 2|)
        fin_cases i <;> linarith [hy.2]
      calc (1 / Real.sqrt 3) * ⟪-vertP i, y⟫ ≤ (1 / Real.sqrt 3) * 4 :=
            mul_le_mul_of_nonneg_left hle4 (by positivity)
        _ = 4 / Real.sqrt 3 := by ring
    have hsup_nn : ∀ i : Fin 4, supportFun D_body (-normalP i) ≤ 4 / Real.sqrt 3 := by
      intro i
      rw [supportFun_le_iff hDcomp hDne]
      intro y hy
      rw [D_body_eq_setOf] at hy
      have h1 : -normalP i = (1 / Real.sqrt 3) • vertP i := by simp [normalP, neg_smul]
      rw [h1, inner_smul_left, RCLike.conj_to_real]
      have hle4 : ⟪vertP i, y⟫ ≤ 4 := by
        rw [inner_vertP_eq]
        have h0 := abs_le.mp (le_refl |y 0|)
        have h1 := abs_le.mp (le_refl |y 1|)
        have h2 := abs_le.mp (le_refl |y 2|)
        fin_cases i <;> linarith [hy.2]
      calc (1 / Real.sqrt 3) * ⟪vertP i, y⟫ ≤ (1 / Real.sqrt 3) * 4 :=
            mul_le_mul_of_nonneg_left hle4 (by positivity)
        _ = 4 / Real.sqrt 3 := by ring
    refine ⟨fun j => ?_, ?_⟩
    · rw [abs_le]
      have h1 : ⟪EuclideanSpace.single j (1 : ℝ), x⟫ ≤ 2 :=
        (hx _ (by simp [U_D])).trans (hsup_e j)
      have h2 : ⟪-EuclideanSpace.single j (1 : ℝ), x⟫ ≤ 2 :=
        (hx _ (by simp [U_D])).trans (hsup_ne j)
      simp only [EuclideanSpace.inner_single_left, inner_neg_left, RCLike.conj_to_real, one_mul] at h1 h2
      exact ⟨by linarith, h1⟩
    · have hn : ∀ i : Fin 4, ⟪-vertP i, x⟫ ≤ 4 := fun i => by
        have h1 := (hx (normalP i) (by simp [U_D, U_P])).trans (hsup_n i)
        have h2 : normalP i = (1 / Real.sqrt 3) • (-vertP i) := by simp [normalP, smul_neg, neg_smul]
        rw [h2, inner_smul_left, RCLike.conj_to_real] at h1
        have hpos : (0 : ℝ) < 1 / Real.sqrt 3 := by positivity
        exact le_of_mul_le_mul_left (by linarith [show (1 / Real.sqrt 3) * 4 = 4 / Real.sqrt 3 by ring]) hpos
      have hp : ∀ i : Fin 4, ⟪vertP i, x⟫ ≤ 4 := fun i => by
        have h1 := (hx (-normalP i) (by simp [U_D, U_P])).trans (hsup_nn i)
        have h2 : -normalP i = (1 / Real.sqrt 3) • vertP i := by simp [normalP, neg_smul]
        rw [h2, inner_smul_left, RCLike.conj_to_real] at h1
        have hpos : (0 : ℝ) < 1 / Real.sqrt 3 := by positivity
        exact le_of_mul_le_mul_left (by linarith [show (1 / Real.sqrt 3) * 4 = 4 / Real.sqrt 3 by ring]) hpos
      have hn0 := hn 0; have hn1 := hn 1; have hn2 := hn 2; have hn3 := hn 3
      have hp0 := hp 0; have hp1 := hp 1; have hp2 := hp 2; have hp3 := hp 3
      simp only [inner_neg_left, inner_vertP_eq] at hn0 hn1 hn2 hn3 hp0 hp1 hp2 hp3
      rcases le_total 0 (x 0) with h0 | h0 <;>
      rcases le_total 0 (x 1) with h1 | h1 <;>
      rcases le_total 0 (x 2) with h2 | h2 <;>
      · simp only [abs_of_nonneg, abs_of_nonpos, h0, h1, h2]; linarith

/-- Each of the 6 square facets of `D_body` has 2D area `8`. -/
theorem faceVol_D_body_axis (j : Fin 3) (s : ℝ) (hs : s = 1 ∨ s = -1) :
    faceVol D_body (s • EuclideanSpace.single j (1 : ℝ))
      (by rw [norm_smul, Real.norm_eq_abs]; rcases hs with rfl | rfl <;> simp) = 8 := by
  -- First compute `faceVol D_body (e0 2) (norm_e0 2) = 8`.
  have hbase : faceVol D_body (e0 2) (norm_e0 2) = 8 := by
    have hsup : supportFun D_body (e0 2) = 2 := by
      have hDcomp := D_body_isHPolytope.isCompact
      have hDne := D_body_isHPolytope.1
      refine le_antisymm ?_ ?_
      · rw [supportFun_le_iff hDcomp hDne]
        intro y hy
        rw [D_body_eq_setOf] at hy
        rw [inner_e0_left]
        exact (abs_le.mp (hy.1 0)).2
      · have hmem : !₂[(2 : ℝ), 0, 0] ∈ D_body := by
          rw [D_body_eq_setOf]
          refine ⟨fun k => by fin_cases k <;> simp, by
            norm_num [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]⟩
        have hle := inner_le_supportFun hDcomp hmem (e0 2)
        rw [inner_e0_left] at hle; simpa using hle
    have hslice : faceSlice D_body (e0 2) (norm_e0 2) = { y : Rd 2 | |y 0| + |y 1| ≤ 2 } := by
      ext y
      simp only [faceSlice, Set.mem_setOf_eq]
      rw [hsup, D_body_eq_setOf]
      simp only [Set.mem_setOf_eq]
      have h0 : ((sliceEquiv (e0 2) (norm_e0 2)).symm (2, y)) 0 = 2 := by
        rw [← inner_e0_left, sliceEquiv_symm_inner]
      have h1 : ((sliceEquiv (e0 2) (norm_e0 2)).symm (2, y)) 1 = -(y 0) :=
        sliceEquiv_e0_symm_succ 2 y 0
      have h2 : ((sliceEquiv (e0 2) (norm_e0 2)).symm (2, y)) 2 = -(y 1) :=
        sliceEquiv_e0_symm_succ 2 y 1
      rw [h0, h1, h2, abs_neg, abs_neg]
      constructor
      · rintro ⟨_, hl1⟩; norm_num at hl1; linarith
      · intro h
        refine ⟨fun k => ?_, by norm_num; linarith⟩
        match k with
        | 0 => rw [h0]; norm_num
        | 1 => rw [h1, abs_neg]; linarith [abs_nonneg (y 1)]
        | 2 => rw [h2, abs_neg]; linarith [abs_nonneg (y 0)]
    -- Map `unitCube 2` onto `{ y | |y 0| + |y 1| ≤ 2 }` via `M₂ (u, v) = (u + v, u - v)` (`|det| = 2`).
    let M₂_mat : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 1, -1]
    let e2 : Rd 2 ≃ₗ[ℝ] (Fin 2 → ℝ) := EuclideanSpace.equiv (Fin 2) ℝ
    let M₂ : Rd 2 →ₗ[ℝ] Rd 2 := e2.symm.toLinearMap.comp ((Matrix.toLin' M₂_mat).comp e2.toLinearMap)
    have hdet : M₂.det = -2 := by
      have hconj : M₂.det = (Matrix.toLin' M₂_mat).det := LinearMap.det_conj (Matrix.toLin' M₂_mat) e2.symm
      rw [hconj, LinearMap.det_toLin', Matrix.det_fin_two]
      simp [M₂_mat]; norm_num
    have himg : { y : Rd 2 | |y 0| + |y 1| ≤ 2 } = M₂ '' unitCube 2 := by
      ext y; constructor
      · intro hy
        change |y 0| + |y 1| ≤ 2 at hy
        let w : Rd 2 := !₂[(y 0 + y 1) / 2, (y 0 - y 1) / 2]
        refine ⟨w, fun k => ?_, ?_⟩
        · fin_cases k
          · change |(y 0 + y 1) / 2| ≤ 1
            rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            linarith [abs_add_le (y 0) (y 1)]
          · change |(y 0 - y 1) / 2| ≤ 1
            rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            have hsub : |y 0 - y 1| ≤ |y 0| + |y 1| := by
              have := abs_add_le (y 0) (-y 1)
              rwa [abs_neg, ← sub_eq_add_neg] at this
            linarith
        · ext k; fin_cases k <;>
          · change (Matrix.mulVec M₂_mat w.ofLp) _ = y _
            simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, M₂_mat, w]; ring
      · rintro ⟨w, hw, rfl⟩
        have h0 := abs_le.mp (hw 0); have h1 := abs_le.mp (hw 1)
        have hc0 : (M₂ w) 0 = w 0 + w 1 := by
          change (Matrix.mulVec M₂_mat w.ofLp) 0 = _
          simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, M₂_mat]
        have hc1 : (M₂ w) 1 = w 0 - w 1 := by
          change (Matrix.mulVec M₂_mat w.ofLp) 1 = _
          simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, M₂_mat]; ring
        change |(M₂ w) 0| + |(M₂ w) 1| ≤ 2
        rw [hc0, hc1]
        rcases le_total 0 (w 0 + w 1) with ha | ha <;> rcases le_total 0 (w 0 - w 1) with hb | hb <;>
          simp only [abs_of_nonneg, abs_of_nonpos, ha, hb] <;> linarith
    have hvolQ2 : (volume (unitCube 2)).toReal = 4 := by
      have hmeas : MeasurableSet (unitCube 2) := (unitCube_hasHRep 2).isCompact.isClosed.measurableSet
      rw [volume_eq_lintegral_slices (norm_e0 1) hmeas]
      have hsl : ∀ t : ℝ,
          volume { z : Rd 1 | (sliceEquiv (e0 1) (norm_e0 1)).symm (t, z) ∈ unitCube 2 } =
          (Set.Icc (-1 : ℝ) 1).indicator (fun _ => ENNReal.ofReal 2) t := by
        intro t
        have heq1 : { z : Rd 1 | (sliceEquiv (e0 1) (norm_e0 1)).symm (t, z) ∈ unitCube 2 } =
            { z : Rd 1 | |t| ≤ 1 ∧ |z 0| ≤ 1 } := by
          ext z; simp only [unitCube, Set.mem_setOf_eq, Fin.forall_fin_two]
          have h0 : ((sliceEquiv (e0 1) (norm_e0 1)).symm (t, z)) 0 = t := by
            rw [← inner_e0_left, sliceEquiv_symm_inner]
          have h1 : ((sliceEquiv (e0 1) (norm_e0 1)).symm (t, z)) 1 = -(z 0) :=
            sliceEquiv_e0_symm_succ t z 0
          rw [h0, h1, abs_neg]
        rw [heq1, volume_rd1_eq_coord0_image, Set.indicator_apply]
        split_ifs with ht
        · have himg1 : coord0Equiv '' { z : Rd 1 | |t| ≤ 1 ∧ |z 0| ≤ 1 } = Set.Icc (-1 : ℝ) 1 := by
            ext u; constructor
            · rintro ⟨z, ⟨_, hz⟩, rfl⟩; rw [coord0Equiv_apply]; exact abs_le.mp hz
            · intro hu; exact ⟨WithLp.toLp 2 (fun _ : Fin 1 => u), ⟨abs_le.mpr ht, abs_le.mpr hu⟩, rfl⟩
          rw [himg1, Real.volume_Icc]; norm_num
        · have hemp : { z : Rd 1 | |t| ≤ 1 ∧ |z 0| ≤ 1 } = ∅ := by
            ext z; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
            rintro ⟨ht1, _⟩; exact ht (abs_le.mp ht1)
          rw [hemp, Set.image_empty, measure_empty]
      simp_rw [hsl, lintegral_indicator measurableSet_Icc, lintegral_const,
        Measure.restrict_apply_univ, Real.volume_Icc]
      norm_num [ENNReal.toReal_mul]
    simp only [faceVol, hslice, himg, Measure.addHaar_image_linearMap, hdet]
    rw [show |(-2 : ℝ)| = 2 by norm_num, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num), hvolQ2]
    norm_num
  -- Transport `e0 2` to `s • EuclideanSpace.single j 1` via a signed permutation preserving `D_body`.
  let T : Rd 3 ≃ₗᵢ[ℝ] Rd 3 :=
    (permIso (Equiv.swap 0 j)).trans (signIso (fun _ => s) (fun _ => by rcases hs with rfl | rfl <;> norm_num))
  have hTD : T '' D_body = D_body := by
    have hTmem : ∀ y : Rd 3, y ∈ D_body ↔ T y ∈ D_body := by
      intro y
      simp only [D_body_eq_setOf, Set.mem_setOf_eq]
      have hcoord : ∀ k : Fin 3, |(T y) k| = |y (Equiv.swap 0 j k)| := fun k => by
        change |s * y (Equiv.swap 0 j k)| = _
        rw [abs_mul]; rcases hs with rfl | rfl <;> simp
      constructor
      · rintro ⟨hinf, hl1⟩
        refine ⟨fun k => by rw [hcoord k]; exact hinf _, ?_⟩
        rw [hcoord 0, hcoord 1, hcoord 2]
        fin_cases j <;> simp [Equiv.swap_apply_def] <;> linarith
      · rintro ⟨hinf, hl1⟩
        refine ⟨fun k => ?_, ?_⟩
        · have := hinf (Equiv.swap 0 j k)
          rw [hcoord, Equiv.swap_apply_self] at this
          exact this
        · rw [hcoord 0, hcoord 1, hcoord 2] at hl1
          fin_cases j <;> simp [Equiv.swap_apply_def] at hl1 <;> linarith
    ext y; constructor
    · rintro ⟨z, hz, rfl⟩; exact (hTmem z).mp hz
    · intro hy; exact ⟨T.symm y, (hTmem (T.symm y)).mpr (by simpa using hy), by simp⟩
  have hTe0 : T (e0 2) = s • EuclideanSpace.single j (1 : ℝ) := by
    ext k
    change s * (e0 2 (Equiv.swap 0 j k)) = s * (EuclideanSpace.single j (1 : ℝ) k)
    congr 1
    simp only [e0, EuclideanSpace.single, PiLp.single_apply]
    by_cases h : k = j
    · subst h; simp
    · have hne : Equiv.swap (0 : Fin 3) j k ≠ 0 := by
        intro heq
        have := congrArg (Equiv.swap (0 : Fin 3) j) heq
        simp at this; exact h this
      simp [hne, h]
  have hfv := faceVol_linearIsometryEquiv T D_body (norm_e0 2)
  simp only [hTD, hTe0] at hfv
  rw [hfv, hbase]

/-- Each of the 8 triangular facets of `D_body` has 2D area `2√3`. -/
theorem faceVol_D_body_tri (i : Fin 4) :
    faceVol D_body (normalP i) (normalP_norm i) = 2 * Real.sqrt 3 ∧
    faceVol D_body (-normalP i) (by rw [norm_neg]; exact normalP_norm i) = 2 * Real.sqrt 3 := by
  have hPcomp := P_tet_isHPolytope.isCompact
  have hPne := P_tet_isHPolytope.1
  have hnegPcomp : IsCompact (-P_tet) := hPcomp.neg
  have hnegPne : (-P_tet).Nonempty := hPne.neg
  -- For `u = normalP i`, `faceSlice (-P_tet) u` is a singleton `{-vertP i}`!
  have hpos : faceVol D_body (normalP i) (normalP_norm i) = 2 * Real.sqrt 3 := by
    have hslice := faceSlice_add hPcomp hPne hnegPcomp hnegPne (normalP_norm i)
    -- Show `faceSlice (-P_tet) (normalP i)` is a singleton `{y₀}`.
    have hsing : ∃ y₀ : Rd 2, faceSlice (-P_tet) (normalP i) (normalP_norm i) = {y₀} := by
      refine ⟨(sliceEquiv (normalP i) (normalP_norm i) (-vertP i)).2, ?_⟩
      ext y
      simp only [faceSlice, Set.mem_setOf_eq, Set.mem_singleton_iff]
      have hsup_neg : supportFun (-P_tet) (normalP i) = 3 / Real.sqrt 3 := by
        rw [supportFun_neg hPcomp hPne]
        have : -normalP i = (1 / Real.sqrt 3) • vertP i := by simp [normalP, neg_smul]
        rw [this, supportFun_smul_dir hPcomp hPne (by positivity), P_tet_supportFun_vertP]; ring
      constructor
      · intro hy
        let p : Rd 3 := -((sliceEquiv (normalP i) (normalP_norm i)).symm (supportFun (-P_tet) (normalP i), y))
        have hp : p ∈ P_tet := hy
        have hpeq : -p = (sliceEquiv (normalP i) (normalP_norm i)).symm (supportFun (-P_tet) (normalP i), y) :=
          neg_neg _
        have hinner : ⟪vertP i, p⟫ = 3 := by
          have h1 := congrArg (fun z => ⟪normalP i, z⟫) hpeq
          rw [sliceEquiv_symm_inner, hsup_neg, inner_neg_right] at h1
          have h2 : normalP i = (1 / Real.sqrt 3) • (-vertP i) := by simp [normalP, smul_neg, neg_smul]
          rw [h2, inner_smul_left, RCLike.conj_to_real, inner_neg_left] at h1
          have hpos_s : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
          have h3 : (1 / Real.sqrt 3) * ⟪vertP i, p⟫ = (1 / Real.sqrt 3) * 3 := by
            linarith [show -(1 / Real.sqrt 3 * -⟪vertP i, p⟫) = (1 / Real.sqrt 3) * ⟪vertP i, p⟫ by ring,
              show 3 / Real.sqrt 3 = (1 / Real.sqrt 3) * 3 by ring]
          exact mul_left_cancel₀ (by positivity) h3
        -- The only point `p ∈ P_tet` with `⟪vertP i, p⟫ = 3` is `p = vertP i`.
        have hp_eq : p = vertP i := by
          have hsum : ∑ j : Fin 4, ⟪-vertP j, p⟫ = 0 := by
            rw [← sum_inner]
            have : ∑ j : Fin 4, -vertP j = 0 := by rw [Finset.sum_neg_distrib, sum_vertP, neg_zero]
            rw [this, inner_zero_left]
          have hsplit := Finset.add_sum_erase Finset.univ (fun j => ⟪-vertP j, p⟫) (Finset.mem_univ i)
          rw [inner_neg_left, hinner] at hsplit
          have hothers : ∀ j ∈ Finset.univ.erase i, ⟪-vertP j, p⟫ = 1 := by
            intro j hj
            by_contra hne
            have hlt : ⟪-vertP j, p⟫ < 1 := lt_of_le_of_ne (hp j) hne
            have hsum_lt : ∑ k ∈ Finset.univ.erase i, ⟪-vertP k, p⟫ < 3 := by
              calc ∑ k ∈ Finset.univ.erase i, ⟪-vertP k, p⟫
                  < ∑ _k ∈ Finset.univ.erase i, (1 : ℝ) :=
                    Finset.sum_lt_sum (fun k _ => hp k) ⟨j, hj, hlt⟩
                _ = 3 := by simp
            linarith
          ext k
          have h0 := hothers 0; have h1 := hothers 1; have h2 := hothers 2; have h3 := hothers 3
          simp only [inner_neg_left, inner_vertP_eq] at h0 h1 h2 h3 hinner
          match i with
          | 0 =>
            specialize h1 (by simp); specialize h2 (by simp); specialize h3 (by simp)
            match k with
            | 0 => change p 0 = 1; linarith
            | 1 => change p 1 = 1; linarith
            | 2 => change p 2 = 1; linarith
          | 1 =>
            specialize h0 (by simp); specialize h2 (by simp); specialize h3 (by simp)
            match k with
            | 0 => change p 0 = 1; linarith
            | 1 => change p 1 = -1; linarith
            | 2 => change p 2 = -1; linarith
          | 2 =>
            specialize h0 (by simp); specialize h1 (by simp); specialize h3 (by simp)
            match k with
            | 0 => change p 0 = -1; linarith
            | 1 => change p 1 = 1; linarith
            | 2 => change p 2 = -1; linarith
          | 3 =>
            specialize h0 (by simp); specialize h1 (by simp); specialize h2 (by simp)
            match k with
            | 0 => change p 0 = -1; linarith
            | 1 => change p 1 = -1; linarith
            | 2 => change p 2 = 1; linarith
        rw [hp_eq] at hpeq
        have := congrArg (fun z => (sliceEquiv (normalP i) (normalP_norm i) z).2) hpeq
        simpa using this.symm
      · rintro rfl
        have hmem : (sliceEquiv (normalP i) (normalP_norm i)).symm
            (supportFun (-P_tet) (normalP i), (sliceEquiv (normalP i) (normalP_norm i) (-vertP i)).2) = -vertP i := by
          apply (sliceEquiv (normalP i) (normalP_norm i)).injective
          rw [MeasurableEquiv.apply_symm_apply]
          refine Prod.ext ?_ rfl
          rw [sliceEquiv_fst (normalP_norm i), hsup_neg]
          dsimp only
          have : normalP i = (1 / Real.sqrt 3) • (-vertP i) := by simp [normalP, smul_neg, neg_smul]
          rw [this, inner_smul_left, RCLike.conj_to_real, inner_neg_left, inner_neg_right, neg_neg,
            vertP_inner_self]; ring
        rw [hmem]; simpa using vertP_mem_P_tet i
    obtain ⟨y₀, hy₀⟩ := hsing
    simp only [faceVol, D_body]
    rw [hslice, hy₀]
    have hvadd : faceSlice P_tet (normalP i) (normalP_norm i) + {y₀} =
        y₀ +ᵥ faceSlice P_tet (normalP i) (normalP_norm i) := by
      ext z; constructor
      · rintro ⟨a, ha, b, hb, rfl⟩
        rw [Set.mem_singleton_iff.mp hb]
        exact ⟨a, ha, add_comm y₀ a⟩
      · rintro ⟨a, ha, rfl⟩
        exact ⟨a, ha, y₀, rfl, add_comm a y₀⟩
    rw [hvadd, measure_vadd]
    exact faceVol_P_tet i
  refine ⟨hpos, ?_⟩
  -- Use `LinearIsometryEquiv.neg ℝ` which preserves `D_body`.
  let N := LinearIsometryEquiv.neg ℝ (E := Rd 3)
  have hND : N '' D_body = D_body := by
    ext x; constructor
    · rintro ⟨y, hy, rfl⟩
      rw [D_body_eq_setOf] at hy ⊢
      refine ⟨fun j => by simpa [N] using hy.1 j, by simpa [N] using hy.2⟩
    · intro hx
      refine ⟨-x, ?_, by simp [N]⟩
      rw [D_body_eq_setOf] at hx ⊢
      refine ⟨fun j => by simpa using hx.1 j, by simpa using hx.2⟩
  have hfv := faceVol_linearIsometryEquiv N D_body (normalP_norm i)
  rw [hND] at hfv
  simpa [N] using hfv.trans hpos

/-- For any `HasHRep` polytope `K` with nonempty interior, `V3 P_tet (-P_tet) K = (8/3) * B_param K`. -/
theorem V3_P_negP_eq {K : Set (Rd 3)} (hK : HasHRep K) (hKint : (interior K).Nonempty) :
    V3 P_tet (-P_tet) K = (8 / 3) * B_param K := by
  have hP := P_tet_hasHRep
  have hnegP := P_tet_hasHRep.neg
  have hPint : (interior P_tet).Nonempty := ⟨0, zero_mem_interior_P_tet⟩
  have hnegPint : (interior (-P_tet)).Nonempty := by
    refine ⟨0, ?_⟩
    have h0 := zero_mem_interior_P_tet
    obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp isOpen_interior 0 h0
    refine interior_maximal (t := Metric.ball (0 : Rd 3) r) ?_ Metric.isOpen_ball (Metric.mem_ball_self hr)
    intro z hz
    change -z ∈ P_tet
    exact interior_subset (hb (by simpa [Metric.mem_ball, dist_eq_norm] using hz))
  have hDint : (interior D_body).Nonempty := add_nonempty_interior hPint hnegP.nonempty
  -- Expand `V3 D_body D_body K = V3 P P K + 2 V3 P (-P) K + V3 (-P) (-P) K` by bilinearity.
  have hbilin : V3 D_body D_body K =
      V3 P_tet P_tet K + 2 * V3 P_tet (-P_tet) K + V3 (-P_tet) (-P_tet) K := by
    change V3 (P_tet + (-P_tet)) (P_tet + (-P_tet)) K = _
    have hDrep : HasHRep (P_tet + (-P_tet)) := hP.add hnegP
    rw [V3_comm_13, V3_add_right hK hDrep hP hnegP hKint hDint hPint hnegPint]
    have h1 : V3 K (P_tet + (-P_tet)) P_tet = V3 P_tet P_tet K + V3 P_tet (-P_tet) K := by
      rw [V3_comm_23, V3_add_right hK hP hP hnegP hKint hPint hPint hnegPint]
      rw [V3_comm_13 K P_tet P_tet, V3_comm_12 K P_tet (-P_tet), V3_comm_23 P_tet K (-P_tet)]
    have h2 : V3 K (P_tet + (-P_tet)) (-P_tet) = V3 P_tet (-P_tet) K + V3 (-P_tet) (-P_tet) K := by
      rw [V3_comm_23, V3_add_right hK hnegP hP hnegP hKint hnegPint hPint hnegPint]
      rw [V3_comm_13 K (-P_tet) P_tet, V3_comm_12 P_tet (-P_tet) K]
      rw [V3_comm_13 K (-P_tet) (-P_tet)]
    linarith
  -- Compute `3 * V3 D_body D_body K` from the 14 facets of `D_body`.
  have hDdiag := V3_diag_eq_sum_faceVol D_body_isHPolytope hDint hK hKint
  -- Split `U_D` into its 4 disjoint pieces: `U_P`, `-U_P`, `{e_j}`, `{-e_j}`.
  let U₁ : Finset (Rd 3) := U_P
  let U₂ : Finset (Rd 3) := U_P.image (fun u => -u)
  let U₃ : Finset (Rd 3) := Finset.univ.image (fun j : Fin 3 => EuclideanSpace.single j (1 : ℝ))
  let U₄ : Finset (Rd 3) := Finset.univ.image (fun j : Fin 3 => -EuclideanSpace.single j (1 : ℝ))
  have hdisj12 : Disjoint U₁ U₂ := by
    rw [Finset.disjoint_left]
    rintro u hu₁ hu₂
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu₁
    obtain ⟨_, hu₂', hneg⟩ := Finset.mem_image.mp hu₂
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hu₂'
    have h0 := congrArg (fun v => (-Real.sqrt 3) • v) hneg
    simp only [normalP, smul_neg, smul_smul] at h0
    have hmul : -Real.sqrt 3 * -(1 / Real.sqrt 3) = 1 := by field_simp
    simp only [hmul, one_smul] at h0
    fin_cases i <;> fin_cases j <;>
    · dsimp only at h0
      have h0' := congrArg (fun v : Rd 3 => v 0) h0
      have h1' := congrArg (fun v : Rd 3 => v 1) h0
      have h2' := congrArg (fun v : Rd 3 => v 2) h0
      simp only [PiLp.neg_apply, vertP, WithLp.ofLp_toLp, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h0' h1' h2'
      linarith
  have hdisj34 : Disjoint U₃ U₄ := by
    rw [Finset.disjoint_left]
    rintro u hu₃ hu₄
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hu₃
    obtain ⟨k, _, hEq⟩ := Finset.mem_image.mp hu₄
    have := congrArg (fun v : Rd 3 => v j) hEq
    fin_cases j <;> fin_cases k <;> simp at this <;> norm_num at this
  have hdisj12_34 : Disjoint (U₁ ∪ U₂) (U₃ ∪ U₄) := by
    rw [Finset.disjoint_left]
    rintro u hu12 hu34
    have hnz : u 0 ≠ 0 ∧ u 1 ≠ 0 ∧ u 2 ≠ 0 := by
      simp only [U₁, U₂, U_P, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hu12
      have hsq : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      rcases hu12 with ⟨i, rfl⟩ | ⟨_, ⟨i, rfl⟩, rfl⟩ <;> fin_cases i <;>
        simp [normalP, vertP, hsq]
    simp only [U₃, U₄, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hu34
    rcases hu34 with ⟨j, rfl⟩ | ⟨j, rfl⟩ <;> fin_cases j <;> simp at hnz
  let f : Rd 3 → ℝ := fun u => if h : ‖u‖ = 1 then supportFun K u * faceVol D_body u h else 0
  have hsumD : ∑ u ∈ U_D.attach, supportFun K u.1 * faceVol D_body u.1 (D_body_isHPolytope.2.2.1 u.1 u.2) =
      (∑ u ∈ U₁, f u) + (∑ u ∈ U₂, f u) + (∑ u ∈ U₃, f u) + (∑ u ∈ U₄, f u) := by
    have h1 : ∑ u ∈ U_D.attach, supportFun K u.1 * faceVol D_body u.1 (D_body_isHPolytope.2.2.1 u.1 u.2) =
        ∑ u ∈ U_D, f u := by
      rw [← Finset.sum_attach (s := U_D)]
      refine Finset.sum_congr rfl fun u _ => ?_
      simp [f, D_body_isHPolytope.2.2.1 u.1 u.2]
    rw [h1]
    change ∑ u ∈ (U₁ ∪ U₂) ∪ (U₃ ∪ U₄), f u = _
    rw [Finset.sum_union hdisj12_34, Finset.sum_union hdisj12, Finset.sum_union hdisj34]
    ring
  have hU1 : ∑ u ∈ U₁, f u = 3 * V3 P_tet P_tet K := by
    rw [V3_diag_eq_sum_faceVol P_tet_isHPolytope hPint hK hKint]
    rw [← Finset.sum_attach (s := U_P)]
    refine Finset.sum_congr rfl fun u _ => ?_
    rcases u with ⟨u, hu⟩
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
    simp only [f, dif_pos (normalP_norm i)]
    rw [(faceVol_D_body_tri i).1, faceVol_P_tet i]
  have hU2 : ∑ u ∈ U₂, f u = 3 * V3 (-P_tet) (-P_tet) K := by
    -- Compute `3 * V3 (-P_tet) (-P_tet) K` via `IsHPolytope U₂ (-P_tet)`.
    have hPcomp := P_tet_isHPolytope.isCompact
    have hPne := P_tet_isHPolytope.1
    have hnegPcomp : IsCompact (-P_tet) := hPcomp.neg
    have hnegPne : (-P_tet).Nonempty := hPne.neg
    have hnegP_H : IsHPolytope U₂ (-P_tet) := by
      refine ⟨hnegPne, hnegPcomp.isBounded, ?_, ?_⟩
      · intro u hu
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
        rw [norm_neg]; exact P_tet_isHPolytope.2.2.1 v hv
      · ext x; constructor
        · intro hx u _; exact inner_le_supportFun hnegPcomp hx u
        · intro hx
          change -x ∈ P_tet
          rw [P_tet_isHPolytope.2.2.2]
          intro v hv
          have h1 := hx (-v) (Finset.mem_image.mpr ⟨v, hv, rfl⟩)
          rw [supportFun_neg hPcomp hPne, neg_neg, inner_neg_left] at h1
          rw [inner_neg_right]; exact h1
    rw [V3_diag_eq_sum_faceVol hnegP_H hnegPint hK hKint, ← Finset.sum_attach (s := U₂)]
    refine Finset.sum_congr rfl fun u _ => ?_
    obtain ⟨v, hv, hvEq⟩ := Finset.mem_image.mp u.2
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hv
    simp only [f, dif_pos (hnegP_H.2.2.1 u.1 u.2)]
    have huEq : u.1 = -normalP i := by rw [← hvEq, ← hi]
    have hfv_neg : faceVol (-P_tet) (-normalP i) (by rw [norm_neg]; exact normalP_norm i) = 2 * Real.sqrt 3 := by
      let N := LinearIsometryEquiv.neg ℝ (E := Rd 3)
      have hNP : N '' P_tet = -P_tet := by ext z; simp [N]
      have hfv := faceVol_linearIsometryEquiv N P_tet (normalP_norm i)
      simpa [hNP, N] using hfv.trans (faceVol_P_tet i)
    congr 1
    · simp only [huEq]; rw [(faceVol_D_body_tri i).2, hfv_neg]
  have hU3 : ∑ u ∈ U₃, f u = 8 * ∑ j : Fin 3, supportFun K (EuclideanSpace.single j (1 : ℝ)) := by
    rw [Finset.sum_image (fun a _ b _ h => by
      have := congrArg (fun v : Rd 3 => v a) h; fin_cases a <;> fin_cases b <;> simp at this ⊢)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 : ‖EuclideanSpace.single j (1 : ℝ)‖ = 1 := by simp
    simp only [f, dif_pos h1]
    have hfv := faceVol_D_body_axis j 1 (Or.inl rfl)
    simp only [one_smul] at hfv
    rw [hfv]; ring
  have hU4 : ∑ u ∈ U₄, f u = 8 * ∑ j : Fin 3, supportFun K (-EuclideanSpace.single j (1 : ℝ)) := by
    rw [Finset.sum_image (fun a _ b _ h => by
      have := congrArg (fun v : Rd 3 => v a) h; fin_cases a <;> fin_cases b <;> simp at this ⊢)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 : ‖-EuclideanSpace.single j (1 : ℝ)‖ = 1 := by simp
    simp only [f, dif_pos h1]
    have hfv := faceVol_D_body_axis j (-1) (Or.inr rfl)
    simp only [neg_one_smul] at hfv
    rw [hfv]; ring
  rw [hsumD, hU1, hU2, hU3, hU4] at hDdiag
  simp only [B_param, Finset.sum_add_distrib]
  linarith

/-! ### Master mixed-volume inclusion theorem for arbitrary compact convex `K ⊆ ℝ³` -/

/-- **Master mixed-volume inclusion bound:**
Let `K ⊆ ℝ³` be any compact convex body with `P_tet ⊆ K`. If there exist `t : Rd 3` and
nonnegative reals `a, b, c, d ≥ 0` such that
`t +ᵥ (a • P_tet + b • (-P_tet)) ⊆ K + c • P_tet + d • (-P_tet)`,
then
`(a - c) * L_param K + (b - d) * B_param K ≤ (volume K).toReal / (8 / 3)`. -/
theorem mixedVolume_inclusion_bound {K : Set (Rd 3)}
    (hKcomp : IsCompact K) (hKconv : Convex ℝ K) (hPK : P_tet ⊆ K)
    {t : Rd 3} {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hincl : t +ᵥ (a • P_tet + b • (-P_tet)) ⊆ K + c • P_tet + d • (-P_tet)) :
    (a - c) * L_param K + (b - d) * B_param K ≤ (volume K).toReal / (8 / 3) := by
  have hPint : (interior P_tet).Nonempty := ⟨0, zero_mem_interior_P_tet⟩
  have hKint : (interior K).Nonempty := hPint.mono (interior_mono hPK)
  have hnegP := P_tet_hasHRep.neg
  have hnegPint : (interior (-P_tet)).Nonempty := by
    obtain ⟨r, hr, hb0⟩ := Metric.isOpen_iff.mp isOpen_interior 0 zero_mem_interior_P_tet
    refine ⟨0, interior_maximal (t := Metric.ball (0 : Rd 3) r) ?_ Metric.isOpen_ball (Metric.mem_ball_self hr)⟩
    intro z hz
    change -z ∈ P_tet
    exact interior_subset (hb0 (by simpa [Metric.mem_ball, dist_eq_norm] using hz))
  -- First prove the bound for any `HasHRep` polytope `Q ⊇ K` (hence `Q ⊇ P_tet` with nonempty interior).
  have hpoly_bound : ∀ {Q : Set (Rd 3)}, HasHRep Q → K ⊆ Q →
      (a - c) * L_param Q + (b - d) * B_param Q ≤ (volume Q).toReal / (8 / 3) := by
    intro Q hQ hKQ
    have hPQ : P_tet ⊆ Q := hPK.trans hKQ
    have hQint : (interior Q).Nonempty := hKint.mono (interior_mono hKQ)
    -- Add `ε • P_tet` (for any `ε > 0`) on both sides so all coefficients are strictly positive!
    have hpos_bound : ∀ ε : ℝ, 0 < ε →
        (a - c) * L_param Q + (b - d) * B_param Q ≤ (volume Q).toReal / (8 / 3) := by
      intro ε hε
      let a' := a + ε
      let b' := b + ε
      let c' := c + ε
      let d' := d + ε
      have ha' : 0 < a' := by linarith
      have hb' : 0 < b' := by linarith
      have hc' : 0 < c' := by linarith
      have hd' : 0 < d' := by linarith
      have hincl' : t +ᵥ (a' • P_tet + b' • (-P_tet)) ⊆ Q + c' • P_tet + d' • (-P_tet) := by
        have hLHS : t +ᵥ (a' • P_tet + b' • (-P_tet)) =
            (t +ᵥ (a • P_tet + b • (-P_tet))) + (ε • P_tet + ε • (-P_tet)) := by
          have hPsplit : a' • P_tet = a • P_tet + ε • P_tet :=
            Convex.add_smul P_tet_isHPolytope.convex ha hε.le
          have hnPsplit : b' • (-P_tet) = b • (-P_tet) + ε • (-P_tet) :=
            Convex.add_smul hnegP.convex hb hε.le
          rw [hPsplit, hnPsplit]
          ext x; constructor
          · rintro ⟨_, ⟨_, ⟨p₁, hp₁, p₂, hp₂, rfl⟩, _, ⟨q₁, hq₁, q₂, hq₂, rfl⟩, rfl⟩, rfl⟩
            exact ⟨t +ᵥ (p₁ + q₁), ⟨p₁ + q₁, Set.add_mem_add hp₁ hq₁, rfl⟩,
              p₂ + q₂, Set.add_mem_add hp₂ hq₂, by dsimp only [vadd_eq_add]; abel⟩
          · rintro ⟨_, ⟨_, ⟨p₁, hp₁, q₁, hq₁, rfl⟩, rfl⟩, _, ⟨p₂, hp₂, q₂, hq₂, rfl⟩, rfl⟩
            exact ⟨(p₁ + p₂) + (q₁ + q₂),
              Set.add_mem_add (Set.add_mem_add hp₁ hp₂) (Set.add_mem_add hq₁ hq₂),
              by dsimp only [vadd_eq_add]; abel⟩
        have hRHS : Q + c' • P_tet + d' • (-P_tet) =
            (Q + c • P_tet + d • (-P_tet)) + (ε • P_tet + ε • (-P_tet)) := by
          have hPsplit : c' • P_tet = c • P_tet + ε • P_tet :=
            Convex.add_smul P_tet_isHPolytope.convex hc hε.le
          have hnPsplit : d' • (-P_tet) = d • (-P_tet) + ε • (-P_tet) :=
            Convex.add_smul hnegP.convex hd hε.le
          rw [hPsplit, hnPsplit]
          ext x; constructor
          · rintro ⟨_, ⟨q, hq, _, ⟨p₁, hp₁, p₂, hp₂, rfl⟩, rfl⟩, _, ⟨r₁, hr₁, r₂, hr₂, rfl⟩, rfl⟩
            exact ⟨(q + p₁) + r₁, Set.add_mem_add (Set.add_mem_add hq hp₁) hr₁,
              p₂ + r₂, Set.add_mem_add hp₂ hr₂, by dsimp only; abel⟩
          · rintro ⟨_, ⟨_, ⟨q, hq, p₁, hp₁, rfl⟩, r₁, hr₁, rfl⟩, _, ⟨p₂, hp₂, r₂, hr₂, rfl⟩, rfl⟩
            exact ⟨q + (p₁ + p₂), Set.add_mem_add hq (Set.add_mem_add hp₁ hp₂),
              r₁ + r₂, Set.add_mem_add hr₁ hr₂, by dsimp only; abel⟩
        rw [hLHS, hRHS]
        have hinclQ : t +ᵥ (a • P_tet + b • (-P_tet)) ⊆ Q + c • P_tet + d • (-P_tet) :=
          hincl.trans (Set.add_subset_add (Set.add_subset_add hKQ Subset.rfl) Subset.rfl)
        exact Set.add_subset_add hinclQ Subset.rfl
      have hLrep : HasHRep (t +ᵥ (a' • P_tet + b' • (-P_tet))) :=
        ((P_tet_hasHRep.smul ha').add (hnegP.smul hb')).vadd t
      have hLint : (interior (t +ᵥ (a' • P_tet + b' • (-P_tet)))).Nonempty := by
        obtain ⟨z, hz⟩ := add_nonempty_interior (smul_nonempty_interior hPint ha')
          (hnegP.nonempty.smul_set (a := b'))
        obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp isOpen_interior z hz
        refine ⟨t +ᵥ z, interior_maximal (t := Metric.ball (t +ᵥ z) r) ?_ Metric.isOpen_ball (Metric.mem_ball_self hr)⟩
        intro w hw
        exact ⟨w - t, interior_subset (hb (by
          rw [Metric.mem_ball, dist_eq_norm] at hw ⊢
          have : w - t - z = w - (t + z) := by abel
          rwa [this])), by dsimp only [vadd_eq_add]; abel⟩
      have hRrep : HasHRep (Q + c' • P_tet + d' • (-P_tet)) :=
        (hQ.add (P_tet_hasHRep.smul hc')).add (hnegP.smul hd')
      have hRint : (interior (Q + c' • P_tet + d' • (-P_tet))).Nonempty :=
        add_nonempty_interior (add_nonempty_interior hQint P_tet_hasHRep.nonempty.smul_set)
          hnegP.nonempty.smul_set
      have hmono := V3_mono_right P_tet_hasHRep hQ hLrep hRrep hPint hQint hLint hRint hincl'
      rw [V3_vadd_3,
        V3_add_right P_tet_hasHRep hQ (P_tet_hasHRep.smul ha') (hnegP.smul hb') hPint hQint
          (smul_nonempty_interior hPint ha') (smul_nonempty_interior hnegPint hb'),
        V3_smul_right P_tet_hasHRep hQ P_tet_hasHRep hPint hQint hPint ha',
        V3_smul_right P_tet_hasHRep hQ hnegP hPint hQint hnegPint hb',
        V3_add_right P_tet_hasHRep hQ (hQ.add (P_tet_hasHRep.smul hc')) (hnegP.smul hd') hPint hQint
          (add_nonempty_interior hQint P_tet_hasHRep.nonempty.smul_set) (smul_nonempty_interior hnegPint hd'),
        V3_add_right P_tet_hasHRep hQ hQ (P_tet_hasHRep.smul hc') hPint hQint hQint
          (smul_nonempty_interior hPint hc'),
        V3_smul_right P_tet_hasHRep hQ P_tet_hasHRep hPint hQint hPint hc',
        V3_smul_right P_tet_hasHRep hQ hnegP hPint hQint hnegPint hd'] at hmono
      have hPQQ : V3 P_tet Q Q ≤ (volume Q).toReal := by
        rw [← V3_self hQ.convex, V3_comm_13]
        exact V3_mono_right hQ hQ P_tet_hasHRep hQ hQint hQint hPint hQint hPQ
      have hPPQ : V3 P_tet Q P_tet = (8 / 3) * L_param Q := by
        rw [V3_comm_23]; exact V3_P_P_eq hQ hQint
      have hPnPQ : V3 P_tet Q (-P_tet) = (8 / 3) * B_param Q := by
        rw [V3_comm_23]; exact V3_P_negP_eq hQ hQint
      rw [hPPQ, hPnPQ] at hmono
      dsimp only [a', b', c', d'] at hmono
      linarith
    exact hpos_bound 1 zero_lt_one
  -- Approximate `K` from outside by decreasing H-polytopes `K_n`.
  obtain ⟨Useq, Kseq, hHPoly, hKsub, _, _, hKvol, hKsup⟩ :=
    exists_decreasing_hPolytopes_approx hKcomp hKconv ⟨0, hPK zero_mem_P_tet⟩
  have hKrep : ∀ n, HasHRep (Kseq n) := fun n => ⟨Useq n, hHPoly n⟩
  have hLlim : Tendsto (fun n => L_param (Kseq n)) atTop (𝓝 (L_param K)) := by
    simp only [L_param]
    exact tendsto_const_nhds.mul (tendsto_finsetSum _ fun i _ => hKsup (-vertP i))
  have hBlim : Tendsto (fun n => B_param (Kseq n)) atTop (𝓝 (B_param K)) := by
    simp only [B_param]
    exact tendsto_const_nhds.mul (tendsto_finsetSum _ fun j _ =>
      (hKsup (EuclideanSpace.single j (1 : ℝ))).add (hKsup (-EuclideanSpace.single j (1 : ℝ))))
  have hLHS : Tendsto (fun n => (a - c) * L_param (Kseq n) + (b - d) * B_param (Kseq n)) atTop
      (𝓝 ((a - c) * L_param K + (b - d) * B_param K)) :=
    (tendsto_const_nhds.mul hLlim).add (tendsto_const_nhds.mul hBlim)
  have hRHS : Tendsto (fun n => (volume (Kseq n)).toReal / (8 / 3)) atTop
      (𝓝 ((volume K).toReal / (8 / 3))) :=
    hKvol.div_const (8 / 3)
  exact le_of_tendsto_of_tendsto hLHS hRHS (Eventually.of_forall fun n => hpoly_bound (hKrep n) (hKsub n))

end

end EnclosingTetrahedron

