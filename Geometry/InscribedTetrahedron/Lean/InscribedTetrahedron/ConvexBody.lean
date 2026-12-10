import InscribedTetrahedron.TetrahedronCone
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Convex.Measure
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Inscribed regular tetrahedron in every convex body in ℝ³

We prove that every convex body `K ⊆ ℝ³` admits an inscribed non-degenerate regular tetrahedron
(edge length `s > 0`, all four vertices on `frontier K`).

We provide both:
* `exists_inscribed_regularTetrahedron_of_isCompact` for compact convex sets with nonempty interior;
* `exists_inscribed_regularTetrahedron_of_volume_pos` and
  `exists_inscribed_regularTetrahedron_of_isClosed_volume_pos` for bounded convex sets of positive
  Lebesgue volume, together with the equivalence `interior_nonempty_iff_volume_pos`.
-/

open Filter MeasureTheory Metric Set Topology
open scoped RealInnerProductSpace ENNReal

namespace InscribedTetrahedron

noncomputable section

/-! ### Step 1: Maximal inscribed ball around an interior point -/

private theorem exists_frontier_on_segment {K : Set R3} (hclosed : IsClosed K)
    {c₀ y : R3} (hc₀ : c₀ ∈ K) (hy : y ∉ K) :
    ∃ q ∈ frontier K, dist c₀ q ≤ dist c₀ y := by
  let f : ℝ → R3 := fun t => (1 - t) • c₀ + t • y
  have hf_cont : Continuous f := by unfold f; fun_prop
  let S : Set ℝ := Set.Icc (0 : ℝ) 1 ∩ f ⁻¹' K
  have hS_closed : IsClosed S := isClosed_Icc.inter (hclosed.preimage hf_cont)
  have hS_ne : S.Nonempty := ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [f, hc₀]⟩
  have hS_bdd : BddAbove S := ⟨1, fun _ ht => ht.1.2⟩
  let t : ℝ := sSup S
  have ht_mem : t ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
  have ht0 : 0 ≤ t := ht_mem.1.1
  have ht1 : t ≤ 1 := ht_mem.1.2
  have hqK : f t ∈ K := ht_mem.2
  have ht_lt : t < 1 := lt_of_le_of_ne ht1 fun h => by
    have : f 1 ∈ K := h ▸ hqK
    simp [f] at this
    exact hy this
  have hq_not_int : f t ∉ interior K := by
    intro hq_int
    have hopen : IsOpen (f ⁻¹' interior K) := isOpen_interior.preimage hf_cont
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen t hq_int
    let t' : ℝ := min ((t + 1) / 2) (t + δ / 2)
    have ht_lt' : t < t' := lt_min (by linarith) (by linarith)
    have ht'_le1 : t' ≤ 1 := (min_le_left _ _).trans (by linarith)
    have ht'_ball : t' ∈ Metric.ball t δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr ht_lt')]
      have : t' ≤ t + δ / 2 := min_le_right _ _
      linarith
    have ht'_in : f t' ∈ interior K := hball ht'_ball
    have ht'_mem : t' ∈ S :=
      ⟨⟨ht0.trans ht_lt'.le, ht'_le1⟩, Set.mem_preimage.mpr (interior_subset ht'_in)⟩
    have : t' ≤ t := le_csSup hS_bdd ht'_mem
    linarith
  have hq_front : f t ∈ frontier K := ⟨subset_closure hqK, hq_not_int⟩
  refine ⟨f t, hq_front, ?_⟩
  have hsub : c₀ - f t = t • (c₀ - y) := by
    simp only [f]
    module
  rw [dist_eq_norm, dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0]
  exact mul_le_of_le_one_left (norm_nonneg _) ht1

/-- Every compact convex body in `ℝ³` contains a closed ball `closedBall c₀ r` (`r > 0`)
tangent to `frontier K` at some point `p ∈ frontier K`. -/
theorem exists_maximal_inscribed_ball {K : Set R3}
    (hcomp : IsCompact K) (hint : (interior K).Nonempty) :
    ∃ (c₀ p : R3) (r : ℝ),
      0 < r ∧ p ∈ frontier K ∧ dist c₀ p = r ∧ Metric.closedBall c₀ r ⊆ K := by
  obtain ⟨c₀, hc₀⟩ := hint
  have hclosed : IsClosed K := hcomp.isClosed
  obtain ⟨R, hR⟩ := hcomp.isBounded.subset_closedBall c₀
  let y : R3 := c₀ + (max R 0 + 1) • e3
  have hy : y ∉ K := by
    intro hyK
    have hle := mem_closedBall.mp (hR hyK)
    have hdist : dist y c₀ = max R 0 + 1 := by
      rw [dist_eq_norm]
      simp only [y, add_sub_cancel_left, norm_smul, norm_e3, mul_one, Real.norm_eq_abs]
      exact abs_of_pos (by positivity)
    linarith [le_max_left R 0]
  obtain ⟨q₀, hq₀, _⟩ := exists_frontier_on_segment hclosed (interior_subset hc₀) hy
  have hfront_comp : IsCompact (frontier K) :=
    hcomp.of_isClosed_subset isClosed_frontier (frontier_subset_closure.trans hclosed.closure_eq.subset)
  obtain ⟨p, hp_front, hp_min⟩ :=
    hfront_comp.exists_isMinOn ⟨q₀, hq₀⟩ (continuous_const.dist continuous_id).continuousOn
  let r : ℝ := dist c₀ p
  have hr_pos : 0 < r := by
    obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.mp isOpen_interior c₀ hc₀
    have hp_not_ball : p ∉ Metric.ball c₀ r₀ := fun hp => hp_front.2 (hball hp)
    rw [Metric.mem_ball, dist_comm, not_lt] at hp_not_ball
    exact hr₀.trans_le hp_not_ball
  have hball_sub : Metric.ball c₀ r ⊆ K := by
    intro x hx
    by_contra hxK
    obtain ⟨q, hq_front, hq_le⟩ := exists_frontier_on_segment hclosed (interior_subset hc₀) hxK
    have hmin : r ≤ dist c₀ q := hp_min hq_front
    have hx_lt : dist c₀ x < r := by simpa [dist_comm] using Metric.mem_ball.mp hx
    linarith
  have hclosedBall_sub : Metric.closedBall c₀ r ⊆ K := by
    rw [← closure_ball c₀ hr_pos.ne']
    exact closure_minimal hball_sub hclosed
  exact ⟨c₀, p, r, hr_pos, hp_front, rfl, hclosedBall_sub⟩

/-! ### Step 2: Normalization to `0 ∈ frontier K'`, `closedBall (r • e3) r ⊆ K' ⊆ {z ≥ 0}` -/

/-- Rigid motion normalizing `K` so that `0 ∈ frontier K'`, `closedBall (r • e3) r ⊆ K'`,
and `K'` lies in the upper half-space `{x | 0 ≤ ⟪x, e3⟫}`. -/
theorem exists_normalized_isometry {K : Set R3}
    (hcomp : IsCompact K) (hconv : Convex ℝ K) (hint : (interior K).Nonempty) :
    ∃ (T : R3 ≃ᵢ R3) (r : ℝ),
      0 < r ∧
      IsCompact (T '' K) ∧
      Convex ℝ (T '' K) ∧
      (0 : R3) ∈ frontier (T '' K) ∧
      Metric.closedBall (r • e3) r ⊆ T '' K ∧
      ∀ x ∈ T '' K, 0 ≤ ⟪x, e3⟫ := by
  obtain ⟨c₀, p, r, hr_pos, hp_front, hdist_p, hball_sub⟩ :=
    exists_maximal_inscribed_ball hcomp hint
  let n : R3 := (r⁻¹) • (c₀ - p)
  have hn : ‖n‖ = 1 := by
    simp only [n, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr_pos)]
    rw [← dist_eq_norm, hdist_p, inv_mul_cancel₀ hr_pos.ne']
  obtain ⟨U, hU⟩ := exists_linearIsometryEquiv_map_unit hn
  let T : R3 ≃ᵢ R3 := (IsometryEquiv.addRight (-p)).trans U.toIsometryEquiv
  have hT_apply : ∀ x : R3, T x = U (x - p) := fun x => by
    simp [T, sub_eq_add_neg]
  have hT_p : T p = 0 := by simp [hT_apply]
  have hT_c0 : T c₀ = r • e3 := by
    rw [hT_apply]
    have hc0_eq : c₀ - p = r • n := by
      simp [n, smul_smul, mul_inv_cancel₀ hr_pos.ne']
    rw [hc0_eq, map_smul, hU]
  let K' : Set R3 := T '' K
  have hcomp' : IsCompact K' := hcomp.image T.continuous
  have hconv' : Convex ℝ K' := by
    intro x hx y hy a b ha hb hab
    obtain ⟨x₀, hx₀, rfl⟩ := hx
    obtain ⟨y₀, hy₀, rfl⟩ := hy
    refine ⟨a • x₀ + b • y₀, hconv hx₀ hy₀ ha hb hab, ?_⟩
    rw [hT_apply, hT_apply, hT_apply]
    have hlin : a • x₀ + b • y₀ - p = a • (x₀ - p) + b • (y₀ - p) := by
      calc a • x₀ + b • y₀ - p
          = a • x₀ + b • y₀ - (a + b) • p := by rw [hab, one_smul]
        _ = a • (x₀ - p) + b • (y₀ - p) := by module
    rw [hlin, map_add, map_smul, map_smul]
  have h0_front : (0 : R3) ∈ frontier K' := by
    rw [← hT_p, show frontier K' = T '' frontier K from T.toHomeomorph.image_frontier K |>.symm]
    exact mem_image_of_mem T hp_front
  have hball' : Metric.closedBall (r • e3) r ⊆ K' := by
    intro y hy
    refine ⟨T.symm y, hball_sub ?_, T.apply_symm_apply y⟩
    rw [Metric.mem_closedBall, ← T.dist_eq, T.apply_symm_apply, hT_c0]
    exact Metric.mem_closedBall.mp hy
  have hhalf : ∀ y ∈ K', 0 ≤ ⟪y, e3⟫ := by
    intro y hy
    by_contra hneg
    push Not at hneg
    have hy_ne : y ≠ 0 := by
      intro h0
      rw [h0, inner_zero_left] at hneg
      exact lt_irrefl 0 hneg
    have hy_norm_pos : 0 < ‖y‖ ^ 2 := pow_pos (norm_pos_iff.mpr hy_ne) 2
    let t : ℝ := (-r * ⟪y, e3⟫) / ‖y‖ ^ 2
    have ht_pos : 0 < t := div_pos (by nlinarith) hy_norm_pos
    have hball_open : Metric.ball (r • e3) r ⊆ interior K' :=
      interior_maximal (Metric.ball_subset_closedBall.trans hball') Metric.isOpen_ball
    have hb_in : (-t • y) ∈ Metric.ball (r • e3) r := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hsq : ‖-t • y - r • e3‖ ^ 2 < r ^ 2 := by
        rw [← real_inner_self_eq_norm_sq]
        simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
          RCLike.conj_to_real, real_inner_self_eq_norm_sq, norm_e3, one_pow]
        rw [real_inner_comm y e3]
        have ht_def : t * ‖y‖ ^ 2 = -r * ⟪y, e3⟫ := div_mul_cancel₀ _ hy_norm_pos.ne'
        have hstep :
            -t * (-t * ‖y‖ ^ 2 - r * ⟪y, e3⟫) - r * (-t * ⟪y, e3⟫ - r * 1) =
              r ^ 2 + t * (r * ⟪y, e3⟫) := by
          calc -t * (-t * ‖y‖ ^ 2 - r * ⟪y, e3⟫) - r * (-t * ⟪y, e3⟫ - r * 1)
              = t * (t * ‖y‖ ^ 2) + 2 * t * r * ⟪y, e3⟫ + r ^ 2 := by ring
            _ = t * (-r * ⟪y, e3⟫) + 2 * t * r * ⟪y, e3⟫ + r ^ 2 := by rw [ht_def]
            _ = r ^ 2 + t * (r * ⟪y, e3⟫) := by ring
        rw [hstep]
        nlinarith [mul_neg_of_pos_of_neg ht_pos (mul_neg_of_pos_of_neg hr_pos hneg)]
      nlinarith [norm_nonneg (-t • y - r • e3)]
    have h0_eq : (1 / (1 + t)) • (-t • y) + (t / (1 + t)) • y = 0 := by
      rw [smul_smul, ← add_smul]
      have : 1 / (1 + t) * -t + t / (1 + t) = 0 := by field_simp; ring
      rw [this, zero_smul]
    have h0_int : (0 : R3) ∈ interior K' := by
      rw [← h0_eq]
      exact hconv'.combo_interior_closure_mem_interior (hball_open hb_in) (subset_closure hy)
        (by positivity) (by positivity) (by field_simp)
    exact h0_front.2 h0_int
  exact ⟨T, r, hr_pos, hcomp', hconv', h0_front, hball', hhalf⟩

/-! ### Step 3: Strictly-bottomed convex approximation `approxBody` -/

/-- The convex hull of `closedBall (r • e3) r` and `(1 - ε) • K' + ε • (r • e3)`, written
explicitly as a continuous image of `closedBall (r • e3) r × K' × [0, 1]`. -/
def approxBody (K' : Set R3) (r ε : ℝ) : Set R3 :=
  { y | ∃ a ∈ Metric.closedBall (r • e3) r, ∃ x ∈ K', ∃ t ∈ Set.Icc (0 : ℝ) 1,
      y = (1 - t) • a + t • ((1 - ε) • x + ε • (r • e3)) }

private theorem closedBall_inner_e3_nonneg {r : ℝ} (hr : 0 < r) {a : R3}
    (ha : a ∈ Metric.closedBall (r • e3) r) : 0 ≤ ⟪a, e3⟫ := by
  have hle : ‖a - r • e3‖ ^ 2 ≤ r ^ 2 := by
    have := Metric.mem_closedBall.mp ha
    rw [dist_eq_norm] at this
    nlinarith [norm_nonneg (a - r • e3)]
  rw [← real_inner_self_eq_norm_sq] at hle
  simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, real_inner_self_eq_norm_sq, norm_e3, one_pow] at hle
  rw [real_inner_comm a e3] at hle
  nlinarith [sq_nonneg ‖a‖]

private theorem closedBall_eq_zero_of_inner_e3_eq_zero {r : ℝ} {a : R3}
    (ha : a ∈ Metric.closedBall (r • e3) r) (hz : ⟪a, e3⟫ = 0) : a = 0 := by
  have hle : ‖a - r • e3‖ ^ 2 ≤ r ^ 2 := by
    have := Metric.mem_closedBall.mp ha
    rw [dist_eq_norm] at this
    nlinarith [norm_nonneg (a - r • e3)]
  rw [← real_inner_self_eq_norm_sq] at hle
  simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, real_inner_self_eq_norm_sq, norm_e3, one_pow] at hle
  rw [real_inner_comm a e3, hz] at hle
  have hnorm0 : ‖a‖ = 0 := by nlinarith [norm_nonneg a]
  exact norm_eq_zero.mp hnorm0

private theorem isCompact_approxBody {K' : Set R3} (hcomp : IsCompact K') (r ε : ℝ) :
    IsCompact (approxBody K' r ε) := by
  let S : Set ((R3 × R3) × ℝ) :=
    (Metric.closedBall (r • e3) r ×ˢ K') ×ˢ Set.Icc (0 : ℝ) 1
  have hS : IsCompact S := ((isCompact_closedBall _ _).prod hcomp).prod isCompact_Icc
  let f : (R3 × R3) × ℝ → R3 := fun p =>
    (1 - p.2) • p.1.1 + p.2 • ((1 - ε) • p.1.2 + ε • (r • e3))
  have hf : Continuous f := by unfold f; fun_prop
  have heq : approxBody K' r ε = f '' S := by
    ext y
    constructor
    · rintro ⟨a, ha, x, hx, t, ht, rfl⟩
      exact ⟨((a, x), t), ⟨⟨ha, hx⟩, ht⟩, rfl⟩
    · rintro ⟨⟨⟨a, x⟩, t⟩, ⟨⟨ha, hx⟩, ht⟩, rfl⟩
      exact ⟨a, ha, x, hx, t, ht, rfl⟩
  rw [heq]
  exact hS.image hf

private theorem convex_approxBody {K' : Set R3} (hconv : Convex ℝ K') (r ε : ℝ) :
    Convex ℝ (approxBody K' r ε) := by
  intro y₁ hy₁ y₂ hy₂ α β hα hβ hαβ
  obtain ⟨a₁, ha₁, x₁, hx₁, t₁, ht₁, rfl⟩ := hy₁
  obtain ⟨a₂, ha₂, x₂, hx₂, t₂, ht₂, rfl⟩ := hy₂
  let t : ℝ := α * t₁ + β * t₂
  have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 := by
    constructor <;> nlinarith [ht₁.1, ht₁.2, ht₂.1, ht₂.2]
  by_cases ht0 : t = 0
  · have hαt1 : α * t₁ = 0 := by nlinarith [ht₁.1, ht₂.1]
    have hβt2 : β * t₂ = 0 := by nlinarith [ht₁.1, ht₂.1]
    refine ⟨α • a₁ + β • a₂, convex_closedBall _ _ ha₁ ha₂ hα hβ hαβ,
      x₁, hx₁, 0, ⟨le_rfl, zero_le_one⟩, ?_⟩
    simp only [sub_zero, smul_add, smul_smul]
    have h1 : α * (1 - t₁) = α := by linarith
    have h2 : β * (1 - t₂) = β := by linarith
    have h3 : α * (t₁ * (1 - ε)) = 0 := by linear_combination (1 - ε) * hαt1
    have h4 : α * (t₁ * (ε * r)) = 0 := by linear_combination (ε * r) * hαt1
    have h5 : β * (t₂ * (1 - ε)) = 0 := by linear_combination (1 - ε) * hβt2
    have h6 : β * (t₂ * (ε * r)) = 0 := by linear_combination (ε * r) * hβt2
    rw [h1, h2, h3, h4, h5, h6]
    module
  · by_cases ht1 : t = 1
    · have h1m : α * (1 - t₁) + β * (1 - t₂) = 0 := by linarith
      have hα1 : α * (1 - t₁) = 0 := by nlinarith [ht₁.2, ht₂.2]
      have hβ1 : β * (1 - t₂) = 0 := by nlinarith [ht₁.2, ht₂.2]
      have hαt1 : α * t₁ = α := by linarith
      have hβt2 : β * t₂ = β := by linarith
      refine ⟨a₁, ha₁, α • x₁ + β • x₂, hconv hx₁ hx₂ hα hβ hαβ, 1, ⟨zero_le_one, le_rfl⟩, ?_⟩
      simp only [sub_self, zero_smul, zero_add, smul_add, smul_smul]
      have h3 : α * (t₁ * (1 - ε)) = (1 - ε) * α := by linear_combination (1 - ε) * hαt1
      have h4 : β * (t₂ * (1 - ε)) = (1 - ε) * β := by linear_combination (1 - ε) * hβt2
      have h5 : α * (t₁ * (ε * r)) + β * (t₂ * (ε * r)) = ε * r := by
        linear_combination (ε * r) * hαt1 + (ε * r) * hβt2 + (ε * r) * hαβ
      rw [hα1, hβ1, h3, h4]
      calc (0 : ℝ) • a₁ + (((1 - ε) * α) • x₁ + (α * (t₁ * (ε * r))) • e3) +
            ((0 : ℝ) • a₂ + (((1 - ε) * β) • x₂ + (β * (t₂ * (ε * r))) • e3))
          = ((1 - ε) * α) • x₁ + ((1 - ε) * β) • x₂ +
              (α * (t₁ * (ε * r)) + β * (t₂ * (ε * r))) • e3 := by module
        _ = (1 * ((1 - ε) * α)) • x₁ + (1 * ((1 - ε) * β)) • x₂ + (1 * (ε * r)) • e3 := by
            rw [h5]; module
    · have ht_pos : 0 < t := lt_of_le_of_ne ht_mem.1 (Ne.symm ht0)
      have h1t_pos : 0 < 1 - t := sub_pos.mpr (lt_of_le_of_ne ht_mem.2 ht1)
      let p₁ : ℝ := α * (1 - t₁) / (1 - t)
      let p₂ : ℝ := β * (1 - t₂) / (1 - t)
      let q₁ : ℝ := α * t₁ / t
      let q₂ : ℝ := β * t₂ / t
      have hp1 : 0 ≤ p₁ := div_nonneg (mul_nonneg hα (sub_nonneg.mpr ht₁.2)) h1t_pos.le
      have hp2 : 0 ≤ p₂ := div_nonneg (mul_nonneg hβ (sub_nonneg.mpr ht₂.2)) h1t_pos.le
      have hp12 : p₁ + p₂ = 1 := by
        dsimp only [p₁, p₂]
        rw [← add_div, div_eq_one_iff_eq h1t_pos.ne']
        linarith
      have hq1 : 0 ≤ q₁ := div_nonneg (mul_nonneg hα ht₁.1) ht_pos.le
      have hq2 : 0 ≤ q₂ := div_nonneg (mul_nonneg hβ ht₂.1) ht_pos.le
      have hq12 : q₁ + q₂ = 1 := by
        dsimp only [q₁, q₂]
        rw [← add_div, div_eq_one_iff_eq ht_pos.ne']
      refine ⟨p₁ • a₁ + p₂ • a₂, convex_closedBall _ _ ha₁ ha₂ hp1 hp2 hp12,
        q₁ • x₁ + q₂ • x₂, hconv hx₁ hx₂ hq1 hq2 hq12, t, ht_mem, ?_⟩
      have hmp1 : (1 - t) * p₁ = α * (1 - t₁) := mul_div_cancel₀ _ h1t_pos.ne'
      have hmp2 : (1 - t) * p₂ = β * (1 - t₂) := mul_div_cancel₀ _ h1t_pos.ne'
      have hmq1 : t * q₁ = α * t₁ := mul_div_cancel₀ _ ht_pos.ne'
      have hmq2 : t * q₂ = β * t₂ := mul_div_cancel₀ _ ht_pos.ne'
      simp only [smul_add, smul_smul]
      rw [hmp1, hmp2]
      have hx1 : t * ((1 - ε) * q₁) = α * (t₁ * (1 - ε)) := by
        calc t * ((1 - ε) * q₁) = (1 - ε) * (t * q₁) := by ring
          _ = (1 - ε) * (α * t₁) := by rw [hmq1]
          _ = α * (t₁ * (1 - ε)) := by ring
      have hx2 : t * ((1 - ε) * q₂) = β * (t₂ * (1 - ε)) := by
        calc t * ((1 - ε) * q₂) = (1 - ε) * (t * q₂) := by ring
          _ = (1 - ε) * (β * t₂) := by rw [hmq2]
          _ = β * (t₂ * (1 - ε)) := by ring
      have heps : t * (ε * r) = α * (t₁ * (ε * r)) + β * (t₂ * (ε * r)) := by
        dsimp only [t]; ring
      rw [hx1, hx2, heps, add_smul]
      abel

private theorem closedBall_subset_approxBody {K' : Set R3} (hK'_ne : K'.Nonempty) (r ε : ℝ) :
    Metric.closedBall (r • e3) r ⊆ approxBody K' r ε := by
  intro a ha
  obtain ⟨x, hx⟩ := hK'_ne
  exact ⟨a, ha, x, hx, 0, ⟨le_rfl, zero_le_one⟩, by simp⟩

private theorem approxBody_subset {K' : Set R3} (hconv : Convex ℝ K') {r ε : ℝ}
    (hr : 0 < r) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hball : Metric.closedBall (r • e3) r ⊆ K') :
    approxBody K' r ε ⊆ K' := by
  rintro y ⟨a, ha, x, hx, t, ht, rfl⟩
  have hc_mem : r • e3 ∈ K' := hball (Metric.mem_closedBall_self hr.le)
  have hbx : (1 - ε) • x + ε • (r • e3) ∈ K' :=
    hconv hx hc_mem (sub_nonneg.mpr hε1) hε0 (by ring)
  exact hconv (hball ha) hbx (sub_nonneg.mpr ht.2) ht.1 (by ring)

private theorem approxBody_inner_nonneg {K' : Set R3} {r ε : ℝ}
    (hr : 0 < r) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hhalf : ∀ x ∈ K', 0 ≤ ⟪x, e3⟫) :
    ∀ y ∈ approxBody K' r ε, 0 ≤ ⟪y, e3⟫ := by
  rintro y ⟨a, ha, x, hx, t, ht, rfl⟩
  simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
    norm_e3, one_pow]
  have ha_ge := closedBall_inner_e3_nonneg hr ha
  have hx_ge := hhalf x hx
  have hterm : 0 ≤ (1 - ε) * ⟪x, e3⟫ + ε * (r * 1) := by nlinarith
  nlinarith [ht.1, ht.2]

private theorem approxBody_eq_zero_of_inner_eq_zero {K' : Set R3} {r ε : ℝ}
    (hr : 0 < r) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hhalf : ∀ x ∈ K', 0 ≤ ⟪x, e3⟫) :
    ∀ y ∈ approxBody K' r ε, ⟪y, e3⟫ = 0 → y = 0 := by
  rintro y ⟨a, ha, x, hx, t, ht, rfl⟩ hz
  simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
    norm_e3, one_pow] at hz
  have ha_ge := closedBall_inner_e3_nonneg hr ha
  have hx_ge := hhalf x hx
  have hterm_pos : 0 < (1 - ε) * ⟪x, e3⟫ + ε * r := by nlinarith
  have ht0 : t = 0 := by nlinarith [ht.1, ht.2]
  have haz : ⟪a, e3⟫ = 0 := by nlinarith [ht0]
  have ha0 : a = 0 := closedBall_eq_zero_of_inner_e3_eq_zero ha haz
  simp [ht0, ha0]

private theorem ball_subset_approxBody {K' : Set R3} {r ε δ : ℝ} {y : R3}
    (hr : 0 < r) (hε0 : 0 < ε) (hε_half : ε ≤ 1 / 2) (hδ : 0 < δ)
    (hy_ball : Metric.ball y δ ⊆ K')
    (hε_small : ε * ‖y - r • e3‖ < δ / 4) :
    Metric.ball y (δ / 4) ⊆ approxBody K' r ε := by
  intro z hz
  have hz_lt : ‖z - y‖ < δ / 4 := by
    simpa [Metric.mem_ball, dist_eq_norm] using hz
  have h1e_pos : 0 < 1 - ε := by linarith
  let x : R3 := (1 - ε)⁻¹ • (z - ε • (r • e3))
  have hx_diff : x - y = (1 - ε)⁻¹ • ((z - y) + ε • (y - r • e3)) := by
    simp only [x]
    have h1 : (1 - ε) • y = y - ε • y := by module
    calc (1 - ε)⁻¹ • (z - ε • (r • e3)) - y
        = (1 - ε)⁻¹ • (z - ε • (r • e3)) - (1 - ε)⁻¹ • ((1 - ε) • y) := by
          rw [inv_smul_smul₀ h1e_pos.ne']
      _ = (1 - ε)⁻¹ • (z - ε • (r • e3) - (1 - ε) • y) := by rw [← smul_sub]
      _ = (1 - ε)⁻¹ • ((z - y) + ε • (y - r • e3)) := by
          congr 1; rw [h1]; module
  have hx_in : x ∈ Metric.ball y δ := by
    rw [Metric.mem_ball, dist_eq_norm, hx_diff, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr h1e_pos)]
    have htri : ‖(z - y) + ε • (y - r • e3)‖ ≤ ‖z - y‖ + ε * ‖y - r • e3‖ := by
      calc ‖(z - y) + ε • (y - r • e3)‖
          ≤ ‖z - y‖ + ‖ε • (y - r • e3)‖ := norm_add_le _ _
        _ = ‖z - y‖ + ε * ‖y - r • e3‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε0]
    have hnum : ‖(z - y) + ε • (y - r • e3)‖ < δ / 2 := by linarith
    have hinv_le : (1 - ε)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ h1e_pos (by norm_num)]
      linarith
    calc (1 - ε)⁻¹ * ‖(z - y) + ε • (y - r • e3)‖
        < (1 - ε)⁻¹ * (δ / 2) := mul_lt_mul_of_pos_left hnum (inv_pos.mpr h1e_pos)
      _ ≤ 2 * (δ / 2) := mul_le_mul_of_nonneg_right hinv_le (by linarith)
      _ = δ := by ring
  refine ⟨r • e3, Metric.mem_closedBall_self hr.le, x, hy_ball hx_in,
    1, ⟨zero_le_one, le_rfl⟩, ?_⟩
  simp only [sub_self, zero_smul, zero_add, one_smul, x, smul_inv_smul₀ h1e_pos.ne']
  abel

/-! ### Step 4: Radial boundary function `radialBound` for strictly-bottomed bodies -/

/-- Radial distance from `0` to `frontier L` in direction `u`. -/
def radialBound (L : Set R3) (u : R3) : ℝ :=
  sSup { s : ℝ | 0 ≤ s ∧ s • u ∈ L }

private theorem radialBound_bddAbove {L : Set R3} (hcomp : IsCompact L) {u : R3} (hu : ‖u‖ = 1) :
    BddAbove { s : ℝ | 0 ≤ s ∧ s • u ∈ L } := by
  obtain ⟨M, hM⟩ := hcomp.isBounded.subset_closedBall (0 : R3)
  refine ⟨max M 0, ?_⟩
  rintro s ⟨hs0, hsu⟩
  have hle := mem_closedBall_zero_iff.mp (hM hsu)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs0, hu, mul_one] at hle
  exact hle.trans (le_max_left M 0)

private theorem radialBound_nonneg {L : Set R3} (hcomp : IsCompact L) (h0 : (0 : R3) ∈ L)
    {u : R3} (hu : ‖u‖ = 1) : 0 ≤ radialBound L u :=
  le_csSup (radialBound_bddAbove hcomp hu) ⟨le_rfl, by simpa using h0⟩

private theorem radialBound_smul_mem {L : Set R3} (hcomp : IsCompact L) (h0 : (0 : R3) ∈ L)
    {u : R3} (hu : ‖u‖ = 1) : radialBound L u • u ∈ L := by
  let S : Set ℝ := { s : ℝ | 0 ≤ s ∧ s • u ∈ L }
  have hS_closed : IsClosed S :=
    isClosed_Ici.inter (hcomp.isClosed.preimage (continuous_id.smul continuous_const))
  have hS_ne : S.Nonempty := ⟨0, le_rfl, by simpa using h0⟩
  exact (hS_closed.csSup_mem hS_ne (radialBound_bddAbove hcomp hu)).2

private theorem radialBound_smul_mem_frontier {L : Set R3} (hcomp : IsCompact L)
    (h0 : (0 : R3) ∈ L) {u : R3} (hu : ‖u‖ = 1) :
    radialBound L u • u ∈ frontier L := by
  refine ⟨subset_closure (radialBound_smul_mem hcomp h0 hu), ?_⟩
  intro hint
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp isOpen_interior _ hint
  have hmem : (radialBound L u + δ / 2) • u ∈ L := by
    apply interior_subset
    apply hball
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : (radialBound L u + δ / 2) • u - radialBound L u • u = (δ / 2) • u := by module
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (half_pos hδ), hu, mul_one]
    linarith
  have hge : 0 ≤ radialBound L u + δ / 2 :=
    add_nonneg (radialBound_nonneg hcomp h0 hu) (half_pos hδ).le
  have hle : radialBound L u + δ / 2 ≤ radialBound L u :=
    le_csSup (radialBound_bddAbove hcomp hu) ⟨hge, hmem⟩
  linarith

private theorem two_mul_r_mul_inner_le_radialBound {L : Set R3} {r : ℝ}
    (hcomp : IsCompact L) (hr : 0 < r) (hball : Metric.closedBall (r • e3) r ⊆ L)
    {u : R3} (hu : u ∈ upperHemisphere) :
    2 * r * ⟪u, e3⟫ ≤ radialBound L u := by
  refine le_csSup (radialBound_bddAbove hcomp hu.1) ⟨by nlinarith [hu.2], hball ?_⟩
  rw [Metric.mem_closedBall, dist_eq_norm]
  have hsq : ‖(2 * r * ⟪u, e3⟫) • u - r • e3‖ ^ 2 = r ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, real_inner_self_eq_norm_sq, hu.1, norm_e3, one_pow,
      real_inner_comm e3 u]
    ring
  nlinarith [norm_nonneg ((2 * r * ⟪u, e3⟫) • u - r • e3)]

private theorem radialBound_eq_zero_of_inner_eq_zero {L : Set R3}
    (hcomp : IsCompact L) (h0 : (0 : R3) ∈ L)
    (hstrict : ∀ x ∈ L, ⟪x, e3⟫ = 0 → x = 0)
    {u : R3} (hu : ‖u‖ = 1) (hz : ⟪u, e3⟫ = 0) :
    radialBound L u = 0 := by
  refine le_antisymm ?_ (radialBound_nonneg hcomp h0 hu)
  refine csSup_le ⟨0, le_rfl, by simpa using h0⟩ ?_
  rintro s ⟨hs0, hsu⟩
  have hinner : ⟪s • u, e3⟫ = 0 := by
    rw [inner_smul_left, RCLike.conj_to_real, hz, mul_zero]
  have hzero : s • u = 0 := hstrict _ hsu hinner
  have hu_ne : u ≠ 0 := by
    intro h; rw [h, norm_zero] at hu; norm_num at hu
  rcases smul_eq_zero.mp hzero with rfl | h
  · exact le_rfl
  · exact absurd h hu_ne

private theorem continuousOn_radialBound {L : Set R3} {r : ℝ}
    (hcomp : IsCompact L) (hconv : Convex ℝ L) (hr : 0 < r)
    (hball : Metric.closedBall (r • e3) r ⊆ L)
    (hstrict : ∀ x ∈ L, ⟪x, e3⟫ = 0 → x = 0) :
    ContinuousOn (radialBound L) upperHemisphere := by
  have h0 : (0 : R3) ∈ L := hball (by rw [Metric.mem_closedBall, dist_eq_norm, zero_sub,
    norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hr, norm_e3, mul_one])
  rw [continuousOn_iff_continuous_restrict]
  refine SeqContinuous.continuous ?_
  intro u_seq u hlim
  have hlim_val : Tendsto (fun n => (u_seq n : R3)) atTop (𝓝 (u : R3)) :=
    continuous_subtype_val.continuousAt.tendsto.comp hlim
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Upper bound: eventually radialBound L (u_seq n) < radialBound L u + ε
  have hupper : ∀ᶠ n in atTop, radialBound L (u_seq n) < radialBound L u + ε := by
    by_contra hnot
    rw [Filter.not_eventually] at hnot
    obtain ⟨ψ, hψ_mono, hψ_ge⟩ := Filter.extraction_of_frequently_atTop hnot
    obtain ⟨M, hM⟩ := hcomp.isBounded.subset_closedBall (0 : R3)
    have hbdd_seq : ∀ k, radialBound L (u_seq (ψ k)) ∈ Set.Icc (0 : ℝ) (max M 0) := by
      intro k
      refine ⟨radialBound_nonneg hcomp h0 (u_seq (ψ k)).2.1, ?_⟩
      have hmem := radialBound_smul_mem hcomp h0 (u_seq (ψ k)).2.1
      have hle := mem_closedBall_zero_iff.mp (hM hmem)
      rw [norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (radialBound_nonneg hcomp h0 (u_seq (ψ k)).2.1),
        (u_seq (ψ k)).2.1, mul_one] at hle
      exact hle.trans (le_max_left M 0)
    obtain ⟨s, _, χ, hχ_mono, hs_lim⟩ := isCompact_Icc.tendsto_subseq hbdd_seq
    have hu_sub : Tendsto (fun j => (u_seq (ψ (χ j)) : R3)) atTop (𝓝 (u : R3)) :=
      hlim_val.comp (hψ_mono.comp hχ_mono).tendsto_atTop
    have hsu_mem : s • (u : R3) ∈ L :=
      hcomp.isClosed.mem_of_tendsto (hs_lim.smul hu_sub)
        (Eventually.of_forall fun j => radialBound_smul_mem hcomp h0 (u_seq (ψ (χ j))).2.1)
    have hs_ge : radialBound L u + ε ≤ s :=
      ge_of_tendsto hs_lim (Eventually.of_forall fun j => not_lt.mp (hψ_ge (χ j)))
    have hs_nonneg : 0 ≤ s := by
      linarith [radialBound_nonneg hcomp h0 u.2.1]
    have hs_le : s ≤ radialBound L u :=
      le_csSup (radialBound_bddAbove hcomp u.2.1) ⟨hs_nonneg, hsu_mem⟩
    linarith
  -- Lower bound: eventually radialBound L u - ε < radialBound L (u_seq n)
  have hlower : ∀ᶠ n in atTop, radialBound L u - ε < radialBound L (u_seq n) := by
    by_cases hz : ⟪(u : R3), e3⟫ = 0
    · refine Eventually.of_forall fun n => ?_
      rw [radialBound_eq_zero_of_inner_eq_zero hcomp h0 hstrict u.2.1 hz]
      linarith [radialBound_nonneg hcomp h0 (u_seq n).2.1]
    · have hz_pos : 0 < ⟪(u : R3), e3⟫ := lt_of_le_of_ne u.2.2 (Ne.symm hz)
      have h2r : 2 * r * ⟪(u : R3), e3⟫ ≤ radialBound L u :=
        two_mul_r_mul_inner_le_radialBound hcomp hr hball u.2
      by_cases hsmall : radialBound L u - ε < 0
      · refine Eventually.of_forall fun n => ?_
        linarith [radialBound_nonneg hcomp h0 (u_seq n).2.1]
      · push Not at hsmall
        let w_s : ℝ := r * ⟪(u : R3), e3⟫
        have hw_lt : w_s < radialBound L u := by dsimp [w_s]; linarith
        let s' : ℝ := max ((radialBound L u + w_s) / 2) (radialBound L u - ε / 2)
        have hs'_gt_w : w_s < s' := lt_of_lt_of_le (by linarith) (le_max_left _ _)
        have hs'_lt : s' < radialBound L u := max_lt (by linarith) (by linarith)
        have hs'_gt_eps : radialBound L u - ε < s' :=
          lt_of_lt_of_le (by linarith) (le_max_right _ _)
        have hs'_pos : 0 < s' := lt_of_le_of_lt hsmall hs'_gt_eps
        have hw_ball : w_s • (u : R3) ∈ Metric.ball (r • e3) r := by
          rw [Metric.mem_ball, dist_eq_norm]
          have hsq : ‖w_s • (u : R3) - r • e3‖ ^ 2 < r ^ 2 := by
            rw [← real_inner_self_eq_norm_sq]
            simp only [w_s, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
              RCLike.conj_to_real, real_inner_self_eq_norm_sq, u.2.1, norm_e3, one_pow]
            rw [real_inner_comm (u : R3) e3]
            have hring :
                r * ⟪(u : R3), e3⟫ * (r * ⟪(u : R3), e3⟫ * 1 - r * ⟪(u : R3), e3⟫) -
                  r * (r * ⟪(u : R3), e3⟫ * ⟪(u : R3), e3⟫ - r * 1) =
                r ^ 2 - r ^ 2 * ⟪(u : R3), e3⟫ ^ 2 := by ring
            rw [hring]
            nlinarith [mul_pos (sq_pos_of_pos hr) (sq_pos_of_pos hz_pos)]
          nlinarith [norm_nonneg (w_s • (u : R3) - r • e3)]
        have hw_int : w_s • (u : R3) ∈ interior L :=
          interior_maximal (Metric.ball_subset_closedBall.trans hball) Metric.isOpen_ball hw_ball
        have hs'_int : s' • (u : R3) ∈ interior L := by
          let lam : ℝ := (radialBound L u - s') / (radialBound L u - w_s)
          have hden : 0 < radialBound L u - w_s := sub_pos.mpr hw_lt
          have hlam_pos : 0 < lam := div_pos (sub_pos.mpr hs'_lt) hden
          have h1lam_nonneg : 0 ≤ 1 - lam := by
            dsimp only [lam]
            rw [sub_nonneg, div_le_one hden]
            linarith
          have hcombo :
              lam • (w_s • (u : R3)) + (1 - lam) • (radialBound L u • (u : R3)) =
                s' • (u : R3) := by
            rw [smul_smul, smul_smul, ← add_smul]
            congr 1
            dsimp only [lam]
            field_simp [hden.ne']
            ring
          rw [← hcombo]
          exact hconv.combo_interior_closure_mem_interior hw_int
            (subset_closure (radialBound_smul_mem hcomp h0 u.2.1))
            hlam_pos h1lam_nonneg (by ring)
        have hev : ∀ᶠ n in atTop, s' • (u_seq n : R3) ∈ interior L :=
          (tendsto_const_nhds.smul hlim_val).eventually (isOpen_interior.mem_nhds hs'_int)
        refine hev.mono fun n hn => ?_
        have hle : s' ≤ radialBound L (u_seq n) :=
          le_csSup (radialBound_bddAbove hcomp (u_seq n).2.1) ⟨hs'_pos.le, interior_subset hn⟩
        linarith
  have hboth := hupper.and hlower
  rw [Filter.eventually_atTop] at hboth
  obtain ⟨N, hN⟩ := hboth
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq, abs_lt]
  have ⟨h1, h2⟩ := hN n hn
  dsimp [Set.restrict]
  constructor <;> linarith

/-! ### Step 5 & 6: Inscribed regular tetrahedron theorems -/

private theorem exists_inscribed_regularTetrahedron_strictlyBottomed {L : Set R3} {r : ℝ}
    (hcomp : IsCompact L) (hconv : Convex ℝ L) (hr : 0 < r)
    (hball : Metric.closedBall (r • e3) r ⊆ L)
    (hstrict : ∀ x ∈ L, ⟪x, e3⟫ = 0 → x = 0) :
    ∃ (a : Fin 4 → R3) (s : ℝ),
      2 * r * (Real.sqrt 2 / (3 * Real.sqrt 3)) ≤ s ∧
      a 0 = 0 ∧
      (∀ i : Fin 3, a i.succ ∈ frontier L) ∧
      (∀ i, a i ∈ L) ∧
      (∀ i j : Fin 4, i ≠ j → dist (a i) (a j) = s) := by
  have h0 : (0 : R3) ∈ L := hball (by rw [Metric.mem_closedBall, dist_eq_norm, zero_sub,
    norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hr, norm_e3, mul_one])
  obtain ⟨u, s, hs_ge, hu_mem, hu_inner, hu_eq⟩ :=
    exists_equilateralCone_equal (c := 2 * r) (by positivity)
      (continuousOn_radialBound hcomp hconv hr hball hstrict)
      (fun v hv hz => radialBound_eq_zero_of_inner_eq_zero hcomp h0 hstrict hv.1 hz)
      (fun v hv => two_mul_r_mul_inner_le_radialBound hcomp hr hball hv)
  have hs_pos : 0 < s := lt_of_lt_of_le (by positivity) hs_ge
  let a : Fin 4 → R3 := Fin.cons 0 (fun i => s • u i)
  have ha_front : ∀ i : Fin 3, a i.succ ∈ frontier L := by
    intro i
    simp only [a, Fin.cons_succ, ← hu_eq i]
    exact radialBound_smul_mem_frontier hcomp h0 (hu_mem i).1
  have ha_mem : ∀ i : Fin 4, a i ∈ L := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [a] using h0
    · exact hcomp.isClosed.closure_eq ▸ frontier_subset_closure (ha_front j)
  have ha_dist : ∀ i j : Fin 4, i ≠ j → dist (a i) (a j) = s := by
    intro i j
    refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j <;> intro hij
    · exact absurd rfl hij
    · simp only [a, Fin.cons_zero, Fin.cons_succ, dist_eq_norm, zero_sub, norm_neg,
        norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos, (hu_mem j').1, mul_one]
    · simp only [a, Fin.cons_zero, Fin.cons_succ, dist_eq_norm, sub_zero,
        norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos, (hu_mem i').1, mul_one]
    · have hij' : i' ≠ j' := fun h => hij (by rw [h])
      simp only [a, Fin.cons_succ, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs,
        abs_of_pos hs_pos]
      have hdiff : ‖u i' - u j'‖ = 1 := by
        have hsq : ‖u i' - u j'‖ ^ 2 = 1 := by
          rw [← real_inner_self_eq_norm_sq]
          simp only [inner_sub_left, inner_sub_right, real_inner_self_eq_norm_sq,
            (hu_mem i').1, (hu_mem j').1, one_pow, hu_inner i' j' hij', hu_inner j' i' hij'.symm]
          ring
        nlinarith [norm_nonneg (u i' - u j')]
      rw [hdiff, mul_one]
  exact ⟨a, s, hs_ge, rfl, ha_front, ha_mem, ha_dist⟩

private theorem exists_inscribed_regularTetrahedron_normalized {K' : Set R3} {r : ℝ}
    (hcomp : IsCompact K') (hconv : Convex ℝ K') (hr : 0 < r)
    (h0_front : (0 : R3) ∈ frontier K')
    (hball : Metric.closedBall (r • e3) r ⊆ K')
    (hhalf : ∀ x ∈ K', 0 ≤ ⟪x, e3⟫) :
    ∃ (a : Fin 4 → R3) (s : ℝ),
      0 < s ∧
      (∀ i, a i ∈ frontier K') ∧
      (∀ i j : Fin 4, i ≠ j → dist (a i) (a j) = s) := by
  have hK'_ne : K'.Nonempty := ⟨r • e3, hball (Metric.mem_closedBall_self hr.le)⟩
  let eps : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 2)
  have heps_pos : ∀ n, 0 < eps n := fun n => by dsimp [eps]; positivity
  have heps_half : ∀ n, eps n ≤ 1 / 2 := fun n => by
    dsimp [eps]
    refine one_div_le_one_div_of_le (by norm_num) ?_
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have heps_lt1 : ∀ n, eps n < 1 := fun n => lt_of_le_of_lt (heps_half n) (by norm_num)
  have hstep : ∀ n : ℕ, ∃ (a : Fin 4 → R3) (s : ℝ),
      2 * r * (Real.sqrt 2 / (3 * Real.sqrt 3)) ≤ s ∧
      a 0 = 0 ∧
      (∀ i : Fin 3, a i.succ ∈ frontier (approxBody K' r (eps n))) ∧
      (∀ i, a i ∈ K') ∧
      (∀ i j : Fin 4, i ≠ j → dist (a i) (a j) = s) := by
    intro n
    obtain ⟨a, s, hs, ha0, hfr, hmem, hdist⟩ :=
      exists_inscribed_regularTetrahedron_strictlyBottomed
        (isCompact_approxBody hcomp r (eps n))
        (convex_approxBody hconv r (eps n))
        hr
        (closedBall_subset_approxBody hK'_ne r (eps n))
        (approxBody_eq_zero_of_inner_eq_zero hr (heps_pos n) (heps_lt1 n) hhalf)
    have hsub := approxBody_subset hconv hr (heps_pos n).le (heps_lt1 n).le hball
    exact ⟨a, s, hs, ha0, hfr, fun i => hsub (hmem i), hdist⟩
  choose a_seq s_seq hs_ge ha0_seq hfr_seq hmem_seq hdist_seq using hstep
  have hpi_comp : IsCompact (Set.pi Set.univ (fun _ : Fin 4 => K')) :=
    isCompact_univ_pi fun _ => hcomp
  obtain ⟨a, ha_mem, φ, hφ_mono, hφ_lim⟩ :=
    hpi_comp.tendsto_subseq (fun n i _ => hmem_seq n i)
  have hφ_lim_i : ∀ i : Fin 4, Tendsto (fun k => a_seq (φ k) i) atTop (𝓝 (a i)) := fun i =>
    (continuous_apply i).continuousAt.tendsto.comp hφ_lim
  let s : ℝ := dist (a 0) (a 1)
  have hs_lim : Tendsto (fun k => s_seq (φ k)) atTop (𝓝 s) := by
    have h := (hφ_lim_i 0).dist (hφ_lim_i 1)
    have heq : (fun k => dist (a_seq (φ k) 0) (a_seq (φ k) 1)) = (fun k => s_seq (φ k)) := by
      ext k
      exact hdist_seq (φ k) 0 1 (by decide)
    rwa [heq] at h
  have hs_pos : 0 < s := by
    have hle : 2 * r * (Real.sqrt 2 / (3 * Real.sqrt 3)) ≤ s :=
      ge_of_tendsto hs_lim (Eventually.of_forall fun k => hs_ge (φ k))
    exact lt_of_lt_of_le (by positivity) hle
  have ha_dist : ∀ i j : Fin 4, i ≠ j → dist (a i) (a j) = s := by
    intro i j hij
    have h := (hφ_lim_i i).dist (hφ_lim_i j)
    have heq : (fun k => dist (a_seq (φ k) i) (a_seq (φ k) j)) = (fun k => s_seq (φ k)) := by
      ext k
      exact hdist_seq (φ k) i j hij
    rw [heq] at h
    exact tendsto_nhds_unique h hs_lim
  have ha0 : a 0 = 0 := by
    have h0_lim : Tendsto (fun k => a_seq (φ k) 0) atTop (𝓝 (0 : R3)) := by
      simp [ha0_seq]
    exact tendsto_nhds_unique (hφ_lim_i 0) h0_lim
  have ha_front : ∀ i : Fin 4, a i ∈ frontier K' := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · rwa [ha0]
    · refine ⟨subset_closure (ha_mem j.succ (Set.mem_univ _)), ?_⟩
      intro hint
      obtain ⟨δ, hδ, hball_y⟩ := Metric.isOpen_iff.mp isOpen_interior _ hint
      have heps_lim : Tendsto (fun k => eps (φ k)) atTop (𝓝 0) := by
        have hnat : Tendsto (fun k : ℕ => ((φ k : ℝ) + 2)) atTop atTop :=
          tendsto_atTop_add_const_right _ 2
            (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop)
        exact tendsto_const_nhds.div_atTop hnat
      have hev1 : ∀ᶠ k in atTop, eps (φ k) * ‖a j.succ - r • e3‖ < δ / 4 := by
        have hmul : Tendsto (fun k => eps (φ k) * ‖a j.succ - r • e3‖) atTop (𝓝 0) := by
          simpa using heps_lim.mul_const ‖a j.succ - r • e3‖
        exact hmul.eventually (gt_mem_nhds (by positivity))
      have hev2 : ∀ᶠ k in atTop, a_seq (φ k) j.succ ∈ Metric.ball (a j.succ) (δ / 4) :=
        (hφ_lim_i j.succ).eventually (Metric.ball_mem_nhds _ (by positivity))
      obtain ⟨k, hk1, hk2⟩ := (hev1.and hev2).exists
      have hsub_approx :
          Metric.ball (a j.succ) (δ / 4) ⊆ approxBody K' r (eps (φ k)) :=
        ball_subset_approxBody hr (heps_pos (φ k)) (heps_half (φ k)) hδ
          (hball_y.trans interior_subset) hk1
      have hmem_int : a_seq (φ k) j.succ ∈ interior (approxBody K' r (eps (φ k))) :=
        interior_maximal hsub_approx Metric.isOpen_ball hk2
      exact (hfr_seq (φ k) j).2 hmem_int
  exact ⟨a, s, hs_pos, ha_front, ha_dist⟩

/-- **Main Theorem (compact convex body):** Every compact convex set in `ℝ³` with nonempty
interior admits an inscribed regular tetrahedron of positive edge length `s > 0`, with all
four vertices on `frontier K` (hence in `K`, and with its convex hull contained in `K`). -/
theorem exists_inscribed_regularTetrahedron_of_isCompact
    {K : Set R3} (hcomp : IsCompact K) (hconv : Convex ℝ K) (hint : (interior K).Nonempty) :
    ∃ (a : Fin 4 → R3) (s : ℝ),
      0 < s ∧
      (∀ i, a i ∈ frontier K) ∧
      (∀ i, a i ∈ K) ∧
      convexHull ℝ (Set.range a) ⊆ K ∧
      (∀ i j : Fin 4, i ≠ j → dist (a i) (a j) = s) := by
  obtain ⟨T, r, hr, hcomp', hconv', h0_front, hball', hhalf'⟩ :=
    exists_normalized_isometry hcomp hconv hint
  obtain ⟨b, s, hs_pos, hb_front, hb_dist⟩ :=
    exists_inscribed_regularTetrahedron_normalized hcomp' hconv' hr h0_front hball' hhalf'
  let a : Fin 4 → R3 := fun i => T.symm (b i)
  have ha_front : ∀ i, a i ∈ frontier K := by
    intro i
    have hbi := hb_front i
    rw [show frontier (T '' K) = T '' frontier K from
      (T.toHomeomorph.image_frontier K).symm] at hbi
    obtain ⟨x, hx, hTx⟩ := hbi
    have : a i = x := by simp [a, ← hTx]
    rwa [this]
  have ha_mem : ∀ i, a i ∈ K := fun i =>
    hcomp.isClosed.closure_eq ▸ frontier_subset_closure (ha_front i)
  have ha_hull : convexHull ℝ (Set.range a) ⊆ K :=
    convexHull_min (Set.range_subset_iff.mpr ha_mem) hconv
  have ha_dist : ∀ i j : Fin 4, i ≠ j → dist (a i) (a j) = s := fun i j hij => by
    simp only [a, T.symm.dist_eq, hb_dist i j hij]
  exact ⟨a, s, hs_pos, ha_front, ha_mem, ha_hull, ha_dist⟩

/-! ### Volume characterization and bounded positive-volume corollaries -/

/-- A convex set in `ℝ³` has nonempty interior if and only if it has positive Lebesgue volume. -/
theorem interior_nonempty_iff_volume_pos {K : Set R3} (hconv : Convex ℝ K) :
    (interior K).Nonempty ↔ 0 < volume K := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
    exact (Metric.measure_ball_pos volume x hr).trans_le
      (measure_mono (hball.trans interior_subset))
  · intro hvol
    by_contra hnot
    have hne_top : affineSpan ℝ K ≠ ⊤ := by
      intro htop
      exact hnot (hconv.interior_nonempty_iff_affineSpan_eq_top.mpr htop)
    have hzero : volume K = 0 :=
      measure_mono_null (subset_affineSpan ℝ K) (Measure.addHaar_affineSubspace volume _ hne_top)
    exact (hzero ▸ hvol).false

/-- Every bounded set in `ℝ³` has finite Lebesgue volume. -/
theorem volume_lt_top_of_isBounded {K : Set R3} (hbd : Bornology.IsBounded K) :
    volume K < ⊤ :=
  hbd.measure_lt_top

/-- **Main Theorem (bounded positive-volume convex body):** Every bounded convex set in `ℝ³`
with positive Lebesgue volume admits an inscribed regular tetrahedron of positive edge length
`s > 0`, with all four vertices on `frontier K` and convex hull inside `closure K`. -/
theorem exists_inscribed_regularTetrahedron_of_volume_pos
    {K : Set R3} (hbd : Bornology.IsBounded K) (hconv : Convex ℝ K) (hvol : 0 < volume K) :
    ∃ (a : Fin 4 → R3) (s : ℝ),
      0 < s ∧
      (∀ i, a i ∈ frontier K) ∧
      convexHull ℝ (Set.range a) ⊆ closure K ∧
      (∀ i j : Fin 4, i ≠ j → dist (a i) (a j) = s) := by
  have hint : (interior K).Nonempty := (interior_nonempty_iff_volume_pos hconv).mpr hvol
  have hcomp_cl : IsCompact (closure K) := hbd.isCompact_closure
  have hconv_cl : Convex ℝ (closure K) := hconv.closure
  have hint_cl : (interior (closure K)).Nonempty :=
    hint.mono (interior_mono subset_closure)
  obtain ⟨a, s, hs_pos, ha_front_cl, _, ha_hull, ha_dist⟩ :=
    exists_inscribed_regularTetrahedron_of_isCompact hcomp_cl hconv_cl hint_cl
  have hfront_eq : frontier (closure K) = frontier K := by
    simp only [frontier, closure_closure,
      hconv.interior_closure_eq_interior_of_nonempty_interior hint]
  exact ⟨a, s, hs_pos, fun i => hfront_eq ▸ ha_front_cl i, ha_hull, ha_dist⟩

/-- **Main Theorem (closed bounded positive-volume convex body):** Every closed bounded convex
set in `ℝ³` with positive Lebesgue volume admits an inscribed regular tetrahedron of positive
edge length `s > 0`, with all four vertices on `frontier K ⊆ K` and convex hull inside `K`. -/
theorem exists_inscribed_regularTetrahedron_of_isClosed_volume_pos
    {K : Set R3} (hclosed : IsClosed K) (hbd : Bornology.IsBounded K)
    (hconv : Convex ℝ K) (hvol : 0 < volume K) :
    ∃ (a : Fin 4 → R3) (s : ℝ),
      0 < s ∧
      (∀ i, a i ∈ frontier K) ∧
      (∀ i, a i ∈ K) ∧
      convexHull ℝ (Set.range a) ⊆ K ∧
      (∀ i j : Fin 4, i ≠ j → dist (a i) (a j) = s) := by
  obtain ⟨a, s, hs_pos, ha_front, ha_hull, ha_dist⟩ :=
    exists_inscribed_regularTetrahedron_of_volume_pos hbd hconv hvol
  rw [hclosed.closure_eq] at ha_hull
  have ha_mem : ∀ i, a i ∈ K := fun i =>
    hclosed.closure_eq ▸ frontier_subset_closure (ha_front i)
  exact ⟨a, s, hs_pos, ha_front, ha_mem, ha_hull, ha_dist⟩

end

end InscribedTetrahedron
