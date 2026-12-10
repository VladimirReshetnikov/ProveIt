import InscribedTetrahedron.SimplexEqualValue
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Equilateral cone equal-value theorem on the upper hemisphere

Using half-turns in `ℝ³` and the dual basis of the three standard cube-diagonal unit vectors,
we construct a continuous family of equilateral unit-vector triples `(u 0, u 1, u 2)` on the
closed upper hemisphere parameterized by `stdSimplex2`, and apply `exists_equal_on_stdSimplex2`
to prove that any continuous function on the upper hemisphere vanishing on the equator and
bounded below by `c * u₂` takes the same value `s ≥ c * √2 / (3 * √3)` on some triple of unit
vectors with pairwise inner product `1 / 2`.
-/

open Set
open scoped RealInnerProductSpace

namespace InscribedTetrahedron

/-- Three-dimensional Euclidean space `ℝ³`. -/
abbrev R3 := EuclideanSpace ℝ (Fin 3)

noncomputable section

/-- The north pole `(0, 0, 1) ∈ ℝ³`. -/
def e3 : R3 := !₂[(0 : ℝ), 0, 1]

/-- The closed upper hemisphere `{u ∈ S² | ⟪u, e3⟫ ≥ 0}`. -/
def upperHemisphere : Set R3 :=
  { u | ‖u‖ = 1 ∧ 0 ≤ ⟪u, e3⟫ }

@[simp] theorem inner_e3 (x : R3) : ⟪x, e3⟫ = x 2 := by
  simp [e3, PiLp.inner_apply, Fin.sum_univ_three]

@[simp] theorem e3_inner (x : R3) : ⟪e3, x⟫ = x 2 := by
  rw [real_inner_comm, inner_e3]

@[simp] theorem norm_e3 : ‖e3‖ = 1 := by
  have h : ‖e3‖ ^ 2 = 1 := by
    simp [e3, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  nlinarith [norm_nonneg e3]

/-- Half-turn (180° rotation) around the axis `a + b`. When `‖a‖ = ‖b‖ = 1` and `a + b ≠ 0`,
it is a linear isometry sending `a ↦ b`. -/
def halfTurn (a b x : R3) : R3 :=
  ((2 * ⟪x, a + b⟫) / ‖a + b‖ ^ 2) • (a + b) - x

theorem halfTurn_inner {a b : R3} (hab : a + b ≠ 0) (x y : R3) :
    ⟪halfTurn a b x, halfTurn a b y⟫ = ⟪x, y⟫ := by
  have hnorm : ‖a + b‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hab)
  have hself : ⟪a + b, a + b⟫ = ‖a + b‖ ^ 2 := real_inner_self_eq_norm_sq (a + b)
  simp only [halfTurn, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, hself, real_inner_comm (a + b) y]
  field_simp [hnorm]
  ring

theorem halfTurn_norm {a b : R3} (hab : a + b ≠ 0) (x : R3) :
    ‖halfTurn a b x‖ = ‖x‖ := by
  have hsq : ‖halfTurn a b x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, halfTurn_inner hab]
  nlinarith [norm_nonneg (halfTurn a b x), norm_nonneg x]

theorem halfTurn_sub (a b x y : R3) :
    halfTurn a b x - halfTurn a b y = halfTurn a b (x - y) := by
  simp only [halfTurn, inner_sub_left]
  rw [mul_sub, sub_div, sub_smul]
  abel

theorem halfTurn_dist {a b : R3} (hab : a + b ≠ 0) (x y : R3) :
    dist (halfTurn a b x) (halfTurn a b y) = dist x y := by
  rw [dist_eq_norm, dist_eq_norm, halfTurn_sub, halfTurn_norm hab]

theorem halfTurn_involutive {a b : R3} (hab : a + b ≠ 0) (x : R3) :
    halfTurn a b (halfTurn a b x) = x := by
  have hnorm : ‖a + b‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hab)
  have hself : ⟪a + b, a + b⟫ = ‖a + b‖ ^ 2 := real_inner_self_eq_norm_sq (a + b)
  have hcoef : ⟪halfTurn a b x, a + b⟫ = ⟪x, a + b⟫ := by
    simp only [halfTurn, inner_sub_left, inner_smul_left, RCLike.conj_to_real, hself]
    field_simp [hnorm]
    ring
  change ((2 * ⟪halfTurn a b x, a + b⟫) / ‖a + b‖ ^ 2) • (a + b) - halfTurn a b x = x
  rw [hcoef]
  unfold halfTurn
  abel

theorem halfTurn_zero (a b : R3) : halfTurn a b 0 = 0 := by
  simp [halfTurn]

theorem halfTurn_apply_left {a b : R3} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : a + b ≠ 0) :
    halfTurn a b a = b := by
  have hnorm : ‖a + b‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hab)
  have hsq : ‖a + b‖ ^ 2 = 2 * ⟪a, a + b⟫ := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, real_inner_self_eq_norm_sq, ha, hb,
      real_inner_comm b a]
    ring
  simp only [halfTurn, hsq, div_self (hsq ▸ hnorm), one_smul]
  abel

/-- The half-turn `halfTurn a b` packaged as a linear isometry equivalence when `a + b ≠ 0`. -/
def halfTurnLinearIsometryEquiv {a b : R3} (hab : a + b ≠ 0) : R3 ≃ₗᵢ[ℝ] R3 where
  toFun := halfTurn a b
  invFun := halfTurn a b
  left_inv := halfTurn_involutive hab
  right_inv := halfTurn_involutive hab
  map_add' x y := by
    simp only [halfTurn, inner_add_left, mul_add, add_div, add_smul]
    abel
  map_smul' c x := by
    simp only [halfTurn, inner_smul_left, RCLike.conj_to_real, RingHom.id_apply, smul_sub,
      smul_smul]
    congr 1
    ring_nf
  norm_map' := halfTurn_norm hab

/-- Every unit vector in `ℝ³` can be mapped to `e3` by a linear isometry equivalence. -/
theorem exists_linearIsometryEquiv_map_unit {n : R3} (hn : ‖n‖ = 1) :
    ∃ U : R3 ≃ₗᵢ[ℝ] R3, U n = e3 := by
  by_cases h : n + e3 = 0
  · refine ⟨LinearIsometryEquiv.neg ℝ, ?_⟩
    change -n = e3
    exact neg_eq_iff_add_eq_zero.mpr h
  · exact ⟨halfTurnLinearIsometryEquiv h, halfTurn_apply_left hn norm_e3 h⟩

/-- Three unit vectors in `ℝ³` with pairwise inner product `1 / 2` (edge directions of a regular
tetrahedron inscribed in the unit cube). -/
def stdVec : Fin 3 → R3
  | 0 => (1 / Real.sqrt 2) • !₂[(0 : ℝ), 1, 1]
  | 1 => (1 / Real.sqrt 2) • !₂[(1 : ℝ), 0, 1]
  | 2 => (1 / Real.sqrt 2) • !₂[(1 : ℝ), 1, 0]

theorem stdVec_norm (i : Fin 3) : ‖stdVec i‖ = 1 := by
  have h2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq : ‖stdVec i‖ ^ 2 = 1 := by
    fin_cases i <;>
    · simp only [stdVec, norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr h2),
        mul_pow, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      norm_num [Real.sq_sqrt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
  nlinarith [norm_nonneg (stdVec i)]

theorem stdVec_inner_ne {i j : Fin 3} (hij : i ≠ j) : ⟪stdVec i, stdVec j⟫ = 1 / 2 := by
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | skip
  all_goals
    simp only [stdVec, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
      PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    norm_num
    field_simp
    linarith [hsq2]

/-- Unnormalized dual direction `m(t) = (1 - 2t₀, 1 - 2t₁, 1 - 2t₂)`. -/
def dualDir (t : Fin 3 → ℝ) : R3 :=
  !₂[1 - 2 * t 0, 1 - 2 * t 1, 1 - 2 * t 2]

/-- Normalized dual direction `n(t) = m(t) / ‖m(t)‖`. -/
def unitDualDir (t : Fin 3 → ℝ) : R3 :=
  (‖dualDir t‖⁻¹) • dualDir t

/-- Continuous family of equilateral triples on `upperHemisphere` parameterized by `stdSimplex2`. -/
def coneVec (i : Fin 3) (t : Fin 3 → ℝ) : R3 :=
  halfTurn (unitDualDir t) e3 (stdVec i)

theorem dualDir_norm_sq_ge {t : Fin 3 → ℝ} (ht : t ∈ stdSimplex2) :
    1 / 3 ≤ ‖dualDir t‖ ^ 2 := by
  have hsum := ht.2
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  simp only [dualDir, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  nlinarith [sq_nonneg (t 0 - t 1), sq_nonneg (t 1 - t 2), sq_nonneg (t 2 - t 0)]

theorem dualDir_norm_sq_le {t : Fin 3 → ℝ} (ht : t ∈ stdSimplex2) :
    ‖dualDir t‖ ^ 2 ≤ 3 := by
  have h0 := ht.1 0
  have h1 := ht.1 1
  have h2 := ht.1 2
  have hsum := ht.2
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  simp only [dualDir, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  nlinarith

theorem dualDir_ne_zero {t : Fin 3 → ℝ} (ht : t ∈ stdSimplex2) : dualDir t ≠ 0 := by
  intro h
  have hge := dualDir_norm_sq_ge ht
  rw [h, norm_zero] at hge
  norm_num at hge

theorem dualDir_norm_pos {t : Fin 3 → ℝ} (ht : t ∈ stdSimplex2) : 0 < ‖dualDir t‖ :=
  norm_pos_iff.mpr (dualDir_ne_zero ht)

theorem dualDir_norm_le_sqrt_three {t : Fin 3 → ℝ} (ht : t ∈ stdSimplex2) :
    ‖dualDir t‖ ≤ Real.sqrt 3 := by
  rw [← Real.sqrt_sq (norm_nonneg _)]
  exact Real.sqrt_le_sqrt (dualDir_norm_sq_le ht)

theorem unitDualDir_norm {t : Fin 3 → ℝ} (ht : t ∈ stdSimplex2) : ‖unitDualDir t‖ = 1 := by
  simp [unitDualDir, norm_smul, inv_mul_cancel₀ (dualDir_norm_pos ht).ne']

theorem unitDualDir_add_e3_ne_zero {t : Fin 3 → ℝ} (ht : t ∈ stdSimplex2) :
    unitDualDir t + e3 ≠ 0 := by
  intro h
  have hpos := dualDir_norm_pos ht
  have h0 : (unitDualDir t + e3) 0 = 0 := congrArg (fun v : R3 => v 0) h
  have h1 : (unitDualDir t + e3) 1 = 0 := congrArg (fun v : R3 => v 1) h
  have h2 : (unitDualDir t + e3) 2 = 0 := congrArg (fun v : R3 => v 2) h
  simp only [PiLp.add_apply, unitDualDir, PiLp.smul_apply, smul_eq_mul, e3,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at h0 h1 h2
  have hd0 : dualDir t 0 = 1 - 2 * t 0 := by simp [dualDir]
  have hd1 : dualDir t 1 = 1 - 2 * t 1 := by simp [dualDir]
  have hd2 : dualDir t 2 = 1 - 2 * t 2 := by simp [dualDir]
  rw [hd0] at h0; rw [hd1] at h1; rw [hd2] at h2
  have ht0 : 1 - 2 * t 0 = 0 := by
    have : ‖dualDir t‖⁻¹ * (1 - 2 * t 0) = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left (inv_ne_zero hpos.ne')
  have ht1 : 1 - 2 * t 1 = 0 := by
    have : ‖dualDir t‖⁻¹ * (1 - 2 * t 1) = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left (inv_ne_zero hpos.ne')
  have ht2 : t 2 = 0 := by linarith [ht.2]
  have hinv_pos : 0 < ‖dualDir t‖⁻¹ := inv_pos.mpr hpos
  nlinarith

theorem inner_stdVec_dualDir (i : Fin 3) {t : Fin 3 → ℝ} (ht : t ∈ stdSimplex2) :
    ⟪stdVec i, dualDir t⟫ = Real.sqrt 2 * t i := by
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsum := ht.2
  fin_cases i <;>
  · dsimp
    simp only [stdVec, dualDir, inner_smul_left, RCLike.conj_to_real, PiLp.inner_apply,
      Fin.sum_univ_three, RCLike.inner_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    field_simp [h2pos.ne']
    rw [hsq2]
    linarith

theorem coneVec_norm (i : Fin 3) {t : Fin 3 → ℝ} (ht : t ∈ stdSimplex2) :
    ‖coneVec i t‖ = 1 := by
  rw [coneVec, halfTurn_norm (unitDualDir_add_e3_ne_zero ht), stdVec_norm]

theorem coneVec_inner_ne {i j : Fin 3} (hij : i ≠ j) {t : Fin 3 → ℝ} (ht : t ∈ stdSimplex2) :
    ⟪coneVec i t, coneVec j t⟫ = 1 / 2 := by
  rw [coneVec, coneVec, halfTurn_inner (unitDualDir_add_e3_ne_zero ht), stdVec_inner_ne hij]

theorem coneVec_inner_e3 (i : Fin 3) {t : Fin 3 → ℝ} (ht : t ∈ stdSimplex2) :
    ⟪coneVec i t, e3⟫ = Real.sqrt 2 * t i / ‖dualDir t‖ := by
  have hab := unitDualDir_add_e3_ne_zero ht
  have he3 : halfTurn (unitDualDir t) e3 (unitDualDir t) = e3 :=
    halfTurn_apply_left (unitDualDir_norm ht) norm_e3 hab
  calc ⟪coneVec i t, e3⟫
      = ⟪halfTurn (unitDualDir t) e3 (stdVec i), halfTurn (unitDualDir t) e3 (unitDualDir t)⟫ := by
        rw [coneVec, he3]
    _ = ⟪stdVec i, unitDualDir t⟫ := halfTurn_inner hab _ _
    _ = Real.sqrt 2 * t i / ‖dualDir t‖ := by
        rw [unitDualDir, inner_smul_right, inner_stdVec_dualDir i ht]
        ring

theorem coneVec_mem_upperHemisphere (i : Fin 3) {t : Fin 3 → ℝ} (ht : t ∈ stdSimplex2) :
    coneVec i t ∈ upperHemisphere := by
  refine ⟨coneVec_norm i ht, ?_⟩
  rw [coneVec_inner_e3 i ht]
  exact div_nonneg (mul_nonneg (Real.sqrt_nonneg 2) (ht.1 i)) (dualDir_norm_pos ht).le

theorem continuousOn_coneVec (i : Fin 3) : ContinuousOn (coneVec i) stdSimplex2 := by
  have hdual : Continuous dualDir := by
    unfold dualDir
    fun_prop
  have hunit : ContinuousOn unitDualDir stdSimplex2 := by
    intro t ht
    exact ((continuous_norm.comp hdual).continuousWithinAt.inv₀ (dualDir_norm_pos ht).ne').smul
      hdual.continuousWithinAt
  intro t ht
  unfold coneVec halfTurn
  have hadd : ContinuousWithinAt (fun s => unitDualDir s + e3) stdSimplex2 t :=
    (hunit t ht).add continuousWithinAt_const
  have hnum : ContinuousWithinAt (fun s => 2 * ⟪stdVec i, unitDualDir s + e3⟫) stdSimplex2 t :=
    continuousWithinAt_const.mul (continuousWithinAt_const.inner hadd)
  have hden : ContinuousWithinAt (fun s => ‖unitDualDir s + e3‖ ^ 2) stdSimplex2 t :=
    (hadd.norm).pow 2
  have hden_ne : ‖unitDualDir t + e3‖ ^ 2 ≠ 0 :=
    pow_ne_zero 2 (norm_ne_zero_iff.mpr (unitDualDir_add_e3_ne_zero ht))
  exact ((hnum.div hden hden_ne).smul hadd).sub continuousWithinAt_const

/-- Equilateral cone equal-value theorem on the upper hemisphere:
any continuous function `ρ` on `upperHemisphere` vanishing on the equator and bounded below by
`c * ⟪u, e3⟫` (`c > 0`) takes the same value `s ≥ c * √2 / (3 * √3)` on some triple of unit
vectors with pairwise inner product `1 / 2`. -/
theorem exists_equilateralCone_equal {ρ : R3 → ℝ} {c : ℝ} (hc : 0 < c)
    (hcont : ContinuousOn ρ upperHemisphere)
    (hzero : ∀ u ∈ upperHemisphere, ⟪u, e3⟫ = 0 → ρ u = 0)
    (hlow : ∀ u ∈ upperHemisphere, c * ⟪u, e3⟫ ≤ ρ u) :
    ∃ (u : Fin 3 → R3) (s : ℝ),
      c * (Real.sqrt 2 / (3 * Real.sqrt 3)) ≤ s ∧
      (∀ i, u i ∈ upperHemisphere) ∧
      (∀ i j, i ≠ j → ⟪u i, u j⟫ = 1 / 2) ∧
      (∀ i, ρ (u i) = s) := by
  let g : Fin 3 → (Fin 3 → ℝ) → ℝ := fun i t => ρ (coneVec i t)
  have hg_cont : ∀ i, ContinuousOn (g i) stdSimplex2 := fun i =>
    hcont.comp (continuousOn_coneVec i) (fun t ht => coneVec_mem_upperHemisphere i ht)
  have hg_zero : ∀ t ∈ stdSimplex2, ∀ i, t i = 0 → g i t = 0 := by
    intro t ht i hti
    refine hzero (coneVec i t) (coneVec_mem_upperHemisphere i ht) ?_
    rw [coneVec_inner_e3 i ht, hti, mul_zero, zero_div]
  have hg_ge : ∀ t ∈ stdSimplex2, ∃ i, c * (Real.sqrt 2 / (3 * Real.sqrt 3)) ≤ g i t := by
    intro t ht
    have hex : ∃ i : Fin 3, (1 : ℝ) / 3 ≤ t i := by
      by_contra h
      push Not at h
      linarith [h 0, h 1, h 2, ht.2]
    obtain ⟨i, hi⟩ := hex
    refine ⟨i, ?_⟩
    have hlow_i := hlow (coneVec i t) (coneVec_mem_upperHemisphere i ht)
    rw [coneVec_inner_e3 i ht] at hlow_i
    have hnorm_pos := dualDir_norm_pos ht
    have hnorm_le := dualDir_norm_le_sqrt_three ht
    have h3pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hfrac : Real.sqrt 2 / (3 * Real.sqrt 3) ≤ Real.sqrt 2 * t i / ‖dualDir t‖ := by
      calc Real.sqrt 2 / (3 * Real.sqrt 3)
          = Real.sqrt 2 * (1 / 3) / Real.sqrt 3 := by ring
        _ ≤ Real.sqrt 2 * t i / Real.sqrt 3 := by
            gcongr
        _ ≤ Real.sqrt 2 * t i / ‖dualDir t‖ := by
            gcongr
    exact (mul_le_mul_of_nonneg_left hfrac hc.le).trans hlow_i
  have hconst_pos : 0 < c * (Real.sqrt 2 / (3 * Real.sqrt 3)) := by positivity
  have hg_pos : ∀ t ∈ stdSimplex2, ∃ i, 0 < g i t := by
    intro t ht
    obtain ⟨i, hi⟩ := hg_ge t ht
    exact ⟨i, hconst_pos.trans_le hi⟩
  obtain ⟨t, ht, h01, h12, _⟩ := exists_equal_on_stdSimplex2 g hg_cont hg_zero hg_pos
  obtain ⟨i₀, hi₀⟩ := hg_ge t ht
  have heq : ∀ i : Fin 3, g i t = g 0 t := by
    intro i
    fin_cases i
    · rfl
    · exact h01.symm
    · exact (h01.trans h12).symm
  refine ⟨fun i => coneVec i t, g 0 t, ?_, fun i => coneVec_mem_upperHemisphere i ht,
    fun i j hij => coneVec_inner_ne hij ht, heq⟩
  rwa [heq i₀] at hi₀

end

end InscribedTetrahedron
