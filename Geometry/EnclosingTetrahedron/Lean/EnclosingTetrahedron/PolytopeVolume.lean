import EnclosingTetrahedron.FourierMotzkin
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic

/-!
# Orthogonal face volumes and the polytope right-derivative formula

For any dimension `d` and unit vector `u ∈ ℝ^{d+1}`, we construct a measure-preserving linear
equivalence `sliceEquiv u : ℝ^{d+1} ≃ᵐ ℝ × ℝ^d` whose first coordinate is `⟪u, x⟫`.
Using sheared prisms (lower bound) and scaled nested slices (upper bound), we prove the
right-derivative formula for H-polytopes `A` with nonempty interior and arbitrary compact convex
nonempty `B`:
  `lim_{t → 0⁺} (vol(A + t • B) - vol(A)) / t = ∑ u ∈ U, supportFun B u * faceVol A u`.
From this single theorem we immediately deduce:
* Minkowski's vector-area identity `∑ u ∈ U, ⟪u, b⟫ * faceVol A u = 0`,
* the pyramid volume formula `(d + 1) * vol(A) = ∑ u ∈ U, supportFun A u * faceVol A u`,
* the essential-normals characterization of H-polytopes, and
* common defining normal sets for Minkowski combinations of H-polytopes.
-/

open Filter MeasureTheory Metric Set Topology
open scoped RealInnerProductSpace Pointwise ENNReal

namespace EnclosingTetrahedron

noncomputable section

/-! ### Orthogonal alignment to `e₀` and measure-preserving slicing -/

/-- First standard basis vector `e₀ ∈ ℝ^{d+1}`. -/
def e0 (d : ℕ) : Rd (d + 1) := EuclideanSpace.single (0 : Fin (d + 1)) (1 : ℝ)

@[simp] theorem norm_e0 (d : ℕ) : ‖e0 d‖ = 1 := by
  simp [e0]

@[simp] theorem inner_e0_left {d : ℕ} (x : Rd (d + 1)) : ⟪e0 d, x⟫ = x 0 := by
  simp [e0, EuclideanSpace.inner_single_left]

@[simp] theorem inner_e0_right {d : ℕ} (x : Rd (d + 1)) : ⟪x, e0 d⟫ = x 0 := by
  rw [real_inner_comm, inner_e0_left]

/-- Half-turn in `ℝ^n` around `a + b`. -/
def halfTurnD {n : ℕ} (a b x : Rd n) : Rd n :=
  ((2 * ⟪x, a + b⟫) / ‖a + b‖ ^ 2) • (a + b) - x

theorem halfTurnD_inner {n : ℕ} {a b : Rd n} (hab : a + b ≠ 0) (x y : Rd n) :
    ⟪halfTurnD a b x, halfTurnD a b y⟫ = ⟪x, y⟫ := by
  have hnorm : ‖a + b‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hab)
  have hself : ⟪a + b, a + b⟫ = ‖a + b‖ ^ 2 := real_inner_self_eq_norm_sq (a + b)
  simp only [halfTurnD, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, hself, real_inner_comm (a + b) y]
  field_simp [hnorm]
  ring

theorem halfTurnD_norm {n : ℕ} {a b : Rd n} (hab : a + b ≠ 0) (x : Rd n) :
    ‖halfTurnD a b x‖ = ‖x‖ := by
  have hsq : ‖halfTurnD a b x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, halfTurnD_inner hab]
  nlinarith [norm_nonneg (halfTurnD a b x), norm_nonneg x]

theorem halfTurnD_involutive {n : ℕ} {a b : Rd n} (hab : a + b ≠ 0) (x : Rd n) :
    halfTurnD a b (halfTurnD a b x) = x := by
  have hnorm : ‖a + b‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hab)
  have hself : ⟪a + b, a + b⟫ = ‖a + b‖ ^ 2 := real_inner_self_eq_norm_sq (a + b)
  have hcoef : ⟪halfTurnD a b x, a + b⟫ = ⟪x, a + b⟫ := by
    simp only [halfTurnD, inner_sub_left, inner_smul_left, RCLike.conj_to_real, hself]
    field_simp [hnorm]
    ring
  change ((2 * ⟪halfTurnD a b x, a + b⟫) / ‖a + b‖ ^ 2) • (a + b) - halfTurnD a b x = x
  rw [hcoef]
  unfold halfTurnD
  abel

theorem halfTurnD_apply_left {n : ℕ} {a b : Rd n} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : a + b ≠ 0) :
    halfTurnD a b a = b := by
  have hnorm : ‖a + b‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hab)
  have hsq : ‖a + b‖ ^ 2 = 2 * ⟪a, a + b⟫ := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, real_inner_self_eq_norm_sq, ha, hb,
      real_inner_comm b a]
    ring
  simp only [halfTurnD, hsq, div_self (hsq ▸ hnorm), one_smul]
  abel

/-- A linear isometry equivalence on `ℝ^{d+1}` mapping a unit vector `u` to `e₀`. -/
def alignToE0 {d : ℕ} (u : Rd (d + 1)) (_hu : ‖u‖ = 1) : Rd (d + 1) ≃ₗᵢ[ℝ] Rd (d + 1) :=
  if h : u + e0 d = 0 then
    LinearIsometryEquiv.neg ℝ
  else
    { toFun := halfTurnD u (e0 d)
      invFun := halfTurnD u (e0 d)
      left_inv := halfTurnD_involutive h
      right_inv := halfTurnD_involutive h
      map_add' := fun x y => by
        simp only [halfTurnD, inner_add_left, mul_add, add_div, add_smul]
        abel
      map_smul' := fun c x => by
        simp only [halfTurnD, inner_smul_left, RCLike.conj_to_real, RingHom.id_apply, smul_sub,
          smul_smul]
        congr 1
        ring_nf
      norm_map' := halfTurnD_norm h }

theorem alignToE0_apply_self {d : ℕ} {u : Rd (d + 1)} (hu : ‖u‖ = 1) :
    alignToE0 u hu u = e0 d := by
  unfold alignToE0
  split_ifs with h
  · change -u = e0 d
    exact neg_eq_iff_add_eq_zero.mpr h
  · exact halfTurnD_apply_left hu (norm_e0 d) h

/-- Measure-preserving measurable equivalence `ℝ^{d+1} ≃ᵐ ℝ × ℝ^d` whose first coordinate is
`⟪u, x⟫`. -/
def sliceEquiv {d : ℕ} (u : Rd (d + 1)) (hu : ‖u‖ = 1) : Rd (d + 1) ≃ᵐ ℝ × Rd d :=
  ((alignToE0 u hu).toMeasurableEquiv.trans
    (MeasurableEquiv.toLp 2 (Fin (d + 1) → ℝ)).symm).trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0).trans
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
        (MeasurableEquiv.toLp 2 (Fin d → ℝ))))

theorem sliceEquiv_measurePreserving {d : ℕ} (u : Rd (d + 1)) (hu : ‖u‖ = 1) :
    MeasurePreserving (sliceEquiv u hu) volume (volume.prod volume) := by
  unfold sliceEquiv
  refine ((alignToE0 u hu).measurePreserving.trans
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (d + 1)))).trans ?_
  refine (volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0).trans ?_
  exact (MeasurePreserving.id volume).prod (PiLp.volume_preserving_toLp (Fin d))

theorem sliceEquiv_fst_apply {d : ℕ} {u : Rd (d + 1)} (hu : ‖u‖ = 1) (x : Rd (d + 1)) :
    (sliceEquiv u hu x).1 = (alignToE0 u hu x) 0 := rfl

theorem sliceEquiv_snd_apply {d : ℕ} {u : Rd (d + 1)} (hu : ‖u‖ = 1) (x : Rd (d + 1)) (i : Fin d) :
    (sliceEquiv u hu x).2 i = (alignToE0 u hu x) i.succ := rfl

theorem sliceEquiv_fst {d : ℕ} {u : Rd (d + 1)} (hu : ‖u‖ = 1) (x : Rd (d + 1)) :
    (sliceEquiv u hu x).1 = ⟪u, x⟫ := by
  rw [sliceEquiv_fst_apply, ← inner_e0_left, ← alignToE0_apply_self hu,
    LinearIsometryEquiv.inner_map_map]

theorem sliceEquiv_add {d : ℕ} {u : Rd (d + 1)} (hu : ‖u‖ = 1) (x y : Rd (d + 1)) :
    sliceEquiv u hu (x + y) =
      ((sliceEquiv u hu x).1 + (sliceEquiv u hu y).1,
       (sliceEquiv u hu x).2 + (sliceEquiv u hu y).2) := by
  refine Prod.ext ?_ ?_
  · simp only [sliceEquiv_fst_apply, map_add, PiLp.add_apply]
  · ext i; simp only [sliceEquiv_snd_apply, map_add, PiLp.add_apply]

theorem sliceEquiv_smul {d : ℕ} {u : Rd (d + 1)} (hu : ‖u‖ = 1) (c : ℝ) (x : Rd (d + 1)) :
    sliceEquiv u hu (c • x) = (c * (sliceEquiv u hu x).1, c • (sliceEquiv u hu x).2) := by
  refine Prod.ext ?_ ?_
  · simp only [sliceEquiv_fst_apply, map_smul, PiLp.smul_apply, smul_eq_mul]
  · ext i; simp only [sliceEquiv_snd_apply, map_smul, PiLp.smul_apply]

theorem sliceEquiv_neg {d : ℕ} {u : Rd (d + 1)} (hu : ‖u‖ = 1) (x : Rd (d + 1)) :
    sliceEquiv u hu (-x) = (-(sliceEquiv u hu x).1, -(sliceEquiv u hu x).2) := by
  simpa [neg_one_smul] using sliceEquiv_smul hu (-1) x

theorem sliceEquiv_zero {d : ℕ} {u : Rd (d + 1)} (hu : ‖u‖ = 1) :
    sliceEquiv u hu 0 = (0, 0) := by
  simpa [zero_smul] using sliceEquiv_smul hu 0 0

theorem sliceEquiv_symm_add {d : ℕ} {u : Rd (d + 1)} (hu : ‖u‖ = 1)
    (s₁ s₂ : ℝ) (y₁ y₂ : Rd d) :
    (sliceEquiv u hu).symm (s₁ + s₂, y₁ + y₂) =
      (sliceEquiv u hu).symm (s₁, y₁) + (sliceEquiv u hu).symm (s₂, y₂) := by
  apply (sliceEquiv u hu).injective
  rw [MeasurableEquiv.apply_symm_apply, sliceEquiv_add, MeasurableEquiv.apply_symm_apply,
    MeasurableEquiv.apply_symm_apply]

theorem sliceEquiv_symm_smul {d : ℕ} {u : Rd (d + 1)} (hu : ‖u‖ = 1)
    (c s : ℝ) (y : Rd d) :
    (sliceEquiv u hu).symm (c * s, c • y) = c • (sliceEquiv u hu).symm (s, y) := by
  apply (sliceEquiv u hu).injective
  rw [MeasurableEquiv.apply_symm_apply, sliceEquiv_smul, MeasurableEquiv.apply_symm_apply]

theorem sliceEquiv_symm_inner {d : ℕ} {u : Rd (d + 1)} (hu : ‖u‖ = 1) (s : ℝ) (y : Rd d) :
    ⟪u, (sliceEquiv u hu).symm (s, y)⟫ = s := by
  rw [← sliceEquiv_fst hu, MeasurableEquiv.apply_symm_apply]

theorem sliceEquiv_continuous {d : ℕ} {u : Rd (d + 1)} (hu : ‖u‖ = 1) :
    Continuous (sliceEquiv u hu) := by
  have h1 : Continuous (fun x : Rd (d + 1) => (sliceEquiv u hu x).1) := by
    simp_rw [sliceEquiv_fst hu]; fun_prop
  have h2 : Continuous (fun x : Rd (d + 1) => (sliceEquiv u hu x).2) := by
    change Continuous (fun x : Rd (d + 1) =>
      WithLp.toLp 2 (fun i : Fin d => (alignToE0 u hu x) i.succ))
    exact (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).comp
      (continuous_pi fun i => (PiLp.continuous_apply 2 _ i.succ).comp (alignToE0 u hu).continuous)
  exact h1.prodMk h2

theorem sliceEquiv_symm_eq {d : ℕ} {u : Rd (d + 1)} (hu : ‖u‖ = 1) (p : ℝ × Rd d) :
    (sliceEquiv u hu).symm p =
      (alignToE0 u hu).symm (WithLp.toLp 2 (Fin.cons p.1 (fun i => p.2 i))) := by
  apply (sliceEquiv u hu).injective
  rw [MeasurableEquiv.apply_symm_apply]
  refine Prod.ext ?_ ?_
  · simp [sliceEquiv_fst_apply]
  · ext i; simp [sliceEquiv_snd_apply]

theorem sliceEquiv_symm_continuous {d : ℕ} {u : Rd (d + 1)} (hu : ‖u‖ = 1) :
    Continuous (sliceEquiv u hu).symm := by
  have heq : (⇑(sliceEquiv u hu).symm) = fun p : ℝ × Rd d =>
      (alignToE0 u hu).symm (WithLp.toLp 2 (Fin.cons p.1 (fun i => p.2 i))) :=
    funext (sliceEquiv_symm_eq hu)
  rw [heq]
  refine (alignToE0 u hu).symm.continuous.comp
    ((PiLp.continuous_toLp 2 (fun _ : Fin (d + 1) => ℝ)).comp ?_)
  refine continuous_pi fun i => ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa using continuous_fst
  · exact (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) j).comp continuous_snd

private theorem isHPolytope_mem_iff {d : ℕ} {U : Finset (Rd d)} {A : Set (Rd d)}
    (hA : IsHPolytope U A) {x : Rd d} :
    x ∈ A ↔ ∀ u ∈ U, ⟪u, x⟫ ≤ supportFun A u := by
  conv_lhs => rw [hA.2.2.2]
  rfl

theorem volume_eq_lintegral_slices {d : ℕ} {u : Rd (d + 1)} (hu : ‖u‖ = 1)
    {S : Set (Rd (d + 1))} (hS : MeasurableSet S) :
    volume S = ∫⁻ τ : ℝ, volume { y : Rd d | (sliceEquiv u hu).symm (τ, y) ∈ S } := by
  have hmp := (sliceEquiv_measurePreserving u hu).symm
  have hpre : MeasurableSet ((sliceEquiv u hu).symm ⁻¹' S) :=
    (sliceEquiv u hu).symm.measurable hS
  rw [← hmp.measure_preimage hS.nullMeasurableSet, Measure.prod_apply hpre]
  rfl

/-- Volume of a sheared prism `{symm (h₀, y) + s • b | y ∈ F, s ∈ (0, t]}` with `⟪u, b⟫ > 0`. -/
theorem volume_sheared_prism {d : ℕ} {u : Rd (d + 1)} (hu : ‖u‖ = 1)
    {F : Set (Rd d)} (hF : MeasurableSet F) (h₀ : ℝ) {b : Rd (d + 1)}
    (hb : 0 < ⟪u, b⟫) {t : ℝ} (_ht : 0 < t) :
    volume { x : Rd (d + 1) | ∃ y ∈ F, ∃ s ∈ Set.Ioc (0 : ℝ) t,
      x = (sliceEquiv u hu).symm (h₀, y) + s • b } =
      ENNReal.ofReal (t * ⟪u, b⟫) * volume F := by
  let P : Set (Rd (d + 1)) :=
    { x | ∃ y ∈ F, ∃ s ∈ Set.Ioc (0 : ℝ) t, x = (sliceEquiv u hu).symm (h₀, y) + s • b }
  let b₂ : Rd d := (sliceEquiv u hu b).2
  have hslice_eq : ∀ τ : ℝ,
      { y : Rd d | (sliceEquiv u hu).symm (τ, y) ∈ P } =
        if τ ∈ Set.Ioc h₀ (h₀ + t * ⟪u, b⟫) then
          (((τ - h₀) / ⟪u, b⟫) • b₂) +ᵥ F
        else ∅ := by
    intro τ
    ext y'
    split_ifs with hτ
    · constructor
      · rintro ⟨y, hyF, s, hs, hEq⟩
        have hf : τ = h₀ + s * ⟪u, b⟫ := by
          have := congrArg (fun z => (sliceEquiv u hu z).1) hEq
          simp only [MeasurableEquiv.apply_symm_apply, sliceEquiv_add, sliceEquiv_smul,
            sliceEquiv_fst hu] at this
          linarith
        have hs_eq : s = (τ - h₀) / ⟪u, b⟫ := by
          rw [eq_div_iff hb.ne']; linarith
        have hsnd : y' = y + s • b₂ := by
          have := congrArg (fun z => (sliceEquiv u hu z).2) hEq
          simp only [MeasurableEquiv.apply_symm_apply, sliceEquiv_add, sliceEquiv_smul] at this
          exact this
        refine ⟨y, hyF, ?_⟩
        change (((τ - h₀) / ⟪u, b⟫) • b₂) + y = y'
        rw [hsnd, hs_eq, add_comm]
      · rintro ⟨y, hyF, rfl⟩
        let s : ℝ := (τ - h₀) / ⟪u, b⟫
        have hs_mem : s ∈ Set.Ioc (0 : ℝ) t := by
          refine ⟨div_pos (sub_pos.mpr hτ.1) hb, (div_le_iff₀ hb).mpr (by linarith [hτ.2])⟩
        refine ⟨y, hyF, s, hs_mem, ?_⟩
        apply (sliceEquiv u hu).injective
        simp only [MeasurableEquiv.apply_symm_apply, sliceEquiv_add, sliceEquiv_smul,
          sliceEquiv_fst hu]
        refine Prod.ext ?_ ?_
        · dsimp only [s]; rw [div_mul_cancel₀ _ hb.ne']; ring
        · dsimp only [vadd_eq_add]; rw [add_comm]
    · simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨y, _, s, hs, hEq⟩
      have hf : τ = h₀ + s * ⟪u, b⟫ := by
        have := congrArg (fun z => (sliceEquiv u hu z).1) hEq
        simp only [MeasurableEquiv.apply_symm_apply, sliceEquiv_add, sliceEquiv_smul,
          sliceEquiv_fst hu] at this
        linarith
      exact hτ ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
  have hP_meas : MeasurableSet P := by
    -- Express `(sliceEquiv u hu).symm ⁻¹' P` as a measurable preimage of `Ioc × F`
    let g : ℝ × Rd d → ℝ × Rd d := fun p => (p.1, p.2 - ((p.1 - h₀) / ⟪u, b⟫) • b₂)
    have hg_cont : Continuous g := by unfold g; fun_prop
    have hpre : (sliceEquiv u hu).symm ⁻¹' P = g ⁻¹' (Set.Ioc h₀ (h₀ + t * ⟪u, b⟫) ×ˢ F) := by
      ext ⟨τ, y'⟩
      simp only [Set.mem_preimage, Set.mem_prod, g]
      have := Set.ext_iff.mp (hslice_eq τ) y'
      simp only [Set.mem_setOf_eq] at this
      rw [this]
      split_ifs with hτ
      · simp only [hτ, true_and]
        constructor
        · rintro ⟨y, hyF, rfl⟩
          change (((τ - h₀) / ⟪u, b⟫) • b₂ + y) - ((τ - h₀) / ⟪u, b⟫) • b₂ ∈ F
          simpa [add_sub_cancel_left] using hyF
        · intro hyF
          exact ⟨y' - ((τ - h₀) / ⟪u, b⟫) • b₂, hyF, by dsimp only [vadd_eq_add]; abel⟩
      · simp [hτ]
    have hmeas_pre : MeasurableSet ((sliceEquiv u hu).symm ⁻¹' P) := by
      rw [hpre]
      exact (measurableSet_Ioc.prod hF).preimage hg_cont.measurable
    have : P = (sliceEquiv u hu) ⁻¹' ((sliceEquiv u hu).symm ⁻¹' P) := by
      ext x; simp
    rw [this]
    exact (sliceEquiv u hu).measurable hmeas_pre
  rw [volume_eq_lintegral_slices hu hP_meas]
  have hfun : (fun τ : ℝ => volume { y : Rd d | (sliceEquiv u hu).symm (τ, y) ∈ P }) =
      (Set.Ioc h₀ (h₀ + t * ⟪u, b⟫)).indicator (fun _ => volume F) := by
    ext τ
    rw [hslice_eq τ, Set.indicator_apply]
    split_ifs
    · rw [measure_vadd]
    · simp
  rw [hfun, lintegral_indicator measurableSet_Ioc, lintegral_const, Measure.restrict_apply_univ,
    Real.volume_Ioc]
  simp only [add_sub_cancel_left, mul_comm]

/-! ### Support faces and face volumes -/

/-- Orthogonal `(d)`-dimensional slice of the support face of `A` in unit direction `u`. -/
def faceSlice {d : ℕ} (A : Set (Rd (d + 1))) (u : Rd (d + 1)) (hu : ‖u‖ = 1) : Set (Rd d) :=
  { y : Rd d | (sliceEquiv u hu).symm (supportFun A u, y) ∈ A }

/-- The `d`-dimensional volume of the support face of `A` in unit direction `u`. -/
def faceVol {d : ℕ} (A : Set (Rd (d + 1))) (u : Rd (d + 1)) (hu : ‖u‖ = 1) : ℝ :=
  (volume (faceSlice A u hu)).toReal

theorem faceSlice_isClosed {d : ℕ} {A : Set (Rd (d + 1))} (hA : IsClosed A)
    {u : Rd (d + 1)} (hu : ‖u‖ = 1) : IsClosed (faceSlice A u hu) :=
  hA.preimage ((sliceEquiv_symm_continuous hu).comp (continuous_const.prodMk continuous_id))

theorem faceSlice_isCompact {d : ℕ} {A : Set (Rd (d + 1))} (hA : IsCompact A)
    {u : Rd (d + 1)} (hu : ‖u‖ = 1) : IsCompact (faceSlice A u hu) := by
  have hsub : faceSlice A u hu ⊆ (fun x => (sliceEquiv u hu x).2) '' A := by
    intro y hy
    refine ⟨(sliceEquiv u hu).symm (supportFun A u, y), hy, ?_⟩
    simp
  exact (hA.image (continuous_snd.comp (sliceEquiv_continuous hu))).of_isClosed_subset
    (faceSlice_isClosed hA.isClosed hu) hsub

theorem faceSlice_nonempty {d : ℕ} {A : Set (Rd (d + 1))} (hA : IsCompact A) (hAne : A.Nonempty)
    {u : Rd (d + 1)} (hu : ‖u‖ = 1) : (faceSlice A u hu).Nonempty := by
  obtain ⟨x, hxA, hxEq⟩ := exists_mem_inner_eq_supportFun hA hAne u
  refine ⟨(sliceEquiv u hu x).2, ?_⟩
  change (sliceEquiv u hu).symm (supportFun A u, (sliceEquiv u hu x).2) ∈ A
  rw [← hxEq, ← sliceEquiv_fst hu x, Prod.mk.eta, MeasurableEquiv.symm_apply_apply]
  exact hxA

theorem faceSlice_add {d : ℕ} {A B : Set (Rd (d + 1))}
    (hA : IsCompact A) (hAne : A.Nonempty) (hB : IsCompact B) (hBne : B.Nonempty)
    {u : Rd (d + 1)} (hu : ‖u‖ = 1) :
    faceSlice (A + B) u hu = faceSlice A u hu + faceSlice B u hu := by
  ext y
  constructor
  · intro hy
    change (sliceEquiv u hu).symm (supportFun (A + B) u, y) ∈ A + B at hy
    rw [supportFun_add hA hAne hB hBne u] at hy
    obtain ⟨a, haA, b, hbB, hab⟩ := hy
    dsimp only at hab
    have hfa : ⟪u, a⟫ ≤ supportFun A u := inner_le_supportFun hA haA u
    have hfb : ⟪u, b⟫ ≤ supportFun B u := inner_le_supportFun hB hbB u
    have hsum : ⟪u, a⟫ + ⟪u, b⟫ = supportFun A u + supportFun B u := by
      rw [← inner_add_right, hab, sliceEquiv_symm_inner]
    have haEq : ⟪u, a⟫ = supportFun A u := by linarith
    have hbEq : ⟪u, b⟫ = supportFun B u := by linarith
    refine ⟨(sliceEquiv u hu a).2, ?_, (sliceEquiv u hu b).2, ?_, ?_⟩
    · change (sliceEquiv u hu).symm (supportFun A u, (sliceEquiv u hu a).2) ∈ A
      rw [← haEq, ← sliceEquiv_fst hu a, Prod.mk.eta, MeasurableEquiv.symm_apply_apply]
      exact haA
    · change (sliceEquiv u hu).symm (supportFun B u, (sliceEquiv u hu b).2) ∈ B
      rw [← hbEq, ← sliceEquiv_fst hu b, Prod.mk.eta, MeasurableEquiv.symm_apply_apply]
      exact hbB
    · have := congrArg (fun z => (sliceEquiv u hu z).2) hab
      simpa [sliceEquiv_add] using this
  · rintro ⟨y₁, hy₁, y₂, hy₂, rfl⟩
    change (sliceEquiv u hu).symm (supportFun (A + B) u, y₁ + y₂) ∈ A + B
    rw [supportFun_add hA hAne hB hBne u, sliceEquiv_symm_add]
    exact Set.add_mem_add hy₁ hy₂

theorem faceSlice_smul {d : ℕ} {A : Set (Rd (d + 1))}
    (hA : IsCompact A) (hAne : A.Nonempty) {c : ℝ} (hc : 0 < c)
    {u : Rd (d + 1)} (hu : ‖u‖ = 1) :
    faceSlice (c • A) u hu = c • faceSlice A u hu := by
  ext y
  constructor
  · intro hy
    change (sliceEquiv u hu).symm (supportFun (c • A) u, y) ∈ c • A at hy
    rw [supportFun_smul hA hAne hc.le u] at hy
    obtain ⟨a, haA, haEq⟩ := hy
    dsimp only at haEq
    refine ⟨c⁻¹ • y, ?_, smul_inv_smul₀ hc.ne' y⟩
    change (sliceEquiv u hu).symm (supportFun A u, c⁻¹ • y) ∈ A
    have h1 : (sliceEquiv u hu).symm (supportFun A u, c⁻¹ • y) = a := by
      have h2 := congrArg (fun z : Rd (d + 1) => c⁻¹ • z) haEq
      rw [inv_smul_smul₀ hc.ne'] at h2
      rw [h2, ← sliceEquiv_symm_smul, inv_mul_cancel_left₀ hc.ne']
    rwa [h1]
  · rintro ⟨y₁, hy₁, rfl⟩
    change (sliceEquiv u hu).symm (supportFun (c • A) u, c • y₁) ∈ c • A
    rw [supportFun_smul hA hAne hc.le u, sliceEquiv_symm_smul]
    exact Set.smul_mem_smul_set hy₁

theorem faceSlice_vadd {d : ℕ} {A : Set (Rd (d + 1))}
    (hA : IsCompact A) (hAne : A.Nonempty) (t : Rd (d + 1))
    {u : Rd (d + 1)} (hu : ‖u‖ = 1) :
    faceSlice (t +ᵥ A) u hu = (sliceEquiv u hu t).2 +ᵥ faceSlice A u hu := by
  ext y
  constructor
  · intro hy
    change (sliceEquiv u hu).symm (supportFun (t +ᵥ A) u, y) ∈ t +ᵥ A at hy
    rw [supportFun_vadd hA hAne t u] at hy
    obtain ⟨a, haA, haEq⟩ := hy
    dsimp only at haEq
    refine ⟨y - (sliceEquiv u hu t).2, ?_, by dsimp only [vadd_eq_add]; abel⟩
    change (sliceEquiv u hu).symm (supportFun A u, y - (sliceEquiv u hu t).2) ∈ A
    have h1 : (sliceEquiv u hu).symm (supportFun A u, y - (sliceEquiv u hu t).2) = a := by
      apply (sliceEquiv u hu).injective
      have h2 := congrArg (sliceEquiv u hu) haEq
      simp only [MeasurableEquiv.apply_symm_apply, vadd_eq_add, sliceEquiv_add,
        sliceEquiv_fst hu] at h2
      rw [MeasurableEquiv.apply_symm_apply]
      refine Prod.ext ?_ ?_
      · have hf := congrArg Prod.fst h2
        dsimp at hf ⊢
        rw [sliceEquiv_fst hu]
        linarith
      · have hs := congrArg Prod.snd h2
        dsimp at hs; rw [← hs]; abel
    rwa [h1]
  · rintro ⟨y₁, hy₁, rfl⟩
    change (sliceEquiv u hu).symm (supportFun (t +ᵥ A) u, (sliceEquiv u hu t).2 + y₁) ∈ t +ᵥ A
    rw [supportFun_vadd hA hAne t u, ← sliceEquiv_fst hu t, sliceEquiv_symm_add,
      Prod.mk.eta, MeasurableEquiv.symm_apply_apply]
    exact Set.vadd_mem_vadd_set hy₁

theorem faceVol_vadd {d : ℕ} {A : Set (Rd (d + 1))}
    (hA : IsCompact A) (hAne : A.Nonempty) (t : Rd (d + 1))
    {u : Rd (d + 1)} (hu : ‖u‖ = 1) :
    faceVol (t +ᵥ A) u hu = faceVol A u hu := by
  simp [faceVol, faceSlice_vadd hA hAne t hu, measure_vadd]

theorem faceVol_smul {d : ℕ} {A : Set (Rd (d + 1))}
    (hA : IsCompact A) (hAne : A.Nonempty) {c : ℝ} (hc : 0 < c)
    {u : Rd (d + 1)} (hu : ‖u‖ = 1) :
    faceVol (c • A) u hu = c ^ d * faceVol A u hu := by
  simp only [faceVol, faceSlice_smul hA hAne hc hu, Measure.addHaar_smul,
    finrank_euclideanSpace_fin, abs_of_pos (pow_pos hc d), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hc.le d)]

theorem faceSlice_hasHRep {d : ℕ} {U : Finset (Rd (d + 1))} {A : Set (Rd (d + 1))}
    (hA : IsHPolytope U A) {u : Rd (d + 1)} (hu : ‖u‖ = 1) :
    HasHRep (faceSlice A u hu) := by
  let L : List (Rd d × ℝ) := U.toList.map fun v =>
    ((sliceEquiv u hu v).2,
     supportFun A v - supportFun A u * ⟪u, v⟫)
  refine hasHRep_of_list (faceSlice_nonempty hA.isCompact hA.1 hu)
    (faceSlice_isCompact hA.isCompact hu).isBounded L ?_
  ext y
  simp only [faceSlice, Set.mem_setOf_eq, L, List.mem_map, Finset.mem_toList,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  have hinner : ∀ v : Rd (d + 1),
      ⟪v, (sliceEquiv u hu).symm (supportFun A u, y)⟫ =
        supportFun A u * ⟪u, v⟫ + ⟪(sliceEquiv u hu v).2, y⟫ := by
    intro v
    let z := (sliceEquiv u hu).symm (supportFun A u, y)
    have hmap := (alignToE0 u hu).inner_map_map v z
    rw [← hmap]
    rw [PiLp.inner_apply, Fin.sum_univ_succ]
    have h0v : (alignToE0 u hu v) 0 = ⟪u, v⟫ := by
      rw [← inner_e0_left, ← alignToE0_apply_self hu, LinearIsometryEquiv.inner_map_map]
    have h0z : (alignToE0 u hu z) 0 = supportFun A u := by
      rw [← inner_e0_left, ← alignToE0_apply_self hu, LinearIsometryEquiv.inner_map_map]
      exact sliceEquiv_symm_inner hu _ _
    have htail : ∑ i : Fin d, ⟪(alignToE0 u hu v) i.succ, (alignToE0 u hu z) i.succ⟫ =
        ⟪(sliceEquiv u hu v).2, y⟫ := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hv_i : (sliceEquiv u hu v).2 i = (alignToE0 u hu v) i.succ := rfl
      have hz_i : (alignToE0 u hu z) i.succ = y i := by
        have := congrArg (fun p => p.2 i) ((sliceEquiv u hu).apply_symm_apply (supportFun A u, y))
        exact this
      rw [hv_i, hz_i]
    rw [h0v, h0z, htail, RCLike.inner_apply, RCLike.conj_to_real]
  rw [isHPolytope_mem_iff hA]
  constructor
  · intro hy v hv
    have := hy v hv
    rw [hinner v] at this
    linarith
  · intro hy v hv
    have := hy v hv
    rw [hinner v]
    linarith

/-! ### The right-derivative formula for `vol(A + t • B)` at `t = 0⁺` -/

private theorem tendsto_volume_add_smul_sub_div_zero_mem {d : ℕ}
    {U : Finset (Rd (d + 1))} {A B : Set (Rd (d + 1))}
    (hA : IsHPolytope U A) (h0A : (0 : Rd (d + 1)) ∈ interior A)
    (hBcomp : IsCompact B) (hBconv : Convex ℝ B) (h0B : (0 : Rd (d + 1)) ∈ B) :
    Tendsto (fun t : ℝ => ((volume (A + t • B)).toReal - (volume A).toReal) / t)
      (𝓝[>] 0) (𝓝 (∑ u ∈ U.attach, supportFun B u.1 * faceVol A u.1 (hA.2.2.1 u.1 u.2))) := by
  classical
  obtain ⟨r₀, hr₀, hballA⟩ := Metric.isOpen_iff.mp isOpen_interior 0 h0A
  have hA_hpos : ∀ u ∈ U, r₀ / 2 ≤ supportFun A u := by
    intro u hu
    have hmem : (r₀ / 2) • u ∈ A := interior_subset (hballA (by
      rw [Metric.mem_ball, dist_eq_norm, sub_zero, norm_smul, Real.norm_eq_abs,
        abs_of_pos (half_pos hr₀), hA.2.2.1 u hu, mul_one]
      linarith))
    have hle := inner_le_supportFun hA.isCompact hmem u
    rw [inner_smul_right, real_inner_self_eq_norm_sq, hA.2.2.1 u hu, one_pow, mul_one] at hle
    exact hle
  obtain ⟨R₀_raw, hR₀_raw⟩ := hBcomp.isBounded.subset_closedBall (0 : Rd (d + 1))
  let R₀ : ℝ := max R₀_raw 0 + 1
  have hR₀_pos : 0 < R₀ := by dsimp [R₀]; positivity
  have hB_norm : ∀ b ∈ B, ‖b‖ ≤ R₀ := fun b hb =>
    (mem_closedBall_zero_iff.mp (hR₀_raw hb)).trans ((le_max_left _ _).trans (by dsimp [R₀]; linarith))
  have hB_hnonneg : ∀ u : Rd (d + 1), 0 ≤ supportFun B u := fun u => by
    have := inner_le_supportFun hBcomp h0B u
    rwa [inner_zero_right] at this
  have hB_hle : ∀ u ∈ U, supportFun B u ≤ R₀ := by
    intro u hu
    rw [supportFun_le_iff hBcomp ⟨0, h0B⟩]
    intro b hb
    calc ⟪u, b⟫ ≤ ‖u‖ * ‖b‖ := real_inner_le_norm u b
      _ = ‖b‖ := by rw [hA.2.2.1 u hu, one_mul]
      _ ≤ R₀ := hB_norm b hb
  let L_val : ℝ := ∑ u ∈ U.attach, supportFun B u.1 * faceVol A u.1 (hA.2.2.1 u.1 u.2)
  rw [Metric.tendsto_nhds]
  intro η hη
  -- Upper bound: eventually `(vol(A + t•B) - vol A) / t < L_val + η`
  have hupper : ∀ᶠ t : ℝ in 𝓝[>] 0,
      ((volume (A + t • B)).toReal - (volume A).toReal) / t < L_val + η := by
    have hE_lim : ∀ u : {u // u ∈ U},
        Tendsto (fun t : ℝ =>
          (1 + t * (2 * R₀ / r₀)) ^ d *
            (volume { y : Rd d | ∀ v ∈ U,
              ⟪v, (sliceEquiv u.1 (hA.2.2.1 u.1 u.2)).symm (supportFun A u.1, y)⟫ ≤
                supportFun A v + t * R₀ }).toReal)
          (𝓝[>] 0) (𝓝 (faceVol A u.1 (hA.2.2.1 u.1 u.2))) := by
      intro u
      let hu := hA.2.2.1 u.1 u.2
      let E : ℝ → Set (Rd d) := fun t =>
        { y : Rd d | ∀ v ∈ U,
          ⟪v, (sliceEquiv u.1 hu).symm (supportFun A u.1, y)⟫ ≤ supportFun A v + t * R₀ }
      have hE_closed : ∀ t, IsClosed (E t) := by
        intro t
        have heq : E t = ⋂ v ∈ (U : Set (Rd (d + 1))),
            { y : Rd d | ⟪v, (sliceEquiv u.1 hu).symm (supportFun A u.1, y)⟫ ≤
              supportFun A v + t * R₀ } := by ext y; simp [E]
        rw [heq]
        exact isClosed_biInter fun v _ =>
          isClosed_le ((continuous_const.inner ((sliceEquiv_symm_continuous hu).comp
            (continuous_const.prodMk continuous_id)))) continuous_const
      have hE_bdd : ∀ t ∈ Set.Icc (0 : ℝ) 1, Bornology.IsBounded (E t) := by
        intro t ht
        have hsub : E t ⊆ (fun x => (sliceEquiv u.1 hu x).2) '' ((1 + 2 * R₀ / r₀) • A) := by
          intro y hy
          let x := (sliceEquiv u.1 hu).symm (supportFun A u.1, y)
          refine ⟨x, ?_, by simp [x]⟩
          have hc_pos : 0 < 1 + 2 * R₀ / r₀ := by positivity
          refine ⟨(1 + 2 * R₀ / r₀)⁻¹ • x, ?_, smul_inv_smul₀ hc_pos.ne' x⟩
          rw [hA.2.2.2]
          intro v hv
          rw [inner_smul_right, inv_mul_le_iff₀ hc_pos]
          have h1 := hy v hv
          have hv_pos := hA_hpos v hv
          have h2 : t * R₀ ≤ (2 * R₀ / r₀) * supportFun A v := by
            have : R₀ ≤ (2 * R₀ / r₀) * supportFun A v := by
              have hdiv : (2 * R₀ / r₀) * (r₀ / 2) = R₀ := by field_simp [hr₀.ne']
              calc R₀ = (2 * R₀ / r₀) * (r₀ / 2) := hdiv.symm
                _ ≤ (2 * R₀ / r₀) * supportFun A v :=
                  mul_le_mul_of_nonneg_left hv_pos (by positivity)
            nlinarith [ht.2]
          linarith
        exact ((hA.isCompact.image (continuous_const_smul _)).image
          (continuous_snd.comp (sliceEquiv_continuous hu))).isBounded.subset hsub
      have hE_inter : (⋂ n : ℕ, E (1 / ((n : ℝ) + 1))) = faceSlice A u.1 hu := by
        ext y
        simp only [Set.mem_iInter, E, faceSlice, Set.mem_setOf_eq]
        rw [isHPolytope_mem_iff hA]
        constructor
        · intro h v hv
          by_contra hgt
          push Not at hgt
          obtain ⟨n, hn⟩ := exists_nat_gt (R₀ / (⟪v, (sliceEquiv u.1 hu).symm (supportFun A u.1, y)⟫ - supportFun A v))
          have h1 := h n v hv
          have hgap : 0 < ⟪v, (sliceEquiv u.1 hu).symm (supportFun A u.1, y)⟫ - supportFun A v :=
            sub_pos.mpr hgt
          have h2 : 1 / ((n : ℝ) + 1) * R₀ < ⟪v, (sliceEquiv u.1 hu).symm (supportFun A u.1, y)⟫ - supportFun A v := by
            rw [one_div_mul_eq_div, div_lt_iff₀ (by positivity)]
            have : R₀ / (⟪v, (sliceEquiv u.1 hu).symm (supportFun A u.1, y)⟫ - supportFun A v) < (n : ℝ) + 1 :=
              hn.trans (by linarith)
            linarith [(div_lt_iff₀ hgap).mp this]
          linarith
        · intro h n v hv
          have := h v hv
          have : 0 ≤ 1 / ((n : ℝ) + 1) * R₀ := by positivity
          linarith
      have hE_seq : Tendsto (fun n : ℕ => (volume (E (1 / ((n : ℝ) + 1)))).toReal)
          atTop (𝓝 (faceVol A u.1 hu)) := by
        have hanti : Antitone (fun n : ℕ => E (1 / ((n : ℝ) + 1))) := by
          intro m n hmn y hy v hv
          have hle : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
            one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
          have := hy v hv
          nlinarith
        have hfin : volume (E (1 / ((0 : ℕ) + 1 : ℝ))) ≠ ⊤ := by
          have h1 : (1 : ℝ) / ((0 : ℕ) + 1 : ℝ) = 1 := by norm_num
          rw [h1]
          exact (hE_bdd 1 ⟨zero_le_one, le_rfl⟩).measure_lt_top.ne
        have hent := tendsto_measure_iInter_atTop
          (fun n => (hE_closed _).measurableSet.nullMeasurableSet) hanti ⟨0, hfin⟩
        rw [hE_inter] at hent
        exact (ENNReal.continuousAt_toReal
          (faceSlice_isCompact hA.isCompact hu).measure_lt_top.ne).tendsto.comp hent
      have hE_t : Tendsto (fun t : ℝ => (volume (E t)).toReal) (𝓝[>] 0) (𝓝 (faceVol A u.1 hu)) := by
        rw [Metric.tendsto_nhds]
        intro ε hε
        rw [Metric.tendsto_atTop] at hE_seq
        obtain ⟨N, hN⟩ := hE_seq ε hε
        filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 1 / ((N : ℝ) + 1))] with t ht
        have hsub1 : faceSlice A u.1 hu ⊆ E t := by
          intro y hy v hv
          have := (isHPolytope_mem_iff hA).mp hy v hv
          nlinarith [ht.1]
        have hsub2 : E t ⊆ E (1 / ((N : ℝ) + 1)) := by
          intro y hy v hv
          have := hy v hv
          nlinarith [ht.2]
        have hle1 : faceVol A u.1 hu ≤ (volume (E t)).toReal :=
          ENNReal.toReal_mono (hE_bdd t ⟨ht.1.le, ht.2.le.trans (by
            exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) N]) (by positivity))⟩).measure_lt_top.ne
            (measure_mono hsub1)
        have hle2 : (volume (E t)).toReal ≤ (volume (E (1 / ((N : ℝ) + 1)))).toReal :=
          ENNReal.toReal_mono (hE_bdd (1 / ((N : ℝ) + 1)) ⟨by positivity,
            div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) N]) (by positivity)⟩).measure_lt_top.ne
            (measure_mono hsub2)
        have hN' := hN N le_rfl
        rw [Real.dist_eq] at hN' ⊢
        rw [abs_of_nonneg (sub_nonneg.mpr hle1)]
        rw [abs_lt] at hN'
        linarith
      have hpow : Tendsto (fun t : ℝ => (1 + t * (2 * R₀ / r₀)) ^ d) (𝓝[>] 0) (𝓝 1) := by
        have hcont : Continuous (fun t : ℝ => (1 + t * (2 * R₀ / r₀)) ^ d) := by fun_prop
        have h0 := hcont.continuousAt (x := (0 : ℝ)) |>.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
        simpa using h0
      simpa using hpow.mul hE_t
    have hsum_lim : Tendsto (fun t : ℝ =>
        ∑ u ∈ U.attach, supportFun B u.1 *
          ((1 + t * (2 * R₀ / r₀)) ^ d *
            (volume { y : Rd d | ∀ v ∈ U,
              ⟪v, (sliceEquiv u.1 (hA.2.2.1 u.1 u.2)).symm (supportFun A u.1, y)⟫ ≤
                supportFun A v + t * R₀ }).toReal))
        (𝓝[>] 0) (𝓝 L_val) :=
      tendsto_finsetSum _ fun u _ => tendsto_const_nhds.mul (hE_lim u)
    filter_upwards [hsum_lim.eventually (gt_mem_nhds (by linarith : L_val < L_val + η)),
      Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ht_sum ht_pos
    let A_t : Set (Rd (d + 1)) := { x | ∀ v ∈ U, ⟪v, x⟫ ≤ supportFun A v + t * supportFun B v }
    have hAt_sub_ball : A + t • B ⊆ A_t := by
      rintro _ ⟨a, haA, _, ⟨b, hbB, rfl⟩, rfl⟩ v hv
      rw [inner_add_right, inner_smul_right]
      have h1 := (hA.2.2.2 ▸ haA) v hv
      have h2 := inner_le_supportFun hBcomp hbB v
      nlinarith [ht_pos.1]
    have hA_sub_At : A ⊆ A_t := fun a ha v hv => by
      have := (hA.2.2.2 ▸ ha) v hv
      nlinarith [ht_pos.1, hB_hnonneg v]
    have hAt_bdd : Bornology.IsBounded A_t := by
      have hsub : A_t ⊆ (1 + 2 * R₀ / r₀) • A := by
        intro x hx
        have hc_pos : 0 < 1 + 2 * R₀ / r₀ := by positivity
        refine ⟨(1 + 2 * R₀ / r₀)⁻¹ • x, ?_, smul_inv_smul₀ hc_pos.ne' x⟩
        rw [hA.2.2.2]
        intro v hv
        rw [inner_smul_right, inv_mul_le_iff₀ hc_pos]
        have h1 := hx v hv
        have hv_pos := hA_hpos v hv
        have hB_le := hB_hle v hv
        have h2 : R₀ ≤ (2 * R₀ / r₀) * supportFun A v := by
          have hdiv : (2 * R₀ / r₀) * (r₀ / 2) = R₀ := by field_simp [hr₀.ne']
          calc R₀ = (2 * R₀ / r₀) * (r₀ / 2) := hdiv.symm
            _ ≤ (2 * R₀ / r₀) * supportFun A v := mul_le_mul_of_nonneg_left hv_pos (by positivity)
        nlinarith [ht_pos.1, ht_pos.2]
      exact (hA.isCompact.image (continuous_const_smul _)).isBounded.subset hsub
    have hAt_closed : IsClosed A_t := by
      have heq : A_t = ⋂ v ∈ (U : Set (Rd (d + 1))),
          { x : Rd (d + 1) | ⟪v, x⟫ ≤ supportFun A v + t * supportFun B v } := by ext x; simp [A_t]
      rw [heq]
      exact isClosed_biInter fun v _ => isClosed_le (continuous_const.inner continuous_id) continuous_const
    let S_u : {u // u ∈ U} → Set (Rd (d + 1)) := fun u =>
      { x ∈ A_t | supportFun A u.1 < ⟪u.1, x⟫ }
    have hdiff_cov : A_t \ A ⊆ ⋃ u ∈ U.attach, S_u u := by
      intro x ⟨hxAt, hxnotA⟩
      rw [hA.2.2.2] at hxnotA
      simp only [Set.mem_setOf_eq, not_forall, not_le] at hxnotA
      obtain ⟨u, hu, hgt⟩ := hxnotA
      exact Set.mem_biUnion (Finset.mem_attach U ⟨u, hu⟩) ⟨hxAt, hgt⟩
    have hSu_meas : ∀ u : {u // u ∈ U}, MeasurableSet (S_u u) := fun u => by
      have hopen : IsOpen { x : Rd (d + 1) | supportFun A u.1 < ⟪u.1, x⟫ } :=
        isOpen_lt continuous_const (continuous_const.inner continuous_id)
      exact hAt_closed.measurableSet.inter hopen.measurableSet
    have hSu_bound : ∀ u : {u // u ∈ U},
        (volume (S_u u)).toReal ≤
          t * (supportFun B u.1 *
            ((1 + t * (2 * R₀ / r₀)) ^ d *
              (volume { y : Rd d | ∀ v ∈ U,
                ⟪v, (sliceEquiv u.1 (hA.2.2.1 u.1 u.2)).symm (supportFun A u.1, y)⟫ ≤
                  supportFun A v + t * R₀ }).toReal)) := by
      intro u
      let hu := hA.2.2.1 u.1 u.2
      let E_t : Set (Rd d) :=
        { y : Rd d | ∀ v ∈ U,
          ⟪v, (sliceEquiv u.1 hu).symm (supportFun A u.1, y)⟫ ≤ supportFun A v + t * R₀ }
      have hslice_sub : ∀ τ : ℝ,
          { y : Rd d | (sliceEquiv u.1 hu).symm (τ, y) ∈ S_u u } ⊆
            if τ ∈ Set.Ioc (supportFun A u.1) (supportFun A u.1 + t * supportFun B u.1) then
              (τ / supportFun A u.1) • E_t
            else ∅ := by
        intro τ y hy
        have hτ_gt : supportFun A u.1 < τ := by
          have := hy.2; rwa [sliceEquiv_symm_inner] at this
        have hτ_le : τ ≤ supportFun A u.1 + t * supportFun B u.1 := by
          have := hy.1 u.1 u.2; rwa [sliceEquiv_symm_inner] at this
        have hτ_mem : τ ∈ Set.Ioc (supportFun A u.1) (supportFun A u.1 + t * supportFun B u.1) :=
          ⟨hτ_gt, hτ_le⟩
        rw [if_pos hτ_mem]
        have hu_pos : 0 < supportFun A u.1 := lt_of_lt_of_le (half_pos hr₀) (hA_hpos u.1 u.2)
        have hτ_pos : 0 < τ := hu_pos.trans hτ_gt
        have hsc_pos : 0 < supportFun A u.1 / τ := div_pos hu_pos hτ_pos
        have hsc_le1 : supportFun A u.1 / τ ≤ 1 := (div_le_one hτ_pos).mpr hτ_gt.le
        refine ⟨(supportFun A u.1 / τ) • y, ?_, ?_⟩
        · intro v hv
          have h1 : (sliceEquiv u.1 hu).symm (supportFun A u.1, (supportFun A u.1 / τ) • y) =
              (supportFun A u.1 / τ) • (sliceEquiv u.1 hu).symm (τ, y) := by
            rw [← sliceEquiv_symm_smul, div_mul_cancel₀ _ hτ_pos.ne']
          rw [h1, inner_smul_right]
          have hv_in := hy.1 v hv
          have hv_pos : 0 ≤ supportFun A v + t * supportFun B v := by
            have := hA_hpos v hv; nlinarith [ht_pos.1, hB_hnonneg v]
          calc (supportFun A u.1 / τ) * ⟪v, (sliceEquiv u.1 hu).symm (τ, y)⟫
              ≤ (supportFun A u.1 / τ) * (supportFun A v + t * supportFun B v) :=
                mul_le_mul_of_nonneg_left hv_in hsc_pos.le
            _ ≤ 1 * (supportFun A v + t * supportFun B v) :=
                mul_le_mul_of_nonneg_right hsc_le1 hv_pos
            _ = supportFun A v + t * supportFun B v := one_mul _
            _ ≤ supportFun A v + t * R₀ := by nlinarith [ht_pos.1, hB_hle v hv]
        · dsimp only; rw [smul_smul, div_mul_div_cancel₀ hu_pos.ne', div_self hτ_pos.ne', one_smul]
      have hSu_vol : volume (S_u u) ≤
          ENNReal.ofReal (t * supportFun B u.1) *
            (ENNReal.ofReal ((1 + t * (2 * R₀ / r₀)) ^ d) * volume E_t) := by
        rw [volume_eq_lintegral_slices hu (hSu_meas u)]
        have hle_fun : ∀ τ : ℝ,
            volume { y : Rd d | (sliceEquiv u.1 hu).symm (τ, y) ∈ S_u u } ≤
              (Set.Ioc (supportFun A u.1) (supportFun A u.1 + t * supportFun B u.1)).indicator
                (fun _ => ENNReal.ofReal ((1 + t * (2 * R₀ / r₀)) ^ d) * volume E_t) τ := by
          intro τ
          refine (measure_mono (hslice_sub τ)).trans ?_
          rw [Set.indicator_apply]
          split_ifs with hτ
          · rw [Measure.addHaar_smul, finrank_euclideanSpace_fin]
            have hu_pos : 0 < supportFun A u.1 := lt_of_lt_of_le (half_pos hr₀) (hA_hpos u.1 u.2)
            have hτ_pos : 0 < τ := hu_pos.trans hτ.1
            rw [abs_of_pos (pow_pos (div_pos hτ_pos hu_pos) d)]
            refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) bot_le
            refine pow_le_pow_left₀ (div_nonneg hτ_pos.le hu_pos.le) ?_ d
            rw [div_le_iff₀ hu_pos]
            have hdiv : (2 * R₀ / r₀) * (r₀ / 2) = R₀ := by field_simp [hr₀.ne']
            have hbound : R₀ ≤ (2 * R₀ / r₀) * supportFun A u.1 := by
              calc R₀ = (2 * R₀ / r₀) * (r₀ / 2) := hdiv.symm
                _ ≤ (2 * R₀ / r₀) * supportFun A u.1 :=
                  mul_le_mul_of_nonneg_left (hA_hpos u.1 u.2) (by positivity)
            nlinarith [hτ.2, ht_pos.1, hB_hle u.1 u.2]
          · simp
        calc ∫⁻ τ : ℝ, volume { y : Rd d | (sliceEquiv u.1 hu).symm (τ, y) ∈ S_u u }
            ≤ ∫⁻ τ : ℝ, (Set.Ioc (supportFun A u.1)
                (supportFun A u.1 + t * supportFun B u.1)).indicator
                (fun _ => ENNReal.ofReal ((1 + t * (2 * R₀ / r₀)) ^ d) * volume E_t) τ :=
              lintegral_mono hle_fun
          _ = ENNReal.ofReal (t * supportFun B u.1) *
                (ENNReal.ofReal ((1 + t * (2 * R₀ / r₀)) ^ d) * volume E_t) := by
              rw [lintegral_indicator measurableSet_Ioc, lintegral_const,
                Measure.restrict_apply_univ, Real.volume_Ioc, add_sub_cancel_left, mul_comm]
      have hEt_fin : volume E_t ≠ ⊤ := by
        have hsub : E_t ⊆ (fun x => (sliceEquiv u.1 hu x).2) '' ((1 + 2 * R₀ / r₀) • A) := by
          intro y hy
          let x := (sliceEquiv u.1 hu).symm (supportFun A u.1, y)
          refine ⟨x, ?_, by simp [x]⟩
          have hc_pos : 0 < 1 + 2 * R₀ / r₀ := by positivity
          refine ⟨(1 + 2 * R₀ / r₀)⁻¹ • x, ?_, smul_inv_smul₀ hc_pos.ne' x⟩
          rw [hA.2.2.2]
          intro v hv
          rw [inner_smul_right, inv_mul_le_iff₀ hc_pos]
          have h1 := hy v hv
          have hv_pos := hA_hpos v hv
          have h2 : R₀ ≤ (2 * R₀ / r₀) * supportFun A v := by
            have hdiv : (2 * R₀ / r₀) * (r₀ / 2) = R₀ := by field_simp [hr₀.ne']
            calc R₀ = (2 * R₀ / r₀) * (r₀ / 2) := hdiv.symm
              _ ≤ (2 * R₀ / r₀) * supportFun A v := mul_le_mul_of_nonneg_left hv_pos (by positivity)
          nlinarith [ht_pos.2]
        exact ((hA.isCompact.image (continuous_const_smul _)).image
          (continuous_snd.comp (sliceEquiv_continuous hu))).isBounded.subset hsub |>.measure_lt_top.ne
      have htoReal := ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hEt_fin))
        hSu_vol
      rw [ENNReal.toReal_mul, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (mul_nonneg ht_pos.1.le (hB_hnonneg u.1)),
        ENNReal.toReal_ofReal (pow_nonneg (by have : 0 ≤ t * (2 * R₀ / r₀) := mul_nonneg ht_pos.1.le (by positivity); linarith) d)] at htoReal
      linarith
    have hvol_diff : (volume (A + t • B)).toReal - (volume A).toReal ≤
        ∑ u ∈ U.attach, (volume (S_u u)).toReal := by
      have h1 : volume (A + t • B) ≤ volume A + volume (A_t \ A) := by
        calc volume (A + t • B) ≤ volume A_t := measure_mono hAt_sub_ball
          _ = volume (A ∪ (A_t \ A)) := by rw [Set.union_sdiff_cancel hA_sub_At]
          _ ≤ volume A + volume (A_t \ A) := measure_union_le _ _
      have h2 : volume (A_t \ A) ≤ ∑ u ∈ U.attach, volume (S_u u) :=
        (measure_mono hdiff_cov).trans (measure_biUnion_finset_le _ _)
      have hfinA : volume A ≠ ⊤ := hA.isCompact.measure_lt_top.ne
      have hfinS : ∀ u ∈ U.attach, volume (S_u u) ≠ ⊤ := fun u _ =>
        (hAt_bdd.subset (fun _ hx => hx.1)).measure_lt_top.ne
      have hfinSum : ∑ u ∈ U.attach, volume (S_u u) ≠ ⊤ :=
        ENNReal.sum_ne_top.mpr hfinS
      have h3 : (volume (A + t • B)).toReal ≤
          (volume A).toReal + ∑ u ∈ U.attach, (volume (S_u u)).toReal := by
        have hle := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfinA, hfinSum⟩)
          (h1.trans (add_le_add_right h2 _))
        rw [ENNReal.toReal_add hfinA hfinSum, ENNReal.toReal_sum hfinS] at hle
        exact hle
      linarith
    rw [div_lt_iff₀ ht_pos.1]
    have hsum_le : ∑ u ∈ U.attach, (volume (S_u u)).toReal ≤
        t * ∑ u ∈ U.attach, supportFun B u.1 *
          ((1 + t * (2 * R₀ / r₀)) ^ d *
            (volume { y : Rd d | ∀ v ∈ U,
              ⟪v, (sliceEquiv u.1 (hA.2.2.1 u.1 u.2)).symm (supportFun A u.1, y)⟫ ≤
                supportFun A v + t * R₀ }).toReal) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun u _ => hSu_bound u
    have hlt_mul := mul_lt_mul_of_pos_left ht_sum ht_pos.1
    linarith
  -- Lower bound: eventually `L_val - η < (vol(A + t•B) - vol A) / t`
  have hlower : ∀ᶠ t : ℝ in 𝓝[>] 0,
      L_val - η < ((volume (A + t • B)).toReal - (volume A).toReal) / t := by
    let F_eps : {u // u ∈ U} → ℝ → Set (Rd d) := fun u ε =>
      { y ∈ faceSlice A u.1 (hA.2.2.1 u.1 u.2) |
        ∀ v ∈ U, v ≠ u.1 →
          ⟪v, (sliceEquiv u.1 (hA.2.2.1 u.1 u.2)).symm (supportFun A u.1, y)⟫ ≤
            supportFun A v - ε }
    have hFeps_meas : ∀ u ε, MeasurableSet (F_eps u ε) := by
      intro u ε
      let hu := hA.2.2.1 u.1 u.2
      have h1 : IsClosed (F_eps u ε) := by
        have heq : F_eps u ε = faceSlice A u.1 hu ∩
            ⋂ v ∈ (U : Set (Rd (d + 1))), ⋂ (_ : v ≠ u.1),
              { y : Rd d | ⟪v, (sliceEquiv u.1 hu).symm (supportFun A u.1, y)⟫ ≤
                supportFun A v - ε } := by ext y; simp [F_eps]
        rw [heq]
        exact (faceSlice_isClosed hA.isClosed hu).inter
          (isClosed_biInter fun v _ => isClosed_iInter fun _ =>
            isClosed_le (continuous_const.inner ((sliceEquiv_symm_continuous hu).comp
              (continuous_const.prodMk continuous_id))) continuous_const)
      exact h1.measurableSet
    have hFeps_lim : ∀ u : {u // u ∈ U},
        Tendsto (fun n : ℕ => (volume (F_eps u (1 / ((n : ℝ) + 1)))).toReal)
          atTop (𝓝 (faceVol A u.1 (hA.2.2.1 u.1 u.2))) := by
      intro u
      let hu := hA.2.2.1 u.1 u.2
      have hmono : Monotone (fun n : ℕ => F_eps u (1 / ((n : ℝ) + 1))) := by
        intro m n hmn y hy
        refine ⟨hy.1, fun v hv hvu => ?_⟩
        have hle : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
        linarith [hy.2 v hv hvu]
      have hvol_union : volume (⋃ n : ℕ, F_eps u (1 / ((n : ℝ) + 1))) =
          volume (faceSlice A u.1 hu) := by
        refine le_antisymm (measure_mono (Set.iUnion_subset fun n => fun _ hy => hy.1)) ?_
        have hdiff_sub : faceSlice A u.1 hu \ (⋃ n : ℕ, F_eps u (1 / ((n : ℝ) + 1))) ⊆
            ⋃ v ∈ (U.erase u.1 : Set (Rd (d + 1))),
              { y : Rd d | ⟪v, (sliceEquiv u.1 hu).symm (supportFun A u.1, y)⟫ = supportFun A v } := by
          intro y ⟨hyF, hyNot⟩
          simp only [Set.mem_iUnion, F_eps, Set.mem_setOf_eq, not_exists, not_and,
            not_forall, not_le] at hyNot
          have hnot_strict : ¬ (∀ v ∈ U, v ≠ u.1 →
              ⟪v, (sliceEquiv u.1 hu).symm (supportFun A u.1, y)⟫ < supportFun A v) := by
            intro hstrict
            let diffs := (U.erase u.1).image
              (fun v => supportFun A v - ⟪v, (sliceEquiv u.1 hu).symm (supportFun A u.1, y)⟫)
            by_cases hne : diffs.Nonempty
            · let m := diffs.min' hne
              have hm_pos : 0 < m := by
                have hm_mem := Finset.min'_mem diffs hne
                obtain ⟨v, hv, hvEq⟩ := Finset.mem_image.mp hm_mem
                have hv' := Finset.mem_erase.mp hv
                rw [show m = diffs.min' hne from rfl, ← hvEq]
                exact sub_pos.mpr (hstrict v hv'.2 hv'.1)
              obtain ⟨n, hn⟩ := exists_nat_gt (1 / m)
              have hinv : 1 / ((n : ℝ) + 1) < m := by
                rw [div_lt_iff₀ (by positivity)]
                have : 1 / m < (n : ℝ) + 1 := hn.trans (by linarith)
                linarith [(div_lt_iff₀ hm_pos).mp this]
              obtain ⟨v, hvU, hvu, hgt⟩ := hyNot n hyF
              have hv_in : supportFun A v - ⟪v, (sliceEquiv u.1 hu).symm (supportFun A u.1, y)⟫ ∈ diffs :=
                Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hvu, hvU⟩)
              have hm_le : m ≤ supportFun A v - ⟪v, (sliceEquiv u.1 hu).symm (supportFun A u.1, y)⟫ :=
                Finset.min'_le diffs _ hv_in
              linarith
            · rw [Finset.not_nonempty_iff_eq_empty, Finset.image_eq_empty] at hne
              obtain ⟨v, hvU, hvu, _⟩ := hyNot 0 hyF
              have : v ∈ U.erase u.1 := Finset.mem_erase.mpr ⟨hvu, hvU⟩
              rw [hne] at this
              exact Finset.notMem_empty _ this
          push Not at hnot_strict
          obtain ⟨v, hvU, hvu, hge⟩ := hnot_strict
          have hle := (isHPolytope_mem_iff hA).mp hyF v hvU
          exact Set.mem_biUnion (Finset.mem_erase.mpr ⟨hvu, hvU⟩) (le_antisymm hle hge)
        have hnull : volume (⋃ v ∈ (U.erase u.1 : Set (Rd (d + 1))),
            { y : Rd d | ⟪v, (sliceEquiv u.1 hu).symm (supportFun A u.1, y)⟫ = supportFun A v }) = 0 := by
          refine measure_biUnion_null_iff (Finset.countable_toSet _) |>.mpr fun v hv => ?_
          have hv' := Finset.mem_erase.mp hv
          have hv_norm : ‖v‖ = 1 := hA.2.2.1 v hv'.2
          -- The linear part `(sliceEquiv u.1 hu v).2` is nonzero unless `v = -u.1`,
          -- in which case `⟪-u.1, symm (h_A u, y)⟫ = -h_A u < 0 < h_A (-u)` so the set is empty!
          by_cases hv_neg : v = -u.1
          · have hempty : { y : Rd d |
                ⟪v, (sliceEquiv u.1 hu).symm (supportFun A u.1, y)⟫ = supportFun A v } = ∅ := by
              ext y
              simp only [hv_neg, inner_neg_left, sliceEquiv_symm_inner, Set.mem_setOf_eq,
                Set.mem_empty_iff_false, iff_false]
              have h1 := hA_hpos u.1 u.2
              have h2 := hA_hpos v hv'.2
              rw [hv_neg] at h2
              linarith
            rw [hempty, measure_empty]
          · let w : Rd d := (sliceEquiv u.1 hu v).2
            have hw_ne : w ≠ 0 := by
              intro hw0
              have hv_eq : v = ⟪u.1, v⟫ • u.1 := by
                apply (sliceEquiv u.1 hu).injective
                refine Prod.ext ?_ ?_
                · simp [sliceEquiv_smul, sliceEquiv_fst hu, hu]
                · simp only [sliceEquiv_smul]
                  have hu2 : (sliceEquiv u.1 hu u.1).2 = 0 := by
                    ext i
                    rw [sliceEquiv_snd_apply, alignToE0_apply_self hu]
                    simp [e0]
                  rw [hu2, smul_zero]; exact hw0
              have habs : |⟪u.1, v⟫| = 1 := by
                have := congrArg norm hv_eq
                rw [hv_norm, norm_smul, Real.norm_eq_abs, hu, mul_one] at this
                exact this.symm
              rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp habs with h1 | h1
              · rw [h1, one_smul] at hv_eq; exact hv'.1 hv_eq
              · rw [h1, neg_one_smul] at hv_eq; exact hv_neg hv_eq
            let S_aff : Set (Rd d) :=
              { y : Rd d | ⟪v, (sliceEquiv u.1 hu).symm (supportFun A u.1, y)⟫ = supportFun A v }
            change volume S_aff = 0
            by_cases hSne : S_aff.Nonempty
            · obtain ⟨y₀, hy₀⟩ := hSne
              have hinner_diff : ∀ y : Rd d,
                  ⟪v, (sliceEquiv u.1 hu).symm (supportFun A u.1, y)⟫ -
                    ⟪v, (sliceEquiv u.1 hu).symm (supportFun A u.1, y₀)⟫ = ⟪w, y - y₀⟫ := by
                intro y
                have hsub : (sliceEquiv u.1 hu).symm (supportFun A u.1, y) -
                    (sliceEquiv u.1 hu).symm (supportFun A u.1, y₀) =
                    (sliceEquiv u.1 hu).symm (0, y - y₀) := by
                  apply (sliceEquiv u.1 hu).injective
                  rw [sub_eq_add_neg, sliceEquiv_add, sliceEquiv_neg,
                    MeasurableEquiv.apply_symm_apply, MeasurableEquiv.apply_symm_apply,
                    MeasurableEquiv.apply_symm_apply]
                  refine Prod.ext (by ring) (by abel)
                rw [← inner_sub_right, hsub]
                have hmap := (alignToE0 u.1 hu).inner_map_map v ((sliceEquiv u.1 hu).symm (0, y - y₀))
                rw [← hmap, PiLp.inner_apply, Fin.sum_univ_succ]
                have h0z : (alignToE0 u.1 hu ((sliceEquiv u.1 hu).symm (0, y - y₀))) 0 = 0 := by
                  rw [← inner_e0_left, ← alignToE0_apply_self hu, LinearIsometryEquiv.inner_map_map]
                  exact sliceEquiv_symm_inner hu 0 (y - y₀)
                simp only [h0z, inner_zero_right, zero_add]
                rw [PiLp.inner_apply]
                refine Finset.sum_congr rfl fun i _ => ?_
                have hv_i : w i = (alignToE0 u.1 hu v) i.succ := rfl
                have hz_i : (alignToE0 u.1 hu ((sliceEquiv u.1 hu).symm (0, y - y₀))) i.succ = (y - y₀) i :=
                  congrArg (fun p => p.2 i) ((sliceEquiv u.1 hu).apply_symm_apply (0, y - y₀))
                rw [hv_i, hz_i]
              let K_sub : Submodule ℝ (Rd d) := (ℝ ∙ w)ᗮ
              have hK_ne_top : K_sub ≠ ⊤ := by
                intro htop
                have hw_in : w ∈ K_sub := htop.symm ▸ Submodule.mem_top
                have h0 : ⟪w, w⟫ = 0 := hw_in w (Submodule.mem_span_singleton_self w)
                exact hw_ne (inner_self_eq_zero.mp h0)
              have hS_sub : S_aff ⊆ y₀ +ᵥ (K_sub : Set (Rd d)) := by
                intro y hy
                refine ⟨y - y₀, ?_, by dsimp only [vadd_eq_add]; abel⟩
                intro z hz
                obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
                rw [inner_smul_left, RCLike.conj_to_real]
                have := hinner_diff y
                rw [hy, hy₀, sub_self] at this
                rw [← this, mul_zero]
              exact measure_mono_null hS_sub (by
                rw [measure_vadd]
                exact Measure.addHaar_submodule volume K_sub hK_ne_top)
            · rw [Set.not_nonempty_iff_eq_empty.mp hSne, measure_empty]
        have hdiff_null : volume (faceSlice A u.1 hu \ (⋃ n : ℕ, F_eps u (1 / ((n : ℝ) + 1)))) = 0 :=
          measure_mono_null hdiff_sub hnull
        calc volume (faceSlice A u.1 hu)
            ≤ volume ((⋃ n : ℕ, F_eps u (1 / ((n : ℝ) + 1))) ∪
                (faceSlice A u.1 hu \ (⋃ n : ℕ, F_eps u (1 / ((n : ℝ) + 1))))) :=
              measure_mono (fun y hy => by
                by_cases h : y ∈ ⋃ n : ℕ, F_eps u (1 / ((n : ℝ) + 1))
                · exact Or.inl h
                · exact Or.inr ⟨hy, h⟩)
          _ ≤ volume (⋃ n : ℕ, F_eps u (1 / ((n : ℝ) + 1))) +
                volume (faceSlice A u.1 hu \ (⋃ n : ℕ, F_eps u (1 / ((n : ℝ) + 1)))) :=
              measure_union_le _ _
          _ = volume (⋃ n : ℕ, F_eps u (1 / ((n : ℝ) + 1))) := by rw [hdiff_null, add_zero]
      have hent := tendsto_measure_iUnion_atTop (μ := (volume : Measure (Rd d))) hmono
      rw [hvol_union] at hent
      exact (ENNReal.continuousAt_toReal
        (faceSlice_isCompact hA.isCompact hu).measure_lt_top.ne).tendsto.comp hent
    have hsum_lim : Tendsto (fun n : ℕ =>
        ∑ u ∈ U.attach, supportFun B u.1 * (volume (F_eps u (1 / ((n : ℝ) + 1)))).toReal)
        atTop (𝓝 L_val) :=
      tendsto_finsetSum _ fun u _ => tendsto_const_nhds.mul (hFeps_lim u)
    obtain ⟨N, hN⟩ := (hsum_lim.eventually (lt_mem_nhds (by linarith : L_val - η < L_val))).exists
    let ε : ℝ := 1 / ((N : ℝ) + 1)
    have hε_pos : 0 < ε := by dsimp [ε]; positivity
    have hpick : ∀ u : {u // u ∈ U}, ∃ b ∈ B, ⟪u.1, b⟫ = supportFun B u.1 := fun u =>
      exists_mem_inner_eq_supportFun hBcomp ⟨0, h0B⟩ u.1
    choose b_u hb_mem hb_eq using hpick
    filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < ε / (2 * R₀))] with t ht
    let P_u : {u // u ∈ U} → Set (Rd (d + 1)) := fun u =>
      if 0 < supportFun B u.1 then
        { x : Rd (d + 1) | ∃ y ∈ F_eps u ε, ∃ s ∈ Set.Ioc (0 : ℝ) t,
          x = (sliceEquiv u.1 (hA.2.2.1 u.1 u.2)).symm (supportFun A u.1, y) + s • b_u u }
      else ∅
    have hPu_sub : ∀ u : {u // u ∈ U}, P_u u ⊆ (A + t • B) \ A := by
      intro u x hx
      dsimp only [P_u] at hx
      split_ifs at hx with hpos
      · obtain ⟨y, hyF, s, hs, rfl⟩ := hx
        have hxA : (sliceEquiv u.1 (hA.2.2.1 u.1 u.2)).symm (supportFun A u.1, y) ∈ A := hyF.1
        have hsb : s • b_u u ∈ t • B := by
          refine ⟨(s / t) • b_u u, ?_, by dsimp only; rw [smul_smul, mul_div_cancel₀ _ ht.1.ne']⟩
          have h1 : (s / t) • b_u u = (1 - s / t) • (0 : Rd (d + 1)) + (s / t) • b_u u := by
            simp
          rw [h1]
          exact hBconv h0B (hb_mem u) (sub_nonneg.mpr ((div_le_one ht.1).mpr hs.2))
            (div_nonneg hs.1.le ht.1.le) (by ring)
        refine ⟨Set.add_mem_add hxA hsb, ?_⟩
        intro hinA
        have hle := (isHPolytope_mem_iff hA).mp hinA u.1 u.2
        rw [inner_add_right, sliceEquiv_symm_inner, inner_smul_right, hb_eq u] at hle
        nlinarith [hs.1]
      · exact False.elim hx
    have hPu_disj : Set.PairwiseDisjoint (U.attach : Set {u // u ∈ U}) P_u := by
      intro u₁ _ u₂ _ hne
      change Disjoint (P_u u₁) (P_u u₂)
      rw [Set.disjoint_left]
      intro x hx₁ hx₂
      dsimp only [P_u] at hx₁ hx₂
      split_ifs at hx₁ with hpos₁
      · split_ifs at hx₂ with hpos₂
        · obtain ⟨y₁, hy₁, s₁, hs₁, rfl⟩ := hx₁
          obtain ⟨y₂, hy₂, s₂, hs₂, hEq⟩ := hx₂
          have hvu : u₂.1 ≠ u₁.1 := fun h => hne (Subtype.ext h.symm)
          have h1 := hy₁.2 u₂.1 u₂.2 hvu
          have hlt : ⟪u₂.1, (sliceEquiv u₁.1 (hA.2.2.1 u₁.1 u₁.2)).symm (supportFun A u₁.1, y₁) +
              s₁ • b_u u₁⟫ < supportFun A u₂.1 := by
            rw [inner_add_right, inner_smul_right]
            have hcs : ⟪u₂.1, b_u u₁⟫ ≤ R₀ :=
              (real_inner_le_norm _ _).trans (by rw [hA.2.2.1 u₂.1 u₂.2, one_mul]; exact hB_norm _ (hb_mem u₁))
            have htR : t * R₀ < ε / 2 := by
              have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * R₀)).mp ht.2
              linarith
            nlinarith [hs₁.1, hs₁.2]
          have hgt : supportFun A u₂.1 <
              ⟪u₂.1, (sliceEquiv u₂.1 (hA.2.2.1 u₂.1 u₂.2)).symm (supportFun A u₂.1, y₂) +
                s₂ • b_u u₂⟫ := by
            rw [inner_add_right, sliceEquiv_symm_inner, inner_smul_right, hb_eq u₂]
            nlinarith [hs₂.1]
          rw [hEq] at hlt
          linarith
        · exact False.elim hx₂
      · exact False.elim hx₁
    have hPu_meas : ∀ u : {u // u ∈ U}, MeasurableSet (P_u u) := by
      intro u
      dsimp only [P_u]
      split_ifs with hpos
      · -- Reuse the same measurability argument via `sliceEquiv`
        let hu := hA.2.2.1 u.1 u.2
        let b₂ := (sliceEquiv u.1 hu (b_u u)).2
        let g : ℝ × Rd d → ℝ × Rd d := fun p =>
          (p.1, p.2 - ((p.1 - supportFun A u.1) / supportFun B u.1) • b₂)
        have hg_cont : Continuous g := by unfold g; fun_prop
        have hpre : (sliceEquiv u.1 hu).symm ⁻¹'
            { x | ∃ y ∈ F_eps u ε, ∃ s ∈ Set.Ioc (0 : ℝ) t,
              x = (sliceEquiv u.1 hu).symm (supportFun A u.1, y) + s • b_u u } =
            g ⁻¹' (Set.Ioc (supportFun A u.1) (supportFun A u.1 + t * supportFun B u.1) ×ˢ
              F_eps u ε) := by
          ext ⟨τ, y'⟩
          simp only [Set.mem_preimage, Set.mem_prod, g, Set.mem_setOf_eq]
          constructor
          · rintro ⟨y, hyF, s, hs, hEq⟩
            have hf : τ = supportFun A u.1 + s * supportFun B u.1 := by
              have := congrArg (fun z => (sliceEquiv u.1 hu z).1) hEq
              simp only [MeasurableEquiv.apply_symm_apply, sliceEquiv_add, sliceEquiv_smul,
                sliceEquiv_fst hu, hb_eq u] at this
              linarith
            have hs_eq : s = (τ - supportFun A u.1) / supportFun B u.1 := by
              rw [eq_div_iff hpos.ne']; linarith
            have hsnd : y' = y + s • b₂ := by
              have := congrArg (fun z => (sliceEquiv u.1 hu z).2) hEq
              simp only [MeasurableEquiv.apply_symm_apply, sliceEquiv_add, sliceEquiv_smul] at this
              exact this
            refine ⟨⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩, ?_⟩
            rw [hsnd, hs_eq, add_sub_cancel_right]
            exact hyF
          · rintro ⟨hτ, hyF⟩
            let s : ℝ := (τ - supportFun A u.1) / supportFun B u.1
            have hs_mem : s ∈ Set.Ioc (0 : ℝ) t :=
              ⟨div_pos (sub_pos.mpr hτ.1) hpos, (div_le_iff₀ hpos).mpr (by linarith [hτ.2])⟩
            refine ⟨y' - s • b₂, hyF, s, hs_mem, ?_⟩
            apply (sliceEquiv u.1 hu).injective
            simp only [MeasurableEquiv.apply_symm_apply, sliceEquiv_add, sliceEquiv_smul,
              sliceEquiv_fst hu, hb_eq u]
            refine Prod.ext ?_ ?_
            · dsimp only [s]; rw [div_mul_cancel₀ _ hpos.ne']; ring
            · dsimp only [b₂]; abel
        let Q_u : Set (Rd (d + 1)) :=
          { x | ∃ y ∈ F_eps u ε, ∃ s ∈ Set.Ioc (0 : ℝ) t,
            x = (sliceEquiv u.1 hu).symm (supportFun A u.1, y) + s • b_u u }
        have hm : MeasurableSet ((sliceEquiv u.1 hu).symm ⁻¹' Q_u) := by
          rw [show (sliceEquiv u.1 hu).symm ⁻¹' Q_u =
            g ⁻¹' (Set.Ioc (supportFun A u.1) (supportFun A u.1 + t * supportFun B u.1) ×ˢ F_eps u ε) from hpre]
          exact (measurableSet_Ioc.prod (hFeps_meas u ε)).preimage hg_cont.measurable
        have hpull : Q_u = (sliceEquiv u.1 hu) ⁻¹' ((sliceEquiv u.1 hu).symm ⁻¹' Q_u) := by
          ext x; simp
        change MeasurableSet Q_u
        rw [hpull]
        exact (sliceEquiv u.1 hu).measurable hm
      · exact MeasurableSet.empty
    have hPu_vol : ∀ u : {u // u ∈ U},
        volume (P_u u) = ENNReal.ofReal (t * supportFun B u.1) * volume (F_eps u ε) := by
      intro u
      dsimp only [P_u]
      split_ifs with hpos
      · have h := volume_sheared_prism (hA.2.2.1 u.1 u.2) (hFeps_meas u ε) (supportFun A u.1)
          (by rwa [hb_eq u]) ht.1
        rwa [hb_eq u] at h
      · have hz : supportFun B u.1 = 0 := le_antisymm (not_lt.mp hpos) (hB_hnonneg u.1)
        simp [hz]
    have hdisj_A : Disjoint A (⋃ u ∈ U.attach, P_u u) := by
      rw [Set.disjoint_right]
      intro x hx
      obtain ⟨u, _, hxu⟩ := Set.mem_iUnion₂.mp hx
      exact (hPu_sub u hxu).2
    have hunion_sub : A ∪ (⋃ u ∈ U.attach, P_u u) ⊆ A + t • B := by
      refine Set.union_subset ?_ (Set.iUnion₂_subset fun u _ => (hPu_sub u).trans Set.sdiff_subset)
      intro a ha
      refine ⟨a, ha, 0, ⟨0, h0B, smul_zero t⟩, add_zero a⟩
    have hvol_ge : volume A + ∑ u ∈ U.attach, volume (P_u u) ≤ volume (A + t • B) := by
      rw [← measure_biUnion_finset hPu_disj (fun u _ => hPu_meas u),
        ← measure_union hdisj_A (Finset.measurableSet_biUnion _ fun u _ => hPu_meas u)]
      exact measure_mono hunion_sub
    have hfinAB : volume (A + t • B) ≠ ⊤ :=
      (hA.isCompact.add (hBcomp.image (continuous_const_smul t))).measure_lt_top.ne
    have hfinA : volume A ≠ ⊤ := hA.isCompact.measure_lt_top.ne
    have hfinP : ∀ u ∈ U.attach, volume (P_u u) ≠ ⊤ := fun u _ => by
      rw [hPu_vol u]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        ((faceSlice_isCompact hA.isCompact (hA.2.2.1 u.1 u.2)).isBounded.subset
          (fun _ hy => hy.1)).measure_lt_top.ne
    have htoReal := ENNReal.toReal_mono hfinAB hvol_ge
    rw [ENNReal.toReal_add hfinA (ENNReal.sum_ne_top.mpr hfinP), ENNReal.toReal_sum hfinP] at htoReal
    have hsum_eq : ∑ u ∈ U.attach, (volume (P_u u)).toReal =
        t * ∑ u ∈ U.attach, supportFun B u.1 * (volume (F_eps u ε)).toReal := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [hPu_vol u, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (mul_nonneg ht.1.le (hB_hnonneg u.1)), mul_assoc]
    rw [hsum_eq] at htoReal
    rw [lt_div_iff₀ ht.1]
    have hlt := mul_lt_mul_of_pos_left hN ht.1
    linarith
  filter_upwards [hupper, hlower] with t h1 h2
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- Minkowski's vector-area identity: for an H-polytope `A` with nonempty interior,
`∑ u ∈ U, ⟪u, b⟫ * faceVol A u = 0` for every `b ∈ ℝ^{d+1}`. -/
theorem sum_inner_mul_faceVol_eq_zero {d : ℕ} {U : Finset (Rd (d + 1))} {A : Set (Rd (d + 1))}
    (hA : IsHPolytope U A) (hint : (interior A).Nonempty) (b : Rd (d + 1)) :
    ∑ u ∈ U.attach, ⟪u.1, b⟫ * faceVol A u.1 (hA.2.2.1 u.1 u.2) = 0 := by
  obtain ⟨a₀, ha₀⟩ := hint
  let A' : Set (Rd (d + 1)) := (-a₀) +ᵥ A
  have hA' : IsHPolytope U A' := hA.vadd (-a₀)
  have h0A' : (0 : Rd (d + 1)) ∈ interior A' := by
    obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp isOpen_interior a₀ ha₀
    refine interior_maximal (t := Metric.ball (0 : Rd (d + 1)) r) ?_ Metric.isOpen_ball (Metric.mem_ball_self hr)
    intro z hz
    exact ⟨z + a₀, interior_subset (hb (by
      rw [Metric.mem_ball, dist_eq_norm] at hz ⊢
      simpa [add_sub_cancel_right] using hz)), by dsimp only [vadd_eq_add]; abel⟩
  let S₁ : Set (Rd (d + 1)) := segment ℝ (0 : Rd (d + 1)) b
  let S₂ : Set (Rd (d + 1)) := segment ℝ (0 : Rd (d + 1)) (-b)
  have hseg_comp : ∀ x y : Rd (d + 1), IsCompact (segment ℝ x y) := fun x y => by
    rw [segment_eq_image]
    exact isCompact_Icc.image (by fun_prop)
  have hS₁_comp : IsCompact S₁ := hseg_comp 0 b
  have hS₂_comp : IsCompact S₂ := hseg_comp 0 (-b)
  have hS₁_conv : Convex ℝ S₁ := convex_segment 0 b
  have hS₂_conv : Convex ℝ S₂ := convex_segment 0 (-b)
  have hvol_eq : ∀ t : ℝ, 0 < t → volume (A' + t • S₁) = volume (A' + t • S₂) := by
    intro t ht
    have htrans : A' + t • S₁ = (t • b) +ᵥ (A' + t • S₂) := by
      ext x
      constructor
      · rintro ⟨a, ha, _, ⟨s, hs, rfl⟩, rfl⟩
        obtain ⟨α, β, hα, hβ, hαβ, rfl⟩ := hs
        refine ⟨a + t • (β • (0 : Rd (d + 1)) + α • (-b)), ?_, ?_⟩
        · exact Set.add_mem_add ha ⟨β • (0 : Rd (d + 1)) + α • (-b), ⟨β, α, hβ, hα, by linarith, rfl⟩, rfl⟩
        · dsimp only [vadd_eq_add]
          have hα_eq : α = 1 - β := by linarith
          rw [hα_eq]; module
      · rintro ⟨_, ⟨a, ha, _, ⟨s, hs, rfl⟩, rfl⟩, rfl⟩
        obtain ⟨α, β, hα, hβ, hαβ, rfl⟩ := hs
        refine ⟨a, ha, t • (β • (0 : Rd (d + 1)) + α • b),
          ⟨β • (0 : Rd (d + 1)) + α • b, ⟨β, α, hβ, hα, by linarith, rfl⟩, rfl⟩, ?_⟩
        dsimp only [vadd_eq_add]
        have hβ_eq : β = 1 - α := by linarith
        rw [hβ_eq]; module
    rw [htrans, measure_vadd]
  have hlim₁ := tendsto_volume_add_smul_sub_div_zero_mem hA' h0A' hS₁_comp hS₁_conv (left_mem_segment ℝ 0 b)
  have hlim₂ := tendsto_volume_add_smul_sub_div_zero_mem hA' h0A' hS₂_comp hS₂_conv (left_mem_segment ℝ 0 (-b))
  have hlim₁' : Tendsto (fun t : ℝ => ((volume (A' + t • S₁)).toReal - (volume A').toReal) / t)
      (𝓝[>] 0) (𝓝 (∑ u ∈ U.attach, supportFun S₂ u.1 * faceVol A' u.1 (hA'.2.2.1 u.1 u.2))) := by
    refine hlim₂.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [hvol_eq t ht]
  have heq := tendsto_nhds_unique hlim₁ hlim₁'
  have hsup₁ : ∀ u : Rd (d + 1), supportFun S₁ u = max 0 ⟪u, b⟫ := by
    intro u
    refine le_antisymm ?_ ?_
    · rw [supportFun_le_iff hS₁_comp ⟨0, left_mem_segment ℝ 0 b⟩]
      rintro _ ⟨α, β, hα, hβ, hαβ, rfl⟩
      simp only [smul_zero, zero_add, inner_smul_right]
      rcases le_total 0 ⟪u, b⟫ with h | h
      · rw [max_eq_right h]; nlinarith
      · rw [max_eq_left h]; nlinarith
    · refine max_le ?_ ?_
      · simpa using inner_le_supportFun hS₁_comp (left_mem_segment ℝ 0 b) u
      · exact inner_le_supportFun hS₁_comp (right_mem_segment ℝ 0 b) u
  have hsup₂ : ∀ u : Rd (d + 1), supportFun S₂ u = max 0 (-⟪u, b⟫) := by
    intro u
    refine le_antisymm ?_ ?_
    · rw [supportFun_le_iff hS₂_comp ⟨0, left_mem_segment ℝ 0 (-b)⟩]
      rintro _ ⟨α, β, hα, hβ, hαβ, rfl⟩
      simp only [smul_zero, zero_add, inner_smul_right, inner_neg_right]
      rcases le_total 0 (-⟪u, b⟫) with h | h
      · rw [max_eq_right h]; nlinarith
      · rw [max_eq_left h]; nlinarith
    · refine max_le ?_ ?_
      · simpa using inner_le_supportFun hS₂_comp (left_mem_segment ℝ 0 (-b)) u
      · simpa [inner_neg_right] using inner_le_supportFun hS₂_comp (right_mem_segment ℝ 0 (-b)) u
  have hsub : ∑ u ∈ U.attach, ⟪u.1, b⟫ * faceVol A' u.1 (hA'.2.2.1 u.1 u.2) = 0 := by
    have h1 : ∀ u : {u // u ∈ U},
        ⟪u.1, b⟫ * faceVol A' u.1 (hA'.2.2.1 u.1 u.2) =
          supportFun S₁ u.1 * faceVol A' u.1 (hA'.2.2.1 u.1 u.2) -
          supportFun S₂ u.1 * faceVol A' u.1 (hA'.2.2.1 u.1 u.2) := by
      intro u
      rw [hsup₁, hsup₂]
      rcases le_total 0 ⟪u.1, b⟫ with h | h
      · rw [max_eq_right h, max_eq_left (by linarith)]; ring
      · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    simp_rw [h1, Finset.sum_sub_distrib, heq, sub_self]
  simpa only [A', faceVol_vadd hA.isCompact hA.1 (-a₀)] using hsub

/-- **Polytope right-derivative theorem:** for any H-polytope `A` with nonempty interior and any
compact convex nonempty `B`, the right derivative of `vol(A + t • B)` at `t = 0⁺` equals
`∑ u ∈ U, supportFun B u * faceVol A u`. -/
theorem tendsto_volume_add_smul_sub_div {d : ℕ}
    {U : Finset (Rd (d + 1))} {A B : Set (Rd (d + 1))}
    (hA : IsHPolytope U A) (hint : (interior A).Nonempty)
    (hBcomp : IsCompact B) (hBconv : Convex ℝ B) (hBne : B.Nonempty) :
    Tendsto (fun t : ℝ => ((volume (A + t • B)).toReal - (volume A).toReal) / t)
      (𝓝[>] 0) (𝓝 (∑ u ∈ U.attach, supportFun B u.1 * faceVol A u.1 (hA.2.2.1 u.1 u.2))) := by
  obtain ⟨a₀, ha₀⟩ := hint
  obtain ⟨b₀, hb₀⟩ := hBne
  let A' := (-a₀) +ᵥ A
  let B' := (-b₀) +ᵥ B
  have hA' : IsHPolytope U A' := hA.vadd (-a₀)
  have h0A' : (0 : Rd (d + 1)) ∈ interior A' := by
    obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp isOpen_interior a₀ ha₀
    refine interior_maximal (t := Metric.ball (0 : Rd (d + 1)) r) ?_ Metric.isOpen_ball (Metric.mem_ball_self hr)
    intro z hz
    exact ⟨z + a₀, interior_subset (hb (by
      rw [Metric.mem_ball, dist_eq_norm] at hz ⊢
      simpa [add_sub_cancel_right] using hz)), by dsimp only [vadd_eq_add]; abel⟩
  have hB'comp : IsCompact B' := hBcomp.image (continuous_const_vadd (-b₀))
  have hB'conv : Convex ℝ B' := hBconv.vadd (-b₀)
  have h0B' : (0 : Rd (d + 1)) ∈ B' := ⟨b₀, hb₀, by change -b₀ + b₀ = 0; abel⟩
  have hlim := tendsto_volume_add_smul_sub_div_zero_mem hA' h0A' hB'comp hB'conv h0B'
  have hsum_eq :
      ∑ u ∈ U.attach, supportFun B' u.1 * faceVol A' u.1 (hA'.2.2.1 u.1 u.2) =
      ∑ u ∈ U.attach, supportFun B u.1 * faceVol A u.1 (hA.2.2.1 u.1 u.2) := by
    have h1 : ∀ u : {u // u ∈ U},
        supportFun B' u.1 * faceVol A' u.1 (hA'.2.2.1 u.1 u.2) =
          supportFun B u.1 * faceVol A u.1 (hA.2.2.1 u.1 u.2) -
          ⟪u.1, b₀⟫ * faceVol A u.1 (hA.2.2.1 u.1 u.2) := by
      intro u
      rw [faceVol_vadd hA.isCompact hA.1 (-a₀),
        show supportFun B' u.1 = ⟪u.1, -b₀⟫ + supportFun B u.1 from supportFun_vadd hBcomp ⟨b₀, hb₀⟩ (-b₀) u.1,
        inner_neg_right]
      ring
    simp_rw [h1, Finset.sum_sub_distrib, sum_inner_mul_faceVol_eq_zero hA ⟨a₀, ha₀⟩ b₀, sub_zero]
  rw [hsum_eq] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t _
  have hvolA : volume A' = volume A := measure_vadd volume (-a₀) A
  have hvolAB : volume (A' + t • B') = volume (A + t • B) := by
    have htrans : A' + t • B' = (-a₀ - t • b₀) +ᵥ (A + t • B) := by
      ext x
      constructor
      · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨_, ⟨b, hb, rfl⟩, rfl⟩, rfl⟩
        refine ⟨a + t • b, Set.add_mem_add ha ⟨b, hb, rfl⟩, ?_⟩
        change (-a₀ - t • b₀) + (a + t • b) = (-a₀ + a) + t • (-b₀ + b)
        module
      · rintro ⟨_, ⟨a, ha, _, ⟨b, hb, rfl⟩, rfl⟩, rfl⟩
        refine ⟨-a₀ + a, ⟨a, ha, rfl⟩, t • (-b₀ + b), ⟨-b₀ + b, ⟨b, hb, rfl⟩, rfl⟩, ?_⟩
        change (-a₀ + a) + t • (-b₀ + b) = (-a₀ - t • b₀) + (a + t • b)
        module
    rw [htrans, measure_vadd]
  rw [hvolA, hvolAB]

/-- **Pyramid volume formula** for an H-polytope `A` with nonempty interior:
`(d + 1) * vol(A) = ∑ u ∈ U, supportFun A u * faceVol A u`. -/
theorem volume_hPolytope_eq_sum_faceVol {d : ℕ} {U : Finset (Rd (d + 1))} {A : Set (Rd (d + 1))}
    (hA : IsHPolytope U A) (hint : (interior A).Nonempty) :
    ((d + 1 : ℕ) : ℝ) * (volume A).toReal =
      ∑ u ∈ U.attach, supportFun A u.1 * faceVol A u.1 (hA.2.2.1 u.1 u.2) := by
  have hlim₁ := tendsto_volume_add_smul_sub_div hA hint hA.isCompact hA.convex hA.1
  have hvol_scale : ∀ t : ℝ, 0 < t →
      ((volume (A + t • A)).toReal - (volume A).toReal) / t =
        (((1 + t) ^ (d + 1) - 1) / t) * (volume A).toReal := by
    intro t ht
    have hsum : A + t • A = (1 + t) • A := by
      have h1 : A = (1 : ℝ) • A := (one_smul ℝ A).symm
      conv_lhs => lhs; rw [h1]
      exact (Convex.add_smul hA.convex (by norm_num : (0 : ℝ) ≤ 1) ht.le).symm
    rw [hsum, Measure.addHaar_smul, finrank_euclideanSpace_fin,
      abs_of_pos (pow_pos (by linarith : 0 < 1 + t) (d + 1)), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)]
    ring
  have hlim₂ : Tendsto (fun t : ℝ => (((1 + t) ^ (d + 1) - 1) / t) * (volume A).toReal)
      (𝓝[>] 0) (𝓝 (((d + 1 : ℕ) : ℝ) * (volume A).toReal)) := by
    have hcont : Continuous (fun t : ℝ => (∑ k ∈ Finset.range (d + 1), (1 + t) ^ k) * (volume A).toReal) := by
      fun_prop
    have h0 : Tendsto (fun t : ℝ => (∑ k ∈ Finset.range (d + 1), (1 + t) ^ k) * (volume A).toReal)
        (𝓝[>] 0) (𝓝 (((d + 1 : ℕ) : ℝ) * (volume A).toReal)) := by
      have hc := hcont.continuousAt (x := (0 : ℝ)) |>.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      simpa using hc
    refine h0.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hgeom := geom_sum_mul (1 + t) (d + 1)
    rw [add_sub_cancel_left] at hgeom
    rw [← hgeom, mul_div_cancel_right₀ _ ht.ne']
  have hlim₁' : Tendsto (fun t : ℝ => ((volume (A + t • A)).toReal - (volume A).toReal) / t)
      (𝓝[>] 0) (𝓝 (((d + 1 : ℕ) : ℝ) * (volume A).toReal)) := by
    refine hlim₂.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (hvol_scale t ht).symm
  exact tendsto_nhds_unique hlim₁' hlim₁

/-! ### Essential facet normals and common normal sets for Minkowski sums -/

/-- Any unit vector `u` whose support face in an H-polytope `A` with nonempty interior has positive
`d`-dimensional volume must belong to every defining normal set `U` of `A`. -/
theorem mem_of_faceVol_pos {d : ℕ} {U : Finset (Rd (d + 1))} {A : Set (Rd (d + 1))}
    (hA : IsHPolytope U A) (hint : (interior A).Nonempty)
    {u : Rd (d + 1)} (hu : ‖u‖ = 1) (hpos : 0 < faceVol A u hu) :
    u ∈ U := by
  by_contra huU
  have hvol_pos : 0 < volume (faceSlice A u hu) := by
    by_contra h0
    push Not at h0
    have : volume (faceSlice A u hu) = 0 := le_antisymm h0 (bot_le)
    simp [faceVol, this] at hpos
  obtain ⟨a₀, ha₀⟩ := hint
  obtain ⟨r₀, hr₀, hballA⟩ := Metric.isOpen_iff.mp isOpen_interior a₀ ha₀
  have hcov : faceSlice A u hu ⊆ ⋃ v ∈ (U : Set (Rd (d + 1))),
      { y : Rd d | ⟪v, (sliceEquiv u hu).symm (supportFun A u, y)⟫ = supportFun A v } := by
    intro y hy
    let x := (sliceEquiv u hu).symm (supportFun A u, y)
    by_contra hnot
    simp only [Set.mem_iUnion, Set.mem_setOf_eq, not_exists] at hnot
    have hstrict : ∀ v ∈ U, ⟪v, x⟫ < supportFun A v := fun v hv =>
      lt_of_le_of_ne ((isHPolytope_mem_iff hA).mp hy v hv) (hnot v hv)
    have hx_int : x ∈ interior A := by
      have hopen : IsOpen (⋂ v ∈ (U : Set (Rd (d + 1))), { z : Rd (d + 1) | ⟪v, z⟫ < supportFun A v }) :=
        isOpen_biInter_finset fun v _ => isOpen_lt (continuous_const.inner continuous_id) continuous_const
      refine interior_maximal (fun z hz => ?_) hopen (Set.mem_iInter₂.mpr hstrict)
      rw [hA.2.2.2]
      intro v hv
      exact (Set.mem_iInter₂.mp hz v hv).le
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx_int
    have hmem : x + (δ / 2) • u ∈ A := interior_subset (hball (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (half_pos hδ), hu, mul_one]; linarith))
    have hle := inner_le_supportFun hA.isCompact hmem u
    rw [inner_add_right, sliceEquiv_symm_inner, inner_smul_right,
      real_inner_self_eq_norm_sq, hu, one_pow, mul_one] at hle
    linarith
  have hnull : volume (⋃ v ∈ (U : Set (Rd (d + 1))),
      { y : Rd d | ⟪v, (sliceEquiv u hu).symm (supportFun A u, y)⟫ = supportFun A v }) = 0 := by
    refine (measure_biUnion_null_iff (Finset.countable_toSet _)).mpr fun v hv => ?_
    have hvu : v ≠ u := fun h => huU (h ▸ hv)
    have hv_norm : ‖v‖ = 1 := hA.2.2.1 v hv
    by_cases hv_neg : v = -u
    · have hempty : { y : Rd d |
          ⟪v, (sliceEquiv u hu).symm (supportFun A u, y)⟫ = supportFun A v } = ∅ := by
        ext y
        simp only [hv_neg, inner_neg_left, sliceEquiv_symm_inner, Set.mem_setOf_eq,
          Set.mem_empty_iff_false, iff_false]
        have hp : a₀ + (r₀ / 2) • u ∈ A := interior_subset (hballA (by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
            abs_of_pos (half_pos hr₀), hu, mul_one]; linarith))
        have hm : a₀ + (r₀ / 2) • (-u) ∈ A := interior_subset (hballA (by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
            abs_of_pos (half_pos hr₀), norm_neg, hu, mul_one]; linarith))
        have h1 := inner_le_supportFun hA.isCompact hp u
        have h2 := inner_le_supportFun hA.isCompact hm (-u)
        rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hu, one_pow, mul_one] at h1
        rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, norm_neg, hu, one_pow,
          mul_one, inner_neg_left] at h2
        linarith
      rw [hempty, measure_empty]
    · let w : Rd d := (sliceEquiv u hu v).2
      have hw_ne : w ≠ 0 := by
        intro hw0
        have hv_eq : v = ⟪u, v⟫ • u := by
          apply (sliceEquiv u hu).injective
          refine Prod.ext ?_ ?_
          · simp [sliceEquiv_smul, sliceEquiv_fst hu, hu]
          · simp only [sliceEquiv_smul]
            have hu2 : (sliceEquiv u hu u).2 = 0 := by
              ext i
              rw [sliceEquiv_snd_apply, alignToE0_apply_self hu]
              simp [e0]
            rw [hu2, smul_zero]; exact hw0
        have habs : |⟪u, v⟫| = 1 := by
          have := congrArg norm hv_eq
          rw [hv_norm, norm_smul, Real.norm_eq_abs, hu, mul_one] at this
          exact this.symm
        rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp habs with h1 | h1
        · rw [h1, one_smul] at hv_eq; exact hvu hv_eq
        · rw [h1, neg_one_smul] at hv_eq; exact hv_neg hv_eq
      let S_aff : Set (Rd d) :=
        { y : Rd d | ⟪v, (sliceEquiv u hu).symm (supportFun A u, y)⟫ = supportFun A v }
      change volume S_aff = 0
      by_cases hSne : S_aff.Nonempty
      · obtain ⟨y₀, hy₀⟩ := hSne
        have hinner_diff : ∀ y : Rd d,
            ⟪v, (sliceEquiv u hu).symm (supportFun A u, y)⟫ -
              ⟪v, (sliceEquiv u hu).symm (supportFun A u, y₀)⟫ = ⟪w, y - y₀⟫ := by
          intro y
          have hsub : (sliceEquiv u hu).symm (supportFun A u, y) -
              (sliceEquiv u hu).symm (supportFun A u, y₀) =
              (sliceEquiv u hu).symm (0, y - y₀) := by
            apply (sliceEquiv u hu).injective
            rw [sub_eq_add_neg, sliceEquiv_add, sliceEquiv_neg,
              MeasurableEquiv.apply_symm_apply, MeasurableEquiv.apply_symm_apply,
              MeasurableEquiv.apply_symm_apply]
            refine Prod.ext (by ring) (by abel)
          rw [← inner_sub_right, hsub]
          have hmap := (alignToE0 u hu).inner_map_map v ((sliceEquiv u hu).symm (0, y - y₀))
          rw [← hmap, PiLp.inner_apply, Fin.sum_univ_succ]
          have h0z : (alignToE0 u hu ((sliceEquiv u hu).symm (0, y - y₀))) 0 = 0 := by
            rw [← inner_e0_left, ← alignToE0_apply_self hu, LinearIsometryEquiv.inner_map_map]
            exact sliceEquiv_symm_inner hu 0 (y - y₀)
          simp only [h0z, inner_zero_right, zero_add]
          rw [PiLp.inner_apply]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hv_i : w i = (alignToE0 u hu v) i.succ := rfl
          have hz_i : (alignToE0 u hu ((sliceEquiv u hu).symm (0, y - y₀))) i.succ = (y - y₀) i :=
            congrArg (fun p => p.2 i) ((sliceEquiv u hu).apply_symm_apply (0, y - y₀))
          rw [hv_i, hz_i]
        let K_sub : Submodule ℝ (Rd d) := (ℝ ∙ w)ᗮ
        have hK_ne_top : K_sub ≠ ⊤ := by
          intro htop
          have hw_in : w ∈ K_sub := htop.symm ▸ Submodule.mem_top
          exact hw_ne (inner_self_eq_zero.mp (hw_in w (Submodule.mem_span_singleton_self w)))
        have hS_sub : S_aff ⊆ y₀ +ᵥ (K_sub : Set (Rd d)) := by
          intro y hy
          refine ⟨y - y₀, ?_, by dsimp only [vadd_eq_add]; abel⟩
          intro z hz
          obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
          rw [inner_smul_left, RCLike.conj_to_real]
          have := hinner_diff y
          rw [hy, hy₀, sub_self] at this
          rw [← this, mul_zero]
        exact measure_mono_null hS_sub (by
          rw [measure_vadd]
          exact Measure.addHaar_submodule volume K_sub hK_ne_top)
      · rw [Set.not_nonempty_iff_eq_empty.mp hSne, measure_empty]
  exact (measure_mono_null hcov hnull ▸ hvol_pos).false

/-- Dropping any normal `u₀ ∈ U` with `faceVol A u₀ = 0` from an H-polytope `A` with nonempty
interior leaves `A` unchanged. -/
theorem erase_zero_faceVol {d : ℕ} {U : Finset (Rd (d + 1))} {A : Set (Rd (d + 1))}
    (hA : IsHPolytope U A) (hint : (interior A).Nonempty)
    {u₀ : Rd (d + 1)} (hu₀ : u₀ ∈ U) (hzero : faceVol A u₀ (hA.2.2.1 u₀ hu₀) = 0) :
    IsHPolytope (U.erase u₀) A := by
  classical
  refine ⟨hA.1, hA.2.1, fun u hu => hA.2.2.1 u (Finset.mem_of_mem_erase hu), ?_⟩
  ext x
  constructor
  · intro hx u _
    exact inner_le_supportFun hA.isCompact hx u
  · intro hx
    by_contra hxA
    have hx_gt : supportFun A u₀ < ⟪u₀, x⟫ := by
      by_contra hle
      push Not at hle
      apply hxA
      rw [hA.2.2.2]
      intro u hu
      by_cases h : u = u₀
      · rwa [h]
      · exact hx u (Finset.mem_erase.mpr ⟨h, hu⟩)
    -- Homothety from `x` onto `{⟪u₀, z⟫ = h_A u₀}` maps a `d`-ball inside `interior A` into `faceSlice A u₀`!
    obtain ⟨a₀, ha₀⟩ := hint
    obtain ⟨r₀, hr₀, hballA⟩ := Metric.isOpen_iff.mp isOpen_interior a₀ ha₀
    let hu₀_norm := hA.2.2.1 u₀ hu₀
    have ha₀_lt : ⟪u₀, a₀⟫ < supportFun A u₀ := by
      have hmem : a₀ + (r₀ / 2) • u₀ ∈ A := interior_subset (hballA (by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_pos (half_pos hr₀), hu₀_norm, mul_one]; linarith))
      have hle := inner_le_supportFun hA.isCompact hmem u₀
      rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hu₀_norm, one_pow, mul_one] at hle
      linarith
    let t : ℝ := (supportFun A u₀ - ⟪u₀, a₀⟫) / (⟪u₀, x⟫ - ⟪u₀, a₀⟫)
    have hden : 0 < ⟪u₀, x⟫ - ⟪u₀, a₀⟫ := by linarith
    have ht_pos : 0 < t := div_pos (by linarith) hden
    have ht_lt1 : t < 1 := (div_lt_one hden).mpr (by linarith)
    let y₀ : Rd d := (sliceEquiv u₀ hu₀_norm ((1 - t) • a₀ + t • x)).2
    have hball_sub : Metric.ball y₀ ((1 - t) * r₀) ⊆ faceSlice A u₀ hu₀_norm := by
      intro y hy
      have hdist : ‖y - y₀‖ < (1 - t) * r₀ := by simpa [Metric.mem_ball, dist_eq_norm] using hy
      let z_off : Rd (d + 1) := (sliceEquiv u₀ hu₀_norm).symm (0, (1 - t)⁻¹ • (y - y₀))
      let a : Rd (d + 1) := a₀ + z_off
      have ha_in : a ∈ A := interior_subset (hballA (by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
        have hnorm_z : ‖z_off‖ = ‖(1 - t)⁻¹ • (y - y₀)‖ := by
          have h1 : ‖z_off‖ ^ 2 = ‖(1 - t)⁻¹ • (y - y₀)‖ ^ 2 := by
            have hmap := (alignToE0 u₀ hu₀_norm).norm_map z_off
            rw [← hmap, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ]
            have h0z : (alignToE0 u₀ hu₀_norm z_off) 0 = 0 := by
              rw [← inner_e0_left, ← alignToE0_apply_self hu₀_norm, LinearIsometryEquiv.inner_map_map]
              exact sliceEquiv_symm_inner hu₀_norm 0 _
            simp only [h0z, sq, zero_mul, zero_add]
            rw [← sq, EuclideanSpace.real_norm_sq_eq]
            refine Finset.sum_congr rfl fun i _ => ?_
            have hi : (alignToE0 u₀ hu₀_norm z_off) i.succ = ((1 - t)⁻¹ • (y - y₀)) i :=
              congrArg (fun p => p.2 i) ((sliceEquiv u₀ hu₀_norm).apply_symm_apply (0, _))
            rw [hi, sq]
          nlinarith [norm_nonneg z_off, norm_nonneg ((1 - t)⁻¹ • (y - y₀))]
        rw [hnorm_z, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (sub_pos.mpr ht_lt1))]
        exact (inv_mul_lt_iff₀ (sub_pos.mpr ht_lt1)).mpr hdist))
      have hpt : (sliceEquiv u₀ hu₀_norm).symm (supportFun A u₀, y) = (1 - t) • a + t • x := by
        apply (sliceEquiv u₀ hu₀_norm).injective
        have hlin : (1 - t) • a + t • x = ((1 - t) • a₀ + t • x) + (1 - t) • z_off := by
          simp only [a, smul_add]; abel
        rw [hlin, MeasurableEquiv.apply_symm_apply, sliceEquiv_add, sliceEquiv_smul]
        refine Prod.ext ?_ ?_
        · dsimp only
          rw [sliceEquiv_fst hu₀_norm, sliceEquiv_fst hu₀_norm, sliceEquiv_symm_inner, mul_zero,
            add_zero, inner_add_right, inner_smul_right, inner_smul_right]
          have : (1 - t) * ⟪u₀, a₀⟫ + t * ⟪u₀, x⟫ = ⟪u₀, a₀⟫ + t * (⟪u₀, x⟫ - ⟪u₀, a₀⟫) := by ring
          rw [this]
          dsimp only [t]
          rw [div_mul_cancel₀ _ hden.ne']
          ring
        · dsimp only
          have hz2 : (sliceEquiv u₀ hu₀_norm z_off).2 = (1 - t)⁻¹ • (y - y₀) := by
            simp [z_off]
          rw [hz2, smul_inv_smul₀ (sub_pos.mpr ht_lt1).ne']
          abel
      change (sliceEquiv u₀ hu₀_norm).symm (supportFun A u₀, y) ∈ A
      rw [hpt, hA.2.2.2]
      intro u hu
      by_cases h : u = u₀
      · rw [h, ← hpt, sliceEquiv_symm_inner]
      · rw [inner_add_right, inner_smul_right, inner_smul_right]
        have h1 := (hA.2.2.2 ▸ ha_in) u hu
        have h2 := hx u (Finset.mem_erase.mpr ⟨h, hu⟩)
        nlinarith [ht_pos, ht_lt1]
    have hball_pos : 0 < volume (Metric.ball y₀ ((1 - t) * r₀)) :=
      Metric.measure_ball_pos volume y₀ (mul_pos (sub_pos.mpr ht_lt1) hr₀)
    have hvol_pos : 0 < volume (faceSlice A u₀ hu₀_norm) :=
      hball_pos.trans_le (measure_mono hball_sub)
    have hfv_pos : 0 < faceVol A u₀ hu₀_norm :=
      ENNReal.toReal_pos hvol_pos.ne' (faceSlice_isCompact hA.isCompact hu₀_norm).measure_lt_top.ne
    linarith

/-- If `U` defines an H-polytope `A` with nonempty interior and `B` is another H-polytope such that
every positive-area face normal of `B` lies in `U`, then `U` also defines `B`. -/
theorem isHPolytope_of_faceVol_pos_subset {d : ℕ}
    {U UB : Finset (Rd (d + 1))} {B : Set (Rd (d + 1))}
    (hB : IsHPolytope UB B) (hBint : (interior B).Nonempty)
    (hUnorm : ∀ u ∈ U, ‖u‖ = 1)
    (hsub : ∀ (u : Rd (d + 1)) (hu : u ∈ UB), 0 < faceVol B u (hB.2.2.1 u hu) → u ∈ U) :
    IsHPolytope U B := by
  classical
  have herase : ∀ (V : Finset (Rd (d + 1))) (hV : IsHPolytope V B),
      (∀ (u : Rd (d + 1)) (hu : u ∈ V), 0 < faceVol B u (hV.2.2.1 u hu) → u ∈ U) →
      ∃ V', V' ⊆ U ∧ IsHPolytope V' B := by
    intro V
    induction V using Finset.strongInduction with
    | H V ih =>
      intro hV hVsub
      by_cases hall : ∀ u ∈ V, u ∈ U
      · exact ⟨V, hall, hV⟩
      · push Not at hall
        obtain ⟨u₀, hu₀V, hu₀U⟩ := hall
        have hzero : faceVol B u₀ (hV.2.2.1 u₀ hu₀V) = 0 := by
          have hle : faceVol B u₀ (hV.2.2.1 u₀ hu₀V) ≤ 0 := by
            by_contra hpos
            push Not at hpos
            exact hu₀U (hVsub u₀ hu₀V hpos)
          exact le_antisymm hle ENNReal.toReal_nonneg
        have hV' := erase_zero_faceVol hV hBint hu₀V hzero
        exact ih (V.erase u₀) (Finset.erase_ssubset hu₀V) hV'
          (fun u hu hpos => hVsub u (Finset.mem_of_mem_erase hu) hpos)
  obtain ⟨V', hV'sub, hV'⟩ := herase UB hB hsub
  refine ⟨hB.1, hB.2.1, hUnorm, ?_⟩
  ext x
  constructor
  · intro hx u _
    exact inner_le_supportFun hB.isCompact hx u
  · intro hx
    rw [hV'.2.2.2]
    intro u hu
    exact hx u (hV'sub hu)

/-- Common defining normal set for any positive-sum Minkowski combination `s₁ • A₁ + s₂ • A₂ + s₃ • A₃`
given a defining normal set `U` for `A₁ + A₂ + A₃`. -/
theorem common_normals_minkowski3 {d : ℕ}
    {U : Finset (Rd (d + 1))} {A₁ A₂ A₃ : Set (Rd (d + 1))}
    (hA₁ : HasHRep A₁) (hA₂ : HasHRep A₂) (hA₃ : HasHRep A₃)
    (hInt₁ : (interior A₁).Nonempty) (hInt₂ : (interior A₂).Nonempty) (hInt₃ : (interior A₃).Nonempty)
    (hSum : IsHPolytope U (A₁ + A₂ + A₃))
    {s₁ s₂ s₃ : ℝ} (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂) (hs₃ : 0 ≤ s₃) (hpos : 0 < s₁ + s₂ + s₃) :
    IsHPolytope U (s₁ • A₁ + s₂ • A₂ + s₃ • A₃) := by
  classical
  -- Helper: scaling by `0` gives `{0}`, which is an H-polytope; for `s > 0`, `s • A` has `HasHRep`.
  have hHrep_smul0 : ∀ {A : Set (Rd (d + 1))}, HasHRep A → ∀ {s : ℝ}, 0 ≤ s → HasHRep (s • A) := by
    intro A hA s hs
    rcases eq_or_lt_of_le hs with rfl | hsp
    · obtain ⟨UA, hUA⟩ := hA
      have h0eq : (0 : ℝ) • A = {0} := by
        ext x; simp [hUA.1]
      rw [h0eq]
      refine hasHRep_of_list ⟨0, rfl⟩ Bornology.isBounded_singleton
        ((List.finRange (d + 1)).flatMap fun i =>
          [(EuclideanSpace.single i (1 : ℝ), 0), (-EuclideanSpace.single i (1 : ℝ), 0)]) ?_
      ext x
      simp only [Set.mem_singleton_iff, Set.mem_setOf_eq, List.mem_flatMap, List.mem_finRange,
        true_and, List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro rfl p ⟨i, rfl | rfl⟩ <;> simp
      · intro hx
        ext i
        have h1 := hx _ ⟨i, Or.inl rfl⟩
        have h2 := hx _ ⟨i, Or.inr rfl⟩
        simp only [EuclideanSpace.inner_single_left, inner_neg_left, RCLike.conj_to_real,
          one_mul] at h1 h2
        change x i = 0
        linarith
    · exact hA.smul hsp
  let B := s₁ • A₁ + s₂ • A₂ + s₃ • A₃
  have hB_rep : HasHRep B := ((hHrep_smul0 hA₁ hs₁).add (hHrep_smul0 hA₂ hs₂)).add (hHrep_smul0 hA₃ hs₃)
  obtain ⟨UB, hUB⟩ := hB_rep
  obtain ⟨U₁, hU₁⟩ := hA₁
  obtain ⟨U₂, hU₂⟩ := hA₂
  obtain ⟨U₃, hU₃⟩ := hA₃
  have hSum_int : (interior (A₁ + A₂ + A₃)).Nonempty := by
    obtain ⟨x₁, hx₁⟩ := hInt₁
    obtain ⟨x₂, hx₂⟩ := hInt₂
    obtain ⟨x₃, hx₃⟩ := hInt₃
    obtain ⟨r₁, hr₁, hb₁⟩ := Metric.isOpen_iff.mp isOpen_interior x₁ hx₁
    refine ⟨x₁ + x₂ + x₃, interior_maximal ?_ Metric.isOpen_ball (Metric.mem_ball_self hr₁)⟩
    intro z hz
    have h1 : z - (x₂ + x₃) ∈ A₁ := interior_subset (hb₁ (by
      rw [Metric.mem_ball, dist_eq_norm] at hz ⊢
      have : z - (x₂ + x₃) - x₁ = z - (x₁ + x₂ + x₃) := by abel
      rwa [this]))
    exact ⟨z - (x₂ + x₃) + x₂, Set.add_mem_add h1 (interior_subset hx₂), x₃, interior_subset hx₃, by abel⟩
  have hB_int : (interior B).Nonempty := by
    have hcase : ∀ {X Y : Set (Rd (d + 1))}, (interior X).Nonempty → Y.Nonempty →
        (interior (X + Y)).Nonempty := by
      intro X Y ⟨x, hx⟩ ⟨y, hy⟩
      obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
      refine ⟨x + y, interior_maximal ?_ Metric.isOpen_ball (Metric.mem_ball_self hr)⟩
      intro z hz
      exact ⟨z - y, interior_subset (hb (by
        rw [Metric.mem_ball, dist_eq_norm] at hz ⊢
        have : z - y - x = z - (x + y) := by abel
        rwa [this])), y, hy, by abel⟩
    have hsmul_int : ∀ {X : Set (Rd (d + 1))}, (interior X).Nonempty → ∀ {s : ℝ}, 0 < s →
        (interior (s • X)).Nonempty := by
      intro X ⟨x, hx⟩ s hs
      obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
      refine ⟨s • x, interior_maximal ?_ Metric.isOpen_ball (Metric.mem_ball_self (mul_pos hs hr))⟩
      intro z hz
      refine ⟨s⁻¹ • z, interior_subset (hb ?_), smul_inv_smul₀ hs.ne' z⟩
      rw [Metric.mem_ball, dist_eq_norm] at hz ⊢
      have : s⁻¹ • z - x = s⁻¹ • (z - s • x) := by rw [smul_sub, inv_smul_smul₀ hs.ne']
      rw [this, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs)]
      exact (inv_mul_lt_iff₀ hs).mpr hz
    have hne1 : (s₁ • A₁).Nonempty := hU₁.1.smul_set
    have hne2 : (s₂ • A₂).Nonempty := hU₂.1.smul_set
    have hne3 : (s₃ • A₃).Nonempty := hU₃.1.smul_set
    have hpos_or : 0 < s₁ ∨ 0 < s₂ ∨ 0 < s₃ := by
      by_contra h; push Not at h; linarith
    rcases hpos_or with h1 | h2 | h3
    · exact hcase (hcase (hsmul_int hInt₁ h1) hne2) hne3
    · have h12 : (interior (s₁ • A₁ + s₂ • A₂)).Nonempty := by
        rw [add_comm (s₁ • A₁) (s₂ • A₂)]; exact hcase (hsmul_int hInt₂ h2) hne1
      exact hcase h12 hne3
    · dsimp only [B]
      rw [add_comm (s₁ • A₁ + s₂ • A₂) (s₃ • A₃)]
      exact hcase (hsmul_int hInt₃ h3) (hne1.add hne2)
  refine isHPolytope_of_faceVol_pos_subset hUB hB_int hSum.2.2.1 ?_
  intro u hu hfv_pos
  let hu_norm := hUB.2.2.1 u hu
  refine mem_of_faceVol_pos hSum hSum_int hu_norm ?_
  -- A translate of `faceSlice B u` sits inside `M • faceSlice (A₁ + A₂ + A₃) u` for `M = max s₁ (max s₂ s₃) > 0`
  let M : ℝ := max s₁ (max s₂ s₃)
  have hM_pos : 0 < M := by
    have : (s₁ + s₂ + s₃) / 3 ≤ M := by
      have := le_max_left s₁ (max s₂ s₃)
      have := (le_max_left s₂ s₃).trans (le_max_right s₁ (max s₂ s₃))
      have := (le_max_right s₂ s₃).trans (le_max_right s₁ (max s₂ s₃))
      linarith
    linarith
  have hfs_smul0 : ∀ {A : Set (Rd (d + 1))}, IsCompact A → A.Nonempty → ∀ {s : ℝ}, 0 ≤ s →
      faceSlice (s • A) u hu_norm = s • faceSlice A u hu_norm := by
    intro A hAc hAne s hs
    rcases eq_or_lt_of_le hs with rfl | hsp
    · have h0A : (0 : ℝ) • A = {0} := by ext x; simp [hAne]
      have h0F : (0 : ℝ) • faceSlice A u hu_norm = {0} := by
        ext y; simp [faceSlice_nonempty hAc hAne hu_norm]
      rw [h0A, h0F]
      ext y
      simp only [faceSlice, Set.mem_setOf_eq, Set.mem_singleton_iff]
      have hsup0 : supportFun ({0} : Set (Rd (d + 1))) u = 0 := by simp [supportFun]
      rw [hsup0]
      constructor
      · intro h
        have h2 := congrArg (fun z => (sliceEquiv u hu_norm z).2) h
        rw [MeasurableEquiv.apply_symm_apply, sliceEquiv_zero] at h2
        exact h2
      · rintro rfl
        apply (sliceEquiv u hu_norm).injective
        rw [MeasurableEquiv.apply_symm_apply, sliceEquiv_zero]
    · exact faceSlice_smul hAc hAne hsp hu_norm
  have hB_slice : faceSlice B u hu_norm =
      s₁ • faceSlice A₁ u hu_norm + s₂ • faceSlice A₂ u hu_norm + s₃ • faceSlice A₃ u hu_norm := by
    have hc1 : IsCompact (s₁ • A₁) := hU₁.isCompact.image (continuous_const_smul s₁)
    have hc2 : IsCompact (s₂ • A₂) := hU₂.isCompact.image (continuous_const_smul s₂)
    have hc3 : IsCompact (s₃ • A₃) := hU₃.isCompact.image (continuous_const_smul s₃)
    rw [faceSlice_add (hc1.add hc2) (hU₁.1.smul_set.add hU₂.1.smul_set) hc3 hU₃.1.smul_set hu_norm,
      faceSlice_add hc1 hU₁.1.smul_set hc2 hU₂.1.smul_set hu_norm,
      hfs_smul0 hU₁.isCompact hU₁.1 hs₁, hfs_smul0 hU₂.isCompact hU₂.1 hs₂,
      hfs_smul0 hU₃.isCompact hU₃.1 hs₃]
  have hSum_slice : faceSlice (A₁ + A₂ + A₃) u hu_norm =
      faceSlice A₁ u hu_norm + faceSlice A₂ u hu_norm + faceSlice A₃ u hu_norm := by
    rw [faceSlice_add (hU₁.isCompact.add hU₂.isCompact) (hU₁.1.add hU₂.1) hU₃.isCompact hU₃.1 hu_norm,
      faceSlice_add hU₁.isCompact hU₁.1 hU₂.isCompact hU₂.1 hu_norm]
  obtain ⟨p₁, hp₁⟩ := faceSlice_nonempty hU₁.isCompact hU₁.1 hu_norm
  obtain ⟨p₂, hp₂⟩ := faceSlice_nonempty hU₂.isCompact hU₂.1 hu_norm
  obtain ⟨p₃, hp₃⟩ := faceSlice_nonempty hU₃.isCompact hU₃.1 hu_norm
  have hconv_slice : ∀ {A : Set (Rd (d + 1))}, Convex ℝ A → Convex ℝ (faceSlice A u hu_norm) := by
    intro A hAc y₁ hy₁ y₂ hy₂ a b ha hb hab
    change (sliceEquiv u hu_norm).symm (supportFun A u, a • y₁ + b • y₂) ∈ A
    have h1 : (sliceEquiv u hu_norm).symm (supportFun A u, a • y₁ + b • y₂) =
        a • (sliceEquiv u hu_norm).symm (supportFun A u, y₁) +
        b • (sliceEquiv u hu_norm).symm (supportFun A u, y₂) := by
      rw [← sliceEquiv_symm_smul, ← sliceEquiv_symm_smul, ← sliceEquiv_symm_add]
      congr 1; refine Prod.ext ?_ rfl
      calc supportFun A u = (a + b) * supportFun A u := by rw [hab, one_mul]
        _ = a * supportFun A u + b * supportFun A u := by ring
    rw [h1]
    exact hAc hy₁ hy₂ ha hb hab
  let shift : Rd d := (M - s₁) • p₁ + (M - s₂) • p₂ + (M - s₃) • p₃
  have hsub_M : shift +ᵥ faceSlice B u hu_norm ⊆ M • faceSlice (A₁ + A₂ + A₃) u hu_norm := by
    rintro _ ⟨y, hy, rfl⟩
    rw [hB_slice] at hy
    obtain ⟨_, ⟨_, ⟨y₁, hy₁, rfl⟩, _, ⟨y₂, hy₂, rfl⟩, rfl⟩, _, ⟨y₃, hy₃, rfl⟩, rfl⟩ := hy
    have hM1 : 0 ≤ M - s₁ := sub_nonneg.mpr (le_max_left _ _)
    have hM2 : 0 ≤ M - s₂ := sub_nonneg.mpr ((le_max_left _ _).trans (le_max_right _ _))
    have hM3 : 0 ≤ M - s₃ := sub_nonneg.mpr ((le_max_right _ _).trans (le_max_right _ _))
    have hcomb : ∀ {F : Set (Rd d)}, Convex ℝ F → ∀ {y p : Rd d}, y ∈ F → p ∈ F →
        ∀ {s : ℝ}, 0 ≤ s → 0 ≤ M - s → (M - s) • p + s • y ∈ M • F := by
      intro F hFc y p hyF hpF s hs hMs
      refine ⟨((M - s) / M) • p + (s / M) • y,
        hFc hpF hyF (div_nonneg hMs hM_pos.le) (div_nonneg hs hM_pos.le) (by field_simp [hM_pos.ne']; ring), ?_⟩
      dsimp only
      rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hM_pos.ne', mul_div_cancel₀ _ hM_pos.ne']
    obtain ⟨z₁, hz₁, hEq₁⟩ := hcomb (hconv_slice hU₁.convex) hy₁ hp₁ hs₁ hM1
    obtain ⟨z₂, hz₂, hEq₂⟩ := hcomb (hconv_slice hU₂.convex) hy₂ hp₂ hs₂ hM2
    obtain ⟨z₃, hz₃, hEq₃⟩ := hcomb (hconv_slice hU₃.convex) hy₃ hp₃ hs₃ hM3
    dsimp only at hEq₁ hEq₂ hEq₃
    refine ⟨z₁ + z₂ + z₃, ?_, ?_⟩
    · rw [hSum_slice]; exact Set.add_mem_add (Set.add_mem_add hz₁ hz₂) hz₃
    · dsimp only [vadd_eq_add, shift]
      rw [smul_add, smul_add, hEq₁, hEq₂, hEq₃]
      abel
  have hvol_le : volume (faceSlice B u hu_norm) ≤
      ENNReal.ofReal (M ^ d) * volume (faceSlice (A₁ + A₂ + A₃) u hu_norm) := by
    calc volume (faceSlice B u hu_norm)
        = volume (shift +ᵥ faceSlice B u hu_norm) := (measure_vadd volume shift _).symm
      _ ≤ volume (M • faceSlice (A₁ + A₂ + A₃) u hu_norm) := measure_mono hsub_M
      _ = ENNReal.ofReal (M ^ d) * volume (faceSlice (A₁ + A₂ + A₃) u hu_norm) := by
          rw [Measure.addHaar_smul, finrank_euclideanSpace_fin, abs_of_pos (pow_pos hM_pos d)]
  have htoReal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (faceSlice_isCompact hSum.isCompact hu_norm).measure_lt_top.ne) hvol_le
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hM_pos.le d)] at htoReal
  have hMpow : 0 < M ^ d := pow_pos hM_pos d
  change faceVol B u hu_norm ≤ M ^ d * faceVol (A₁ + A₂ + A₃) u hu_norm at htoReal
  nlinarith

end

end EnclosingTetrahedron

