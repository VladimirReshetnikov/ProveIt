import Mathlib.Analysis.Real.Pi.Bounds
import QuasiRiemannHypothesis.QuadraticGaussEval

/-!
# Evaluation of `Γ_quad(c)` via the `η ↓ 0` Limit of 2D Gaussian Poisson Summation

This module completes the analytic proof of \eqref{eq:quadratic-gaussian} in `paper2.tex`
(Appendix A.1):
* `summable_exp_neg_normNat`: summability of `z ↦ exp(-δ N(z))` on `𝒪` for `δ > 0`.
* `poissonAdmissible_realGauss_mod_m` & `tendsto_eta_mul_realGauss_mod_m`:
  `η * ∑' l : 𝒪, exp(-π η ‖a + m l‖²) → 2 / (√3 N(m))` as `η → 0⁺`.
* `poissonAdmissible_gaussQuad`: admissibility of `gaussQuadFn c η` for 2D Poisson summation.
* `gammaQuad_eq_formula`: `GammaQuad c = gammaQuadFormula c` for every `c ∈ 𝒪` with `¬ 2 ∣ c`.
-/

noncomputable section

open Complex Real Finset MeasureTheory Filter Topology
open scoped Classical FourierTransform

namespace QuasiRiemannHypothesis
namespace EisensteinInt

/-! ### 1. Gaussian summability and lattice mass asymptotics -/

/-- `normNat z ≥ (1/2) * (z.a² + z.b²)` in `ℝ`. -/
lemma normNat_ge_half_sum_sq (z : EisensteinInt) :
    ((z.a : ℝ) ^ 2 + (z.b : ℝ) ^ 2) / 2 ≤ (normNat z : ℝ) := by
  have hnz : (normNat z : ℝ) = (z.a : ℝ) ^ 2 - (z.a : ℝ) * (z.b : ℝ) + (z.b : ℝ) ^ 2 := by
    have h1 : (normNat z : ℤ) = z.a ^ 2 - z.a * z.b + z.b ^ 2 := by
      rw [normNat_coe_int]; rfl
    exact_mod_cast h1
  rw [hnz]
  nlinarith [sq_nonneg ((z.a : ℝ) - (z.b : ℝ))]

/-- Summability of `z ↦ Real.exp (-δ * N(z))` on `EisensteinInt` for `δ > 0`. -/
lemma summable_exp_neg_normNat {δ : ℝ} (hδ : 0 < δ) :
    Summable (fun z : EisensteinInt => Real.exp (-δ * (normNat z : ℝ))) := by
  let e : ℤ × ℤ ≃ EisensteinInt :=
    ⟨fun p => ⟨p.1, p.2⟩, fun k => (k.a, k.b), fun ⟨_, _⟩ => rfl, fun ⟨_, _⟩ => rfl⟩
  rw [← e.summable_iff]
  refine Summable.of_norm_bounded (summable_exp_neg_sq_int_prod (half_pos hδ)) fun p => ?_
  dsimp only [Function.comp_apply, e, Equiv.coe_fn_mk]
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  apply Real.exp_le_exp.mpr
  have h1 := mul_le_mul_of_nonneg_left (normNat_ge_half_sum_sq ⟨p.1, p.2⟩) hδ.le
  linarith

/-- `PoissonAdmissible` for the shifted/scaled real Gaussian `z ↦ realGauss η (a + m * z)`. -/
lemma poissonAdmissible_realGauss_mod_m {m : EisensteinInt} (hm : m ≠ 0) (a : EisensteinInt)
    {η : ℝ} (hη : 0 < η) :
    PoissonAdmissible (fun z : ℂ => realGauss η (toComplex a + toComplex m * z)) := by
  have hmC : toComplex m ≠ 0 := fun h => hm (toComplex_injective (by simpa using h))
  have hnm_pos : (0 : ℝ) < (normNat m : ℝ) := Nat.cast_pos.mpr (normNat_pos hm)
  have hnsq_m : ‖toComplex m‖ ^ 2 = (normNat m : ℝ) := by
    rw [← Complex.normSq_eq_norm_sq, normSq_toComplex]
  -- Expand ‖toComplex a + toComplex m * (x₁ + x₂ ω)‖² as a quadratic in (x₁, x₂):
  set c_r : ℝ := Real.pi * η * (normNat m : ℝ)
  set A : ℂ := (c_r : ℂ)
  set B : ℂ := ((-(c_r / 2) : ℝ) : ℂ)
  set D : ℂ := (c_r : ℂ)
  set u : ℂ := toComplex a * starRingEnd ℂ (toComplex m)
  set E : ℂ := ((-2 * Real.pi * η * u.re : ℝ) : ℂ)
  set F : ℂ := ((-2 * Real.pi * η * (u * starRingEnd ℂ omegaC).re : ℝ) : ℂ)
  set G : ℂ := ((-Real.pi * η * ‖toComplex a‖ ^ 2 : ℝ) : ℂ)
  refine poissonAdmissible_of_cexp_quad2D (A := A) (B := B) (D := D) (E := E) (F := F) (G := G)
    (δ := c_r / 2) (by positivity) ?_ ?_ ?_
  · intro x₁ x₂
    unfold realGauss
    congr 1
    have hnorm_sq : ‖toComplex a + toComplex m * basisMap (x₁, x₂)‖ ^ 2 =
        ‖toComplex a‖ ^ 2 +
        2 * (u.re * x₁ + (u * starRingEnd ℂ omegaC).re * x₂) +
        (normNat m : ℝ) * (x₁ ^ 2 - x₁ * x₂ + x₂ ^ 2) := by
      have h1 : ‖toComplex a + toComplex m * basisMap (x₁, x₂)‖ ^ 2 =
          ‖toComplex a‖ ^ 2 + 2 * (toComplex a * starRingEnd ℂ (toComplex m * basisMap (x₁, x₂))).re +
          ‖toComplex m * basisMap (x₁, x₂)‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
          Complex.normSq_add]
        simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
        ring
      rw [h1]
      have h2 : ‖toComplex m * basisMap (x₁, x₂)‖ ^ 2 =
          (normNat m : ℝ) * (x₁ ^ 2 - x₁ * x₂ + x₂ ^ 2) := by
        rw [norm_mul, mul_pow, hnsq_m]
        congr 1
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp only [basisMap_apply, add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im,
          omegaC, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
        have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
        nlinarith [hsq3]
      have h3 : (toComplex a * starRingEnd ℂ (toComplex m * basisMap (x₁, x₂))).re =
          u.re * x₁ + (u * starRingEnd ℂ omegaC).re * x₂ := by
        have hmul : toComplex a * starRingEnd ℂ (toComplex m * basisMap (x₁, x₂)) =
            u * (x₁ : ℂ) + (u * starRingEnd ℂ omegaC) * (x₂ : ℂ) := by
          simp only [u, basisMap_apply, map_mul, map_add, Complex.conj_ofReal]
          ring
        simp only [hmul, add_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
      rw [h2, h3]
    rw [hnorm_sq]
    simp only [A, B, D, E, F, G, c_r]
    push_cast
    ring
  · intro x₁ x₂
    simp only [A, B, D, c_r, ← Complex.ofReal_pow, add_re, mul_re, ofReal_re, ofReal_im,
      Complex.re_ofNat, Complex.im_ofNat, mul_zero, sub_zero]
    nlinarith [sq_nonneg (x₁ - x₂), mul_pos (mul_pos Real.pi_pos hη) hnm_pos]
  · -- h_dual: eisensteinFourier of shifted/scaled realGauss has Gaussian decay!
    have hrew : ∀ h : EisensteinInt,
        eisensteinFourier (fun z : ℂ => realGauss η (toComplex a + toComplex m * z)) (toComplex h) =
          ((normNat m : ℂ)⁻¹ * eAdd (toComplex a * toComplex h / toComplex m) *
            ((2 / (Real.sqrt 3 * η) : ℝ) : ℂ)) *
            Complex.exp (-((4 * Real.pi * (normNat h : ℝ) / (3 * η * (normNat m : ℝ)) : ℝ) : ℂ)) := by
      intro h
      have hcomp : (fun z : ℂ => realGauss η (toComplex a + toComplex m * z)) =
          fun z : ℂ => (fun u => realGauss η (u + toComplex a)) (toComplex m * z) := by
        ext z; simp [add_comm]
      rw [hcomp, eisensteinFourier_mul_left (fun u => realGauss η (u + toComplex a)) hmC,
        eisensteinFourier_shift, eisensteinFourier_realGauss hη, hnsq_m, Complex.ofReal_natCast,
        norm_div, div_pow, ← Complex.normSq_eq_norm_sq, normSq_toComplex, hnsq_m]
      have harg : 4 * Real.pi * ((normNat h : ℝ) / (normNat m : ℝ)) / (3 * η) =
          4 * Real.pi * (normNat h : ℝ) / (3 * η * (normNat m : ℝ)) := by ring
      rw [harg]
      ring
    simp_rw [hrew]
    have hδ_pos : 0 < 4 * Real.pi / (3 * η * (normNat m : ℝ)) := by positivity
    refine Summable.of_norm_bounded
      ((summable_exp_neg_normNat hδ_pos).mul_left
        ‖(normNat m : ℂ)⁻¹ * ((2 / (Real.sqrt 3 * η) : ℝ) : ℂ)‖) fun h => ?_
    rw [norm_mul, norm_mul, norm_mul, norm_eAdd, mul_one, Complex.norm_exp, neg_re, ofReal_re]
    have harg : -(4 * Real.pi * (normNat h : ℝ) / (3 * η * (normNat m : ℝ))) =
        -(4 * Real.pi / (3 * η * (normNat m : ℝ))) * (normNat h : ℝ) := by ring
    rw [harg, norm_mul]

/-- **Lattice Gaussian mass limit**: for any `m ≠ 0` and `a ∈ 𝒪`,
`η * ∑' l : 𝒪, realGauss η (a + m l) → 2 / (√3 N(m))` as `η → 0⁺`. -/
theorem tendsto_eta_mul_realGauss_mod_m {m : EisensteinInt} (hm : m ≠ 0) (a : EisensteinInt) :
    Tendsto (fun η : ℝ => (η : ℂ) * ∑' l : EisensteinInt, realGauss η (toComplex (a + m * l)))
      (𝓝[>] 0) (𝓝 ((2 / (Real.sqrt 3 * (normNat m : ℝ)) : ℝ) : ℂ)) := by
  have hnm_pos : (0 : ℝ) < (normNat m : ℝ) := Nat.cast_pos.mpr (normNat_pos hm)
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  set C_lim : ℂ := ((2 / (Real.sqrt 3 * (normNat m : ℝ)) : ℝ) : ℂ)
  -- Express (η : ℂ) * ∑' l, realGauss η (a + m * l) - C_lim via poisson_eisenstein_mod_m for η > 0!
  rw [Metric.tendsto_nhds]
  intro ε hε
  -- Constant tail sum S₀ = ∑' h : EisensteinInt, exp (-2π N(h) / (3 N(m)))
  set α₀ : ℝ := 2 * Real.pi / (3 * (normNat m : ℝ))
  have hα₀_pos : 0 < α₀ := by positivity
  have hS₀_sum : Summable (fun h : EisensteinInt => Real.exp (-α₀ * (normNat h : ℝ))) :=
    summable_exp_neg_normNat hα₀_pos
  set S₀ : ℝ := ∑' h : EisensteinInt, Real.exp (-α₀ * (normNat h : ℝ))
  have hS₀_nonneg : 0 ≤ S₀ := tsum_nonneg fun _ => (Real.exp_pos _).le
  set K : ℝ := ‖C_lim‖ * S₀ + 1
  have hK_pos : 0 < K := by positivity
  -- Choose η₀ = min 1 (α₀ / (Real.log (K / ε) + 1)) so for 0 < η < η₀, exp (-α₀ / η) < ε / K!
  set η₀ : ℝ := min 1 (α₀ / (Real.log (K / ε) + 1))
  have hlog_pos : 0 < Real.log (K / ε) + 1 ∨ Real.log (K / ε) + 1 ≤ 0 := lt_or_ge _ _
  -- Simpler: use Tendsto (fun η => Real.exp (-α₀ / η)) (𝓝[>] 0) (𝓝 0)!
  have htend_exp : Tendsto (fun η : ℝ => ‖C_lim‖ * S₀ * Real.exp (-α₀ / η)) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun η : ℝ => -α₀ / η) (𝓝[>] 0) atBot := by
      have hinv : Tendsto (fun η : ℝ => η⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero
      have hneg : Tendsto (fun η : ℝ => (-α₀) * η⁻¹) (𝓝[>] 0) atBot :=
        Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hα₀_pos) hinv
      simpa [div_eq_mul_inv] using hneg
    have h2 : Tendsto (fun η : ℝ => Real.exp (-α₀ / η)) (𝓝[>] 0) (𝓝 0) :=
      Real.tendsto_exp_atBot.comp h1
    simpa using h2.const_mul (‖C_lim‖ * S₀)
  have hev1 : ∀ᶠ η : ℝ in 𝓝[>] 0, ‖C_lim‖ * S₀ * Real.exp (-α₀ / η) < ε := by
    have := (Metric.tendsto_nhds.mp htend_exp) ε hε
    filter_upwards [this] with η hη
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hη
    exact hη
  have hev2 : ∀ᶠ η : ℝ in 𝓝[>] 0, 0 < η ∧ η ≤ 1 := by
    have hgt : ∀ᶠ η : ℝ in 𝓝[>] 0, 0 < η := self_mem_nhdsWithin
    have hle : ∀ᶠ η : ℝ in 𝓝[>] 0, η ≤ 1 :=
      nhdsWithin_le_nhds (eventually_le_nhds zero_lt_one)
    exact hgt.and hle
  filter_upwards [hev1, hev2] with η hη_small ⟨hη_pos, hη_le1⟩
  rw [dist_eq_norm]
  -- Apply poisson_eisenstein_mod_m:
  have hpois := poisson_eisenstein_mod_m hm a (poissonAdmissible_realGauss_mod_m hm a hη_pos)
  have hdual_eq : ∀ h : EisensteinInt,
      eAdd (toComplex a * toComplex h / toComplex m) *
        eisensteinFourier (realGauss η) (toComplex h / toComplex m) =
      ((2 / (Real.sqrt 3 * η) : ℝ) : ℂ) *
        (eAdd (toComplex a * toComplex h / toComplex m) *
          Complex.exp (-((2 * α₀ * (normNat h : ℝ) / η : ℝ) : ℂ))) := by
    intro h
    rw [eisensteinFourier_realGauss hη_pos, norm_div, div_pow,
      ← Complex.normSq_eq_norm_sq, normSq_toComplex,
      ← Complex.normSq_eq_norm_sq, normSq_toComplex]
    have harg : 4 * Real.pi * ((normNat h : ℝ) / (normNat m : ℝ)) / (3 * η) =
        2 * α₀ * (normNat h : ℝ) / η := by
      simp only [α₀]; ring
    rw [harg]
    ring
  simp_rw [hdual_eq, tsum_mul_left] at hpois
  have hpref_eq : (η : ℂ) * ((normNat m : ℂ)⁻¹ * ((2 / (Real.sqrt 3 * η) : ℝ) : ℂ)) = C_lim := by
    simp only [C_lim]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hη_pos.ne', Complex.ofReal_ne_zero.mpr hsqrt3_pos.ne',
      Complex.ofReal_ne_zero.mpr hnm_pos.ne']
  have hdiff : (η : ℂ) * ∑' l : EisensteinInt, realGauss η (toComplex (a + m * l)) - C_lim =
      C_lim * ∑' h : EisensteinInt,
        if h = 0 then (0 : ℂ) else
          eAdd (toComplex a * toComplex h / toComplex m) *
            Complex.exp (-((2 * α₀ * (normNat h : ℝ) / η : ℝ) : ℂ)) := by
    rw [hpois, ← mul_assoc, ← mul_assoc, mul_assoc (η : ℂ), hpref_eq]
    set g : EisensteinInt → ℂ := fun h =>
      eAdd (toComplex a * toComplex h / toComplex m) *
        Complex.exp (-((2 * α₀ * (normNat h : ℝ) / η : ℝ) : ℂ))
    have hg_sum : Summable g := by
      refine Summable.of_norm_bounded (summable_exp_neg_normNat (by positivity : 0 < 2 * α₀ / η)) fun h => ?_
      simp only [g, norm_mul, norm_eAdd, one_mul, Complex.norm_exp, neg_re, ofReal_re]
      have : -(2 * α₀ * (normNat h : ℝ) / η) = -(2 * α₀ / η) * (normNat h : ℝ) := by ring
      rw [this]
    have hg0 : g 0 = 1 := by simp [g, eAdd_zero]
    have hsplit : ∑' h : EisensteinInt, g h =
        g 0 + ∑' h : EisensteinInt, if h = 0 then (0 : ℂ) else g h := by
      have h1 : ∀ h : EisensteinInt, g h = (if h = 0 then g 0 else 0) + (if h = 0 then 0 else g h) := by
        intro h; split_ifs with h0
        · subst h0; simp
        · simp
      have hsum0 : Summable (fun h : EisensteinInt => if h = 0 then g 0 else (0 : ℂ)) :=
        summable_of_ne_finset_zero (s := {0}) fun h hh => if_neg (Finset.notMem_singleton.mp hh)
      have hsum1 : Summable (fun h : EisensteinInt => if h = 0 then (0 : ℂ) else g h) := by
        refine Summable.of_norm_bounded hg_sum.norm fun h => ?_
        split_ifs <;> simp
      conv_lhs => rw [show g = fun h => (if h = 0 then g 0 else 0) + (if h = 0 then 0 else g h) from funext h1]
      rw [hsum0.tsum_add hsum1, tsum_ite_eq]
    rw [hsplit, hg0]
    ring
  rw [hdiff, norm_mul]
  have htail_le : ‖∑' h : EisensteinInt,
        if h = 0 then (0 : ℂ) else
          eAdd (toComplex a * toComplex h / toComplex m) *
            Complex.exp (-((2 * α₀ * (normNat h : ℝ) / η : ℝ) : ℂ))‖ ≤
      S₀ * Real.exp (-α₀ / η) := by
    have hdom : Summable (fun h : EisensteinInt => Real.exp (-α₀ * (normNat h : ℝ)) * Real.exp (-α₀ / η)) :=
      hS₀_sum.mul_right _
    have hle_pt : ∀ h : EisensteinInt,
        ‖if h = 0 then (0 : ℂ) else
          eAdd (toComplex a * toComplex h / toComplex m) *
            Complex.exp (-((2 * α₀ * (normNat h : ℝ) / η : ℝ) : ℂ))‖ ≤
        Real.exp (-α₀ * (normNat h : ℝ)) * Real.exp (-α₀ / η) := by
      intro h
      split_ifs with h0
      · rw [norm_zero]; positivity
      · rw [norm_mul, norm_eAdd, one_mul, Complex.norm_exp, neg_re, ofReal_re, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hn1 : (1 : ℝ) ≤ (normNat h : ℝ) := by
          exact_mod_cast normNat_pos h0
        have hαn_nn : 0 ≤ α₀ * (normNat h : ℝ) := mul_nonneg hα₀_pos.le (Nat.cast_nonneg _)
        have h1 : α₀ * (normNat h : ℝ) ≤ α₀ * (normNat h : ℝ) / η :=
          le_div_iff₀ hη_pos |>.mpr (by nlinarith)
        have h2 : α₀ / η ≤ α₀ * (normNat h : ℝ) / η :=
          div_le_div_of_nonneg_right (by nlinarith) hη_pos.le
        have h3 : 2 * α₀ * (normNat h : ℝ) / η =
            α₀ * (normNat h : ℝ) / η + α₀ * (normNat h : ℝ) / η := by ring
        rw [neg_div]
        linarith
    calc ‖∑' h : EisensteinInt,
            if h = 0 then (0 : ℂ) else
              eAdd (toComplex a * toComplex h / toComplex m) *
                Complex.exp (-((2 * α₀ * (normNat h : ℝ) / η : ℝ) : ℂ))‖
        ≤ ∑' h : EisensteinInt,
            ‖if h = 0 then (0 : ℂ) else
              eAdd (toComplex a * toComplex h / toComplex m) *
                Complex.exp (-((2 * α₀ * (normNat h : ℝ) / η : ℝ) : ℂ))‖ :=
          norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle_pt hdom)
      _ ≤ ∑' h : EisensteinInt, Real.exp (-α₀ * (normNat h : ℝ)) * Real.exp (-α₀ / η) :=
          Summable.tsum_le_tsum hle_pt
            (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle_pt hdom) hdom
      _ = S₀ * Real.exp (-α₀ / η) := tsum_mul_right
  calc ‖C_lim‖ * ‖∑' h : EisensteinInt,
          if h = 0 then (0 : ℂ) else
            eAdd (toComplex a * toComplex h / toComplex m) *
              Complex.exp (-((2 * α₀ * (normNat h : ℝ) / η : ℝ) : ℂ))‖
      ≤ ‖C_lim‖ * (S₀ * Real.exp (-α₀ / η)) :=
        mul_le_mul_of_nonneg_left htail_le (norm_nonneg _)
    _ = ‖C_lim‖ * S₀ * Real.exp (-α₀ / η) := by ring
    _ < ε := hη_small

/-! ### 2. `PoissonAdmissible (gaussQuadFn c η)` and evaluation of `GammaQuad c` -/

/-- `PoissonAdmissible` for the complex quadratic Gaussian `gaussQuadFn c η`. -/
lemma poissonAdmissible_gaussQuad {c : EisensteinInt} (hc : c ≠ 0) {η : ℝ} (hη : 0 < η) :
    PoissonAdmissible (gaussQuadFn c η) := by
  have hcC : toComplex c ≠ 0 := fun h => hc (toComplex_injective (by simpa using h))
  -- Expand (x₁ + x₂ ω)² / toComplex c = (1 / c) x₁² + (2 ω / c) x₁ x₂ + (ω² / c) x₂².
  set κ : ℝ := 4 * Real.pi / Real.sqrt 3
  set β₁ : ℝ := κ * ((1 : ℂ) / toComplex c).im
  set β₂ : ℝ := κ * (omegaC / toComplex c).im
  set β₃ : ℝ := κ * (omegaC ^ 2 / toComplex c).im
  set A : ℂ := ((Real.pi * η : ℝ) : ℂ) - (β₁ : ℂ) * Complex.I
  set B : ℂ := ((-(Real.pi * η / 2) : ℝ) : ℂ) - (β₂ : ℂ) * Complex.I
  set D : ℂ := ((Real.pi * η : ℝ) : ℂ) - (β₃ : ℂ) * Complex.I
  refine poissonAdmissible_of_cexp_quad2D (A := A) (B := B) (D := D) (E := 0) (F := 0) (G := 0)
    (δ := Real.pi * η / 2) (by positivity) ?_ ?_ ?_
  · intro x₁ x₂
    unfold gaussQuadFn realGauss eAdd
    rw [← Complex.exp_add]
    congr 1
    have hnsq : ‖basisMap (x₁, x₂)‖ ^ 2 = x₁ ^ 2 - x₁ * x₂ + x₂ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [basisMap_apply, add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im,
        omegaC, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
      have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      nlinarith [hsq3]
    have him : ((basisMap (x₁, x₂)) ^ 2 / toComplex c).im =
        ((1 : ℂ) / toComplex c).im * x₁ ^ 2 +
        2 * (omegaC / toComplex c).im * x₁ * x₂ +
        (omegaC ^ 2 / toComplex c).im * x₂ ^ 2 := by
      have hsq : (basisMap (x₁, x₂)) ^ 2 / toComplex c =
          ((1 : ℂ) / toComplex c) * ((x₁ ^ 2 : ℝ) : ℂ) +
          (omegaC / toComplex c) * ((2 * x₁ * x₂ : ℝ) : ℂ) +
          (omegaC ^ 2 / toComplex c) * ((x₂ ^ 2 : ℝ) : ℂ) := by
        simp only [basisMap_apply]; push_cast; ring
      rw [hsq, add_im, add_im, mul_im, mul_im, mul_im, ofReal_re, ofReal_im, ofReal_re, ofReal_im,
        ofReal_re, ofReal_im, mul_zero, zero_add, mul_zero, zero_add, mul_zero, zero_add]
      ring
    rw [hnsq, him]
    simp only [A, B, D, β₁, β₂, β₃, κ]
    push_cast
    ring
  · intro x₁ x₂
    simp only [A, B, D, ← Complex.ofReal_pow, add_re, sub_re, mul_re, mul_im, sub_im,
      ofReal_re, ofReal_im, Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat,
      mul_zero, zero_mul, sub_zero, add_zero, mul_one]
    nlinarith [sq_nonneg (x₁ - x₂), mul_pos Real.pi_pos hη]
  · -- h_dual: eisensteinFourier_gaussQuad gives Gaussian decay!
    simp_rw [eisensteinFourier_gaussQuad hc hη]
    have hδ_pos : 0 < Real.pi * η * (normNat c : ℝ) / (4 * rEta c η) := by
      have : (0 : ℝ) < (normNat c : ℝ) := Nat.cast_pos.mpr (normNat_pos hc)
      have := rEta_pos c η
      positivity
    refine Summable.of_norm_bounded
      ((summable_exp_neg_normNat hδ_pos).mul_left
        ‖((‖toComplex c‖ / (2 * Real.sqrt (rEta c η)) : ℝ) : ℂ)‖) fun h => ?_
    rw [norm_mul, norm_mul, norm_eAdd, mul_one, Complex.norm_exp, neg_re, ofReal_re,
      ← Complex.normSq_eq_norm_sq, normSq_toComplex]
    have harg : -(Real.pi * η * (normNat c : ℝ) * (normNat h : ℝ) / (4 * rEta c η)) =
        -(Real.pi * η * (normNat c : ℝ) / (4 * rEta c η)) * (normNat h : ℝ) := by ring
    rw [harg]

/-! ### 3. Evaluation of `GammaQuad c = gammaQuadFormula c` (`paper2.tex` \eqref{eq:quadratic-gaussian}) -/

/-- Elementary phase-Lipschitz bound: `‖cexp (t * I) - cexp (s * I)‖ ≤ |t - s|` for `t, s : ℝ`. -/
private lemma norm_cexp_mul_I_sub_le (t s : ℝ) :
    ‖Complex.exp ((t : ℂ) * Complex.I) - Complex.exp ((s : ℂ) * Complex.I)‖ ≤ |t - s| := by
  have h1 : Complex.exp ((t : ℂ) * Complex.I) - Complex.exp ((s : ℂ) * Complex.I) =
      Complex.exp ((s : ℂ) * Complex.I) * (Complex.exp (((t - s : ℝ) : ℂ) * Complex.I) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2; push_cast; ring
  rw [h1, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  set x := t - s
  have hsq : ‖Complex.exp ((x : ℂ) * Complex.I) - 1‖ ^ 2 ≤ |x| ^ 2 := by
    rw [Complex.exp_mul_I, Complex.sq_norm, Complex.normSq_apply]
    simp only [sub_re, sub_im, add_re, add_im, mul_re, mul_im, Complex.cos_ofReal_re,
      Complex.cos_ofReal_im, Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.I_re,
      Complex.I_im, one_re, one_im, mul_zero, mul_one, sub_zero, add_zero, sub_self]
    have htrig : (Real.cos x - 1) ^ 2 + Real.sin x ^ 2 = 4 * Real.sin (x / 2) ^ 2 := by
      have hsc := Real.sin_sq_add_cos_sq x
      have hcos : Real.cos x = 1 - 2 * Real.sin (x / 2) ^ 2 := by
        have := Real.cos_two_mul' (x / 2)
        have hsc2 := Real.sin_sq_add_cos_sq (x / 2)
        rw [show 2 * (x / 2) = x by ring] at this
        linarith
      nlinarith
    have hsin : Real.sin (x / 2) ^ 2 ≤ (x / 2) ^ 2 := by
      have h := Real.abs_sin_le_abs (x := x / 2)
      have h2 := pow_le_pow_left₀ (abs_nonneg _) h 2
      simpa [sq_abs] using h2
    rw [sq_abs]
    nlinarith
  exact le_of_sq_le_sq hsq (abs_nonneg x)

/-- Explicit bijection `Fin 4 × EisensteinInt ≃ EisensteinInt` for `𝒪 / 2𝒪` with representatives
`{0, 1, ω, 1 + ω}`. -/
private def repMod2 : Fin 4 → EisensteinInt
  | 0 => 0
  | 1 => 1
  | 2 => omega
  | 3 => 1 + omega

private def splitMod2Equiv : Fin 4 × EisensteinInt ≃ EisensteinInt where
  toFun p := repMod2 p.1 + 2 * p.2
  invFun w :=
    let idx : Fin 4 :=
      if w.a % 2 = 0 then
        if w.b % 2 = 0 then 0 else 2
      else
        if w.b % 2 = 0 then 1 else 3
    (idx, ⟨w.a / 2, w.b / 2⟩)
  left_inv := fun ⟨i, l⟩ => by
    fin_cases i <;>
    · apply Prod.ext
      · simp [repMod2, omega]
      · ext <;> simp [repMod2, omega] <;> omega
  right_inv w := by
    dsimp only
    split_ifs <;> (ext <;> simp [repMod2, omega] <;> omega)

set_option maxHeartbeats 600000 in
/-- **Analytic evaluation of the quadratic Gauss sum** (`paper2.tex` \eqref{eq:quadratic-gaussian}):
for every `c ∈ 𝒪` with `¬ 2 ∣ c`,
`GammaQuad c = gammaQuadFormula c = (1 + I^(-c.b) + I^(c.a) + I^(c.b - c.a)) / 2`. -/
theorem gammaQuad_eq_formula {c : EisensteinInt} (h2 : ¬ (2 : EisensteinInt) ∣ c) :
    GammaQuad c = gammaQuadFormula c := by
  have hc : c ≠ 0 := fun h0 => h2 (h0 ▸ dvd_zero 2)
  have hcC : toComplex c ≠ 0 := fun h => hc (toComplex_injective (by simpa using h))
  have hnc_pos : (0 : ℝ) < (normNat c : ℝ) := Nat.cast_pos.mpr (normNat_pos hc)
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrtc_pos : 0 < Real.sqrt (normNat c) := Real.sqrt_pos.mpr hnc_pos
  have hnorm_c : ‖toComplex c‖ = Real.sqrt (normNat c) := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← Complex.normSq_eq_norm_sq, normSq_toComplex]
  set C₀ : ℂ := ((2 / (Real.sqrt 3 * Real.sqrt (normNat c)) : ℝ) : ℂ)
  have hC₀_ne : C₀ ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  -- Step 1: LHS limit: η * ∑' z, gaussQuadFn c η (toComplex z) → C₀ * GammaQuad c as η → 0⁺.
  have htend_lhs : Tendsto (fun η : ℝ => (η : ℂ) * ∑' z : EisensteinInt, gaussQuadFn c η (toComplex z))
      (𝓝[>] 0) (𝓝 (C₀ * GammaQuad c)) := by
    letI : Fintype (QuotMod c) := @Fintype.ofFinite _ (finite_quotMod hc)
    let rep : QuotMod c → EisensteinInt := fun x => (Ideal.Quotient.mk_surjective x).choose
    have hrep : ∀ x : QuotMod c, mkMod c (rep x) = x := fun x =>
      (Ideal.Quotient.mk_surjective x).choose_spec
    let quotOf : EisensteinInt → EisensteinInt := fun k =>
      (mkMod_eq_iff.mp ((hrep (mkMod c k)).symm)).choose
    have hquotOf : ∀ k : EisensteinInt, k - rep (mkMod c k) = c * quotOf k := fun k =>
      (mkMod_eq_iff.mp ((hrep (mkMod c k)).symm)).choose_spec
    let eSplit : QuotMod c × EisensteinInt ≃ EisensteinInt :=
      { toFun := fun p => rep p.1 + c * p.2
        invFun := fun k => (mkMod c k, quotOf k)
        left_inv := fun ⟨x, l⟩ => by
          have hmk : mkMod c (rep x + c * l) = x := by
            rw [map_add, map_mul, hrep, mkMod_eq_zero_iff.mpr dvd_rfl, zero_mul, add_zero]
          apply Prod.ext
          · exact hmk
          · dsimp only
            have h1 := hquotOf (rep x + c * l)
            rw [hmk] at h1
            exact (mul_left_cancel₀ hc (by linear_combination h1)).symm
        right_inv := fun k => by dsimp only; linear_combination -(hquotOf k) }
    have hsum_eq : ∀ η : ℝ, 0 < η →
        (η : ℂ) * ∑' z : EisensteinInt, gaussQuadFn c η (toComplex z) =
        ∑ x : QuotMod c, eMod c (x ^ 2) *
          ((η : ℂ) * ∑' l : EisensteinInt, realGauss η (toComplex (rep x + c * l))) := by
      intro η hη
      have hsum_g : Summable (fun z : EisensteinInt => gaussQuadFn c η (toComplex z)) := by
        refine Summable.of_norm_bounded (summable_exp_neg_normNat (by positivity : 0 < Real.pi * η)) fun z => ?_
        unfold gaussQuadFn realGauss
        rw [norm_mul, norm_eAdd, one_mul, Complex.norm_exp, neg_re, ofReal_re,
          ← Complex.normSq_eq_norm_sq, normSq_toComplex]
        have : -(Real.pi * η * (normNat z : ℝ)) = -(Real.pi * η) * (normNat z : ℝ) := by ring
        rw [this]
      have hpair : Summable (fun p : QuotMod c × EisensteinInt =>
          gaussQuadFn c η (toComplex (eSplit p))) := hsum_g.comp_injective eSplit.injective
      rw [← eSplit.tsum_eq (fun z => gaussQuadFn c η (toComplex z)),
        hpair.tsum_prod' (fun x => hpair.comp_injective (Prod.mk_right_injective x)),
        tsum_fintype, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hphase : ∀ l : EisensteinInt,
          gaussQuadFn c η (toComplex (eSplit (x, l))) =
            eMod c (x ^ 2) * realGauss η (toComplex (rep x + c * l)) := by
        intro l
        dsimp only [gaussQuadFn, eSplit, Equiv.coe_fn_mk]
        congr 1
        have hdiv : (toComplex (rep x + c * l)) ^ 2 / toComplex c =
            (toComplex (rep x)) ^ 2 / toComplex c + toComplex (2 * rep x * l + c * l ^ 2) := by
          simp only [map_add, map_mul, map_pow, map_ofNat]
          field_simp [hcC]
          ring
        rw [hdiv, eAdd_add, eAdd_toComplex, mul_one]
        conv_rhs => rw [← hrep x, ← map_pow, eMod_mk hc, map_pow]
      simp_rw [hphase, tsum_mul_left]
      ring
    have htend_sum : Tendsto (fun η : ℝ => ∑ x : QuotMod c, eMod c (x ^ 2) *
          ((η : ℂ) * ∑' l : EisensteinInt, realGauss η (toComplex (rep x + c * l))))
        (𝓝[>] 0) (𝓝 (∑ x : QuotMod c, eMod c (x ^ 2) *
          ((2 / (Real.sqrt 3 * (normNat c : ℝ)) : ℝ) : ℂ))) := by
      refine tendsto_finsetSum _ fun x _ => ?_
      exact (tendsto_eta_mul_realGauss_mod_m hc (rep x)).const_mul _
    have hlim_eq : ∑ x : QuotMod c, eMod c (x ^ 2) *
          ((2 / (Real.sqrt 3 * (normNat c : ℝ)) : ℝ) : ℂ) = C₀ * GammaQuad c := by
      rw [← Finset.sum_mul]
      simp only [GammaQuad, dif_pos hc, C₀]
      have hsq : (Real.sqrt (normNat c) : ℂ) * (Real.sqrt (normNat c) : ℂ) = (normNat c : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt hnc_pos.le, Complex.ofReal_natCast]
      push_cast
      rw [← hsq]
      field_simp [Complex.ofReal_ne_zero.mpr hsqrt3_pos.ne', Complex.ofReal_ne_zero.mpr hsqrtc_pos.ne']
    rw [← hlim_eq]
    exact htend_sum.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun η hη => (hsum_eq η hη).symm)
  -- Step 2: RHS main term (with r_η = 1) limit → C₀ * gammaQuadFormula c.
  let mainTerm : ℝ → EisensteinInt → ℂ := fun η w =>
    ((‖toComplex c‖ / 2 : ℝ) : ℂ) *
      Complex.exp (-((Real.pi * η * (normNat c : ℝ) * (normNat w : ℝ) / 4 : ℝ) : ℂ)) *
      eAdd (-(toComplex c * (toComplex w) ^ 2 / 4))
  have htend_main : Tendsto (fun η : ℝ => (η : ℂ) * ∑' w : EisensteinInt, mainTerm η w)
      (𝓝[>] 0) (𝓝 (C₀ * gammaQuadFormula c)) := by
    have hmain_eq : ∀ η : ℝ, 0 < η →
        (η : ℂ) * ∑' w : EisensteinInt, mainTerm η w =
        ((‖toComplex c‖ / 2 : ℝ) : ℂ) * ((4 / (normNat c : ℝ) : ℝ) : ℂ) *
          ∑ i : Fin 4, eAdd (-(toComplex c * (toComplex (repMod2 i)) ^ 2 / 4)) *
            (((η * (normNat c : ℝ) / 4 : ℝ) : ℂ) *
              ∑' l : EisensteinInt,
                realGauss (η * (normNat c : ℝ) / 4) (toComplex (repMod2 i + 2 * l))) := by
      intro η hη
      have hsum_m : Summable (fun w : EisensteinInt => mainTerm η w) := by
        refine Summable.of_norm_bounded
          ((summable_exp_neg_normNat (by positivity : 0 < Real.pi * η * (normNat c : ℝ) / 4)).mul_left
            ‖((‖toComplex c‖ / 2 : ℝ) : ℂ)‖) fun w => ?_
        simp only [mainTerm, norm_mul, norm_eAdd, mul_one, Complex.norm_exp, neg_re, ofReal_re]
        have : -(Real.pi * η * (normNat c : ℝ) * (normNat w : ℝ) / 4) =
            -(Real.pi * η * (normNat c : ℝ) / 4) * (normNat w : ℝ) := by ring
        rw [this]
      have hpair : Summable (fun p : Fin 4 × EisensteinInt => mainTerm η (splitMod2Equiv p)) :=
        hsum_m.comp_injective splitMod2Equiv.injective
      rw [← splitMod2Equiv.tsum_eq (fun w => mainTerm η w),
        hpair.tsum_prod' (fun i => hpair.comp_injective (Prod.mk_right_injective i)),
        tsum_fintype, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hterm : ∀ l : EisensteinInt,
          mainTerm η (splitMod2Equiv (i, l)) =
            (((‖toComplex c‖ / 2 : ℝ) : ℂ) * eAdd (-(toComplex c * (toComplex (repMod2 i)) ^ 2 / 4))) *
              realGauss (η * (normNat c : ℝ) / 4) (toComplex (repMod2 i + 2 * l)) := by
        intro l
        dsimp only [mainTerm, splitMod2Equiv, Equiv.coe_fn_mk, realGauss]
        have hphase : eAdd (-(toComplex c * (toComplex (repMod2 i + 2 * l)) ^ 2 / 4)) =
            eAdd (-(toComplex c * (toComplex (repMod2 i)) ^ 2 / 4)) := by
          have hdiv : -(toComplex c * (toComplex (repMod2 i + 2 * l)) ^ 2 / 4) =
              -(toComplex c * (toComplex (repMod2 i)) ^ 2 / 4) +
              toComplex (-(c * repMod2 i * l + c * l ^ 2)) := by
            simp only [map_neg, map_add, map_mul, map_pow, map_ofNat]
            ring
          rw [hdiv, eAdd_add, eAdd_toComplex, mul_one]
        rw [hphase, ← Complex.normSq_eq_norm_sq, normSq_toComplex]
        have harg : Real.pi * η * (normNat c : ℝ) * (normNat (repMod2 i + 2 * l) : ℝ) / 4 =
            Real.pi * (η * (normNat c : ℝ) / 4) * (normNat (repMod2 i + 2 * l) : ℝ) := by ring
        rw [harg]
        ring
      simp_rw [hterm, tsum_mul_left]
      push_cast
      have hncC : (normNat c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (normNat_pos hc).ne'
      field_simp [hncC]
    have hscale_tend : Tendsto (fun η : ℝ => η * (normNat c : ℝ) / 4) (𝓝[>] 0) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Filter.eventually_of_mem self_mem_nhdsWithin fun η hη => by
        show 0 < η * (normNat c : ℝ) / 4; have hη' : 0 < η := hη; positivity⟩
      have h1 : Tendsto (fun η : ℝ => η * (normNat c : ℝ) / 4) (𝓝 0) (𝓝 (0 * (normNat c : ℝ) / 4)) :=
        ((continuous_id.mul continuous_const).div_const 4).tendsto 0
      simpa using h1.mono_left nhdsWithin_le_nhds
    have h2ne : (2 : EisensteinInt) ≠ 0 := by decide
    have hn2 : normNat (2 : EisensteinInt) = 4 := by decide
    have htend_sum : Tendsto (fun η : ℝ =>
        ((‖toComplex c‖ / 2 : ℝ) : ℂ) * ((4 / (normNat c : ℝ) : ℝ) : ℂ) *
          ∑ i : Fin 4, eAdd (-(toComplex c * (toComplex (repMod2 i)) ^ 2 / 4)) *
            (((η * (normNat c : ℝ) / 4 : ℝ) : ℂ) *
              ∑' l : EisensteinInt,
                realGauss (η * (normNat c : ℝ) / 4) (toComplex (repMod2 i + 2 * l))))
        (𝓝[>] 0)
        (𝓝 (((‖toComplex c‖ / 2 : ℝ) : ℂ) * ((4 / (normNat c : ℝ) : ℝ) : ℂ) *
          ∑ i : Fin 4, eAdd (-(toComplex c * (toComplex (repMod2 i)) ^ 2 / 4)) *
            ((2 / (Real.sqrt 3 * (normNat (2 : EisensteinInt) : ℝ)) : ℝ) : ℂ))) := by
      refine Tendsto.const_mul _ (tendsto_finsetSum _ fun i _ => ?_)
      exact ((tendsto_eta_mul_realGauss_mod_m h2ne (repMod2 i)).comp hscale_tend).const_mul _
    have hlim_eq : ((‖toComplex c‖ / 2 : ℝ) : ℂ) * ((4 / (normNat c : ℝ) : ℝ) : ℂ) *
          ∑ i : Fin 4, eAdd (-(toComplex c * (toComplex (repMod2 i)) ^ 2 / 4)) *
            ((2 / (Real.sqrt 3 * (normNat (2 : EisensteinInt) : ℝ)) : ℝ) : ℂ) =
        C₀ * gammaQuadFormula c := by
      rw [← Finset.sum_mul, Fin.sum_univ_four]
      simp only [repMod2, hn2, hnorm_c, C₀]
      rw [← sum_mod_two_eq_gammaQuadFormula c]
      have hsq : (Real.sqrt (normNat c) : ℂ) * (Real.sqrt (normNat c) : ℂ) = (normNat c : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt hnc_pos.le, Complex.ofReal_natCast]
      push_cast
      rw [← hsq]
      field_simp [Complex.ofReal_ne_zero.mpr hsqrt3_pos.ne', Complex.ofReal_ne_zero.mpr hsqrtc_pos.ne']
    rw [← hlim_eq]
    exact htend_sum.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun η hη => (hmain_eq η hη).symm)
  -- Step 3: RHS error term (eisensteinFourier - mainTerm) → 0 as η → 0⁺!
  have htend_err : Tendsto (fun η : ℝ => (η : ℂ) * ∑' w : EisensteinInt,
      (eisensteinFourier (gaussQuadFn c η) (toComplex w) - mainTerm η w))
      (𝓝[>] 0) (𝓝 0) := by
    -- Bound the error by C_err * η * ((η * N(c) / 16) * ∑' w, realGauss (η * N(c) / 16) (toComplex w)) → 0!
    set C_err : ℝ :=
      (‖toComplex c‖ / 2) * (3 * (normNat c : ℝ) / 16) *
        (16 / (normNat c : ℝ)) *
        (1 + 4 + (8 * Real.sqrt (normNat c) / Real.sqrt 3) * (16 / (Real.pi * (normNat c : ℝ))))
    have hC_err_nonneg : 0 ≤ C_err := by positivity
    -- Let M(η) = (η * N(c) / 16) * ∑' w, exp(-π (η N(c) / 16) N(w)) → 2 / √3 as η → 0⁺.
    have hscale16 : Tendsto (fun η : ℝ => η * (normNat c : ℝ) / 16) (𝓝[>] 0) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Filter.eventually_of_mem self_mem_nhdsWithin fun η hη => by
        show 0 < η * (normNat c : ℝ) / 16; have hη' : 0 < η := hη; positivity⟩
      have h1 : Tendsto (fun η : ℝ => η * (normNat c : ℝ) / 16) (𝓝 0) (𝓝 (0 * (normNat c : ℝ) / 16)) :=
        ((continuous_id.mul continuous_const).div_const 16).tendsto 0
      simpa using h1.mono_left nhdsWithin_le_nhds
    have htend_mass : Tendsto (fun η : ℝ =>
        ‖((η * (normNat c : ℝ) / 16 : ℝ) : ℂ) *
          ∑' w : EisensteinInt, realGauss (η * (normNat c : ℝ) / 16) (toComplex (0 + 1 * w))‖)
        (𝓝[>] 0) (𝓝 ‖((2 / (Real.sqrt 3 * (normNat (1 : EisensteinInt) : ℝ)) : ℝ) : ℂ)‖) :=
      ((tendsto_eta_mul_realGauss_mod_m one_ne_zero 0).comp hscale16).norm
    have htend_bound : Tendsto (fun η : ℝ =>
        C_err * η *
          ‖((η * (normNat c : ℝ) / 16 : ℝ) : ℂ) *
            ∑' w : EisensteinInt, realGauss (η * (normNat c : ℝ) / 16) (toComplex (0 + 1 * w))‖)
        (𝓝[>] 0) (𝓝 0) := by
      have hη0 : Tendsto (fun η : ℝ => C_err * η) (𝓝[>] 0) (𝓝 0) := by
        have h0 : Tendsto (fun η : ℝ => C_err * η) (𝓝 0) (𝓝 (C_err * 0)) :=
          (continuous_const.mul continuous_id).tendsto 0
        rw [mul_zero] at h0
        exact h0.mono_left nhdsWithin_le_nhds
      simpa using hη0.mul htend_mass
    refine squeeze_zero_norm' ?_ htend_bound
    have hev : ∀ᶠ η : ℝ in 𝓝[>] 0, 0 < η ∧ η ≤ 1 ∧ 3 * (normNat c : ℝ) * η ^ 2 / 16 ≤ 1 := by
      have hgt : ∀ᶠ η : ℝ in 𝓝[>] 0, 0 < η := self_mem_nhdsWithin
      have hle1 : ∀ᶠ η : ℝ in 𝓝[>] 0, η ≤ 1 :=
        nhdsWithin_le_nhds (eventually_le_nhds zero_lt_one)
      have hle : ∀ᶠ η : ℝ in 𝓝[>] 0, 3 * (normNat c : ℝ) * η ^ 2 / 16 ≤ 1 := by
        have hcont : Tendsto (fun η : ℝ => 3 * (normNat c : ℝ) * η ^ 2 / 16) (𝓝 0) (𝓝 0) := by
          have h0 : Tendsto (fun η : ℝ => 3 * (normNat c : ℝ) * η ^ 2 / 16) (𝓝 0)
              (𝓝 (3 * (normNat c : ℝ) * (0 : ℝ) ^ 2 / 16)) :=
            ((continuous_const.mul (continuous_id.pow 2)).div_const 16).tendsto 0
          simpa using h0
        exact (hcont.mono_left nhdsWithin_le_nhds).eventually (eventually_le_nhds zero_lt_one)
      exact hgt.and (hle1.and hle)
    filter_upwards [hev] with η ⟨hη_pos, hη_le1, hr_le⟩
    have hr_ge1 : 1 ≤ rEta c η := by unfold rEta; linarith [show 0 ≤ 3 * (normNat c : ℝ) * η ^ 2 / 16 by positivity]
    have hr_le2 : rEta c η ≤ 2 := by unfold rEta; linarith
    have hr_sub : rEta c η - 1 = 3 * (normNat c : ℝ) * η ^ 2 / 16 := by unfold rEta; ring
    have hr_pos : 0 < rEta c η := rEta_pos c η
    -- Pointwise error bound for each w : EisensteinInt:
    set α16 : ℝ := Real.pi * (η * (normNat c : ℝ) / 16)
    have hα16_pos : 0 < α16 := by positivity
    have hpt : ∀ w : EisensteinInt,
        ‖eisensteinFourier (gaussQuadFn c η) (toComplex w) - mainTerm η w‖ ≤
          (‖toComplex c‖ / 2) * (rEta c η - 1) *
            (1 + 4 + (8 * Real.sqrt (normNat c) / Real.sqrt 3) * (16 / (Real.pi * (normNat c : ℝ) * η))) *
            Real.exp (-α16 * (normNat w : ℝ)) := by
      intro w
      rw [eisensteinFourier_gaussQuad hc hη_pos]
      simp only [mainTerm]
      have hnw : ‖toComplex w‖ ^ 2 = (normNat w : ℝ) := by
        rw [← Complex.normSq_eq_norm_sq, normSq_toComplex]
      rw [hnw]
      set a : ℝ := Real.pi * η * (normNat c : ℝ) * (normNat w : ℝ) / 4
      have ha_nonneg : 0 ≤ a := by positivity
      have ha_eq : Real.pi * η * (normNat c : ℝ) * (normNat w : ℝ) / (4 * rEta c η) = a / rEta c η := by
        simp only [a]; ring
      rw [ha_eq]
      -- Triangle inequality: A₁ E₁ P₁ - A₀ E₀ P₀ = (A₁ - A₀) E₁ P₁ + A₀ (E₁ - E₀) P₁ + A₀ E₀ (P₁ - P₀)
      set A₁ : ℂ := ((‖toComplex c‖ / (2 * Real.sqrt (rEta c η)) : ℝ) : ℂ)
      set A₀ : ℂ := ((‖toComplex c‖ / 2 : ℝ) : ℂ)
      set E₁ : ℂ := Complex.exp (-((a / rEta c η : ℝ) : ℂ))
      set E₀ : ℂ := Complex.exp (-((a : ℝ) : ℂ))
      set P₁ : ℂ := eAdd (-(toComplex c * (toComplex w) ^ 2 / ((4 * rEta c η : ℝ) : ℂ)))
      set P₀ : ℂ := eAdd (-(toComplex c * (toComplex w) ^ 2 / 4))
      have hdecomp : A₁ * E₁ * P₁ - A₀ * E₀ * P₀ =
          (A₁ - A₀) * E₁ * P₁ + A₀ * (E₁ - E₀) * P₁ + A₀ * E₀ * (P₁ - P₀) := by ring
      rw [hdecomp]
      have hE₁_norm : ‖E₁‖ = Real.exp (-(a / rEta c η)) := by simp [E₁, Complex.norm_exp]
      have hE₀_norm : ‖E₀‖ = Real.exp (-a) := by simp [E₀, Complex.norm_exp]
      have hE₁_le : Real.exp (-(a / rEta c η)) ≤ Real.exp (-α16 * (normNat w : ℝ)) := by
        apply Real.exp_le_exp.mpr
        have h1 : α16 * (normNat w : ℝ) = a / 4 := by simp only [α16, a]; ring
        rw [neg_mul, h1, neg_le_neg_iff]
        have : a / 4 ≤ a / 2 := by linarith
        have : a / 2 ≤ a / rEta c η := div_le_div_of_nonneg_left ha_nonneg hr_pos hr_le2
        linarith
      have hE₀_le : Real.exp (-a) ≤ Real.exp (-α16 * (normNat w : ℝ)) := by
        apply Real.exp_le_exp.mpr
        have h1 : α16 * (normNat w : ℝ) = a / 4 := by simp only [α16, a]; ring
        linarith
      -- Term 1: ‖(A₁ - A₀) * E₁ * P₁‖ ≤ (‖c‖/2) * (r_η - 1) * exp(-α16 N(w))
      have ht1 : ‖(A₁ - A₀) * E₁ * P₁‖ ≤
          (‖toComplex c‖ / 2) * (rEta c η - 1) * Real.exp (-α16 * (normNat w : ℝ)) := by
        rw [norm_mul, norm_mul, norm_eAdd, mul_one, hE₁_norm]
        have hA_diff : ‖A₁ - A₀‖ ≤ (‖toComplex c‖ / 2) * (rEta c η - 1) := by
          rw [show A₁ - A₀ = ((‖toComplex c‖ / 2 * (1 / Real.sqrt (rEta c η) - 1) : ℝ) : ℂ) by
            simp only [A₁, A₀]; push_cast; ring, Complex.norm_real, Real.norm_eq_abs, abs_mul,
            abs_of_nonneg (by positivity)]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hsr_ge1 : 1 ≤ Real.sqrt (rEta c η) := by
            rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hr_ge1
          have hle0 : 1 / Real.sqrt (rEta c η) ≤ 1 := div_le_one_of_le₀ hsr_ge1 (by positivity)
          rw [abs_of_nonpos (by linarith)]
          have hsr_le : Real.sqrt (rEta c η) ≤ rEta c η := by nlinarith [Real.sq_sqrt hr_pos.le]
          have hdiff : 1 - 1 / Real.sqrt (rEta c η) = (Real.sqrt (rEta c η) - 1) / Real.sqrt (rEta c η) := by
            field_simp [(Real.sqrt_pos.mpr hr_pos).ne']
          rw [show -(1 / Real.sqrt (rEta c η) - 1) = 1 - 1 / Real.sqrt (rEta c η) by ring, hdiff]
          exact (div_le_self (by linarith) hsr_ge1).trans (by linarith)
        exact mul_le_mul hA_diff hE₁_le (Real.exp_pos _).le (by positivity)
      -- Term 2: ‖A₀ * (E₁ - E₀) * P₁‖ ≤ (‖c‖/2) * (r_η - 1) * 4 * exp(-α16 N(w))
      have ht2 : ‖A₀ * (E₁ - E₀) * P₁‖ ≤
          (‖toComplex c‖ / 2) * (rEta c η - 1) * 4 * Real.exp (-α16 * (normNat w : ℝ)) := by
        rw [norm_mul, norm_mul, norm_eAdd, mul_one]
        have hA₀ : ‖A₀‖ = ‖toComplex c‖ / 2 := by
          rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        rw [hA₀]
        have hE_diff : ‖E₁ - E₀‖ ≤ 4 * (rEta c η - 1) * Real.exp (-α16 * (normNat w : ℝ)) := by
          rw [show E₁ - E₀ = ((Real.exp (-(a / rEta c η)) - Real.exp (-a) : ℝ) : ℂ) by
            simp only [E₁, E₀, ← Complex.ofReal_exp, ← Complex.ofReal_sub, ← Complex.ofReal_neg],
            Complex.norm_real, Real.norm_eq_abs]
          have hge : Real.exp (-a) ≤ Real.exp (-(a / rEta c η)) :=
            Real.exp_le_exp.mpr (neg_le_neg (div_le_self ha_nonneg hr_ge1))
          rw [abs_of_nonneg (by linarith)]
          have hfact : Real.exp (-(a / rEta c η)) - Real.exp (-a) =
              Real.exp (-(a / rEta c η)) * (1 - Real.exp (-(a * (1 - 1 / rEta c η)))) := by
            rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
          rw [hfact]
          have h1m : 1 - Real.exp (-(a * (1 - 1 / rEta c η))) ≤ a * (rEta c η - 1) := by
            have ht_nonneg : 0 ≤ a * (1 - 1 / rEta c η) := by
              have : 1 / rEta c η ≤ 1 := div_le_one_of_le₀ hr_ge1 hr_pos.le
              exact mul_nonneg ha_nonneg (by linarith)
            have hexp_ge : 1 - a * (1 - 1 / rEta c η) ≤ Real.exp (-(a * (1 - 1 / rEta c η))) := by
              linarith [Real.add_one_le_exp (-(a * (1 - 1 / rEta c η)))]
            have hfrac : 1 - 1 / rEta c η ≤ rEta c η - 1 := by
              rw [show 1 - 1 / rEta c η = (rEta c η - 1) / rEta c η by field_simp [hr_pos.ne']]
              exact div_le_self (by linarith) hr_ge1
            nlinarith
          have ha_exp : a * Real.exp (-(a / rEta c η)) ≤ 4 * Real.exp (-α16 * (normNat w : ℝ)) := by
            have h1 : Real.exp (-(a / rEta c η)) ≤ Real.exp (-(a / 2)) :=
              Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_left ha_nonneg hr_pos hr_le2))
            have h2 : a / 4 ≤ Real.exp (a / 4) := by linarith [Real.add_one_le_exp (a / 4)]
            have h3 : a * Real.exp (-(a / 4)) ≤ 4 := by
              rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
              linarith
            have h4 : Real.exp (-(a / 2)) = Real.exp (-(a / 4)) * Real.exp (-α16 * (normNat w : ℝ)) := by
              rw [← Real.exp_add]; congr 1; simp only [α16, a]; ring
            calc a * Real.exp (-(a / rEta c η))
                ≤ a * Real.exp (-(a / 2)) := mul_le_mul_of_nonneg_left h1 ha_nonneg
              _ = (a * Real.exp (-(a / 4))) * Real.exp (-α16 * (normNat w : ℝ)) := by rw [h4]; ring
              _ ≤ 4 * Real.exp (-α16 * (normNat w : ℝ)) :=
                  mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
          calc Real.exp (-(a / rEta c η)) * (1 - Real.exp (-(a * (1 - 1 / rEta c η))))
              ≤ Real.exp (-(a / rEta c η)) * (a * (rEta c η - 1)) :=
                mul_le_mul_of_nonneg_left h1m (Real.exp_pos _).le
            _ = (a * Real.exp (-(a / rEta c η))) * (rEta c η - 1) := by ring
            _ ≤ (4 * Real.exp (-α16 * (normNat w : ℝ))) * (rEta c η - 1) :=
                mul_le_mul_of_nonneg_right ha_exp (by linarith)
            _ = 4 * (rEta c η - 1) * Real.exp (-α16 * (normNat w : ℝ)) := by ring
        calc (‖toComplex c‖ / 2) * ‖E₁ - E₀‖
            ≤ (‖toComplex c‖ / 2) * (4 * (rEta c η - 1) * Real.exp (-α16 * (normNat w : ℝ))) :=
              mul_le_mul_of_nonneg_left hE_diff (by positivity)
          _ = (‖toComplex c‖ / 2) * (rEta c η - 1) * 4 * Real.exp (-α16 * (normNat w : ℝ)) := by ring
      -- Term 3: ‖A₀ * E₀ * (P₁ - P₀)‖
      have ht3 : ‖A₀ * E₀ * (P₁ - P₀)‖ ≤
          (‖toComplex c‖ / 2) * (rEta c η - 1) *
            ((8 * Real.sqrt (normNat c) / Real.sqrt 3) * (16 / (Real.pi * (normNat c : ℝ) * η))) *
            Real.exp (-α16 * (normNat w : ℝ)) := by
        rw [norm_mul, norm_mul, hE₀_norm]
        have hA₀ : ‖A₀‖ = ‖toComplex c‖ / 2 := by
          rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        rw [hA₀]
        have hP_diff : ‖P₁ - P₀‖ ≤
            (Real.pi * Real.sqrt (normNat c) / Real.sqrt 3) * (rEta c η - 1) * (normNat w : ℝ) := by
          simp only [P₁, P₀, eAdd]
          have heq1 : 4 * (Real.pi : ℂ) * Complex.I *
              (((-(toComplex c * (toComplex w) ^ 2 / ((4 * rEta c η : ℝ) : ℂ))).im : ℝ) : ℂ) / (Real.sqrt 3 : ℂ) =
              ((4 * Real.pi * (-(toComplex c * (toComplex w) ^ 2 / ((4 * rEta c η : ℝ) : ℂ))).im / Real.sqrt 3 : ℝ) : ℂ) * Complex.I := by
            push_cast; ring
          have heq0 : 4 * (Real.pi : ℂ) * Complex.I *
              (((-(toComplex c * (toComplex w) ^ 2 / 4)).im : ℝ) : ℂ) / (Real.sqrt 3 : ℂ) =
              ((4 * Real.pi * (-(toComplex c * (toComplex w) ^ 2 / 4)).im / Real.sqrt 3 : ℝ) : ℂ) * Complex.I := by
            push_cast; ring
          rw [heq1, heq0]
          refine (norm_cexp_mul_I_sub_le _ _).trans ?_
          have him1 : (-(toComplex c * (toComplex w) ^ 2 / ((4 * rEta c η : ℝ) : ℂ))).im =
              -(toComplex c * (toComplex w) ^ 2).im / (4 * rEta c η) := by
            rw [Complex.neg_im, Complex.div_ofReal_im]; ring
          have him0 : (-(toComplex c * (toComplex w) ^ 2 / 4)).im =
              -(toComplex c * (toComplex w) ^ 2).im / 4 := by
            rw [show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num, Complex.neg_im, Complex.div_ofReal_im]; ring
          rw [him1, him0]
          have hsub : 4 * Real.pi * (-(toComplex c * (toComplex w) ^ 2).im / (4 * rEta c η)) / Real.sqrt 3 -
              4 * Real.pi * (-(toComplex c * (toComplex w) ^ 2).im / 4) / Real.sqrt 3 =
              (Real.pi / Real.sqrt 3) * (1 - 1 / rEta c η) * (toComplex c * (toComplex w) ^ 2).im := by
            field_simp [hsqrt3_pos.ne', hr_pos.ne']; ring
          rw [hsub, abs_mul, abs_mul, abs_of_nonneg (by positivity),
            abs_of_nonneg (by have : 1 / rEta c η ≤ 1 := div_le_one_of_le₀ hr_ge1 hr_pos.le; linarith)]
          have him_le : |(toComplex c * (toComplex w) ^ 2).im| ≤ Real.sqrt (normNat c) * (normNat w : ℝ) := by
            calc |(toComplex c * (toComplex w) ^ 2).im|
                ≤ ‖toComplex c * (toComplex w) ^ 2‖ := Complex.abs_im_le_norm _
              _ = ‖toComplex c‖ * ‖toComplex w‖ ^ 2 := by rw [norm_mul, norm_pow]
              _ = Real.sqrt (normNat c) * (normNat w : ℝ) := by rw [hnorm_c, hnw]
          have hfrac : 1 - 1 / rEta c η ≤ rEta c η - 1 := by
            rw [show 1 - 1 / rEta c η = (rEta c η - 1) / rEta c η by field_simp [hr_pos.ne']]
            exact div_le_self (by linarith) hr_ge1
          calc (Real.pi / Real.sqrt 3) * (1 - 1 / rEta c η) * |(toComplex c * (toComplex w) ^ 2).im|
              ≤ (Real.pi / Real.sqrt 3) * (rEta c η - 1) * (Real.sqrt (normNat c) * (normNat w : ℝ)) := by
                refine mul_le_mul (mul_le_mul_of_nonneg_left hfrac (by positivity)) him_le (abs_nonneg _) (by positivity)
            _ = (Real.pi * Real.sqrt (normNat c) / Real.sqrt 3) * (rEta c η - 1) * (normNat w : ℝ) := by ring
        -- Bound N(w) * exp(-a) ≤ (16 / (π N(c) η)) * exp(-α16 N(w)):
        have hnw_exp : (normNat w : ℝ) * Real.exp (-a) ≤
            (16 / (Real.pi * (normNat c : ℝ) * η)) * Real.exp (-α16 * (normNat w : ℝ)) := by
          have hsplit : Real.exp (-a) = Real.exp (-(3 * α16 * (normNat w : ℝ))) * Real.exp (-α16 * (normNat w : ℝ)) := by
            rw [← Real.exp_add]; congr 1; simp only [α16, a]; ring
          rw [hsplit, ← mul_assoc]
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          have h1 : α16 * (normNat w : ℝ) ≤ Real.exp (α16 * (normNat w : ℝ)) := by
            linarith [Real.add_one_le_exp (α16 * (normNat w : ℝ))]
          have h2 : Real.exp (-(3 * α16 * (normNat w : ℝ))) ≤ Real.exp (-(α16 * (normNat w : ℝ))) :=
            Real.exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) (normNat w)])
          have h3 : (normNat w : ℝ) * Real.exp (-(α16 * (normNat w : ℝ))) ≤ α16⁻¹ := by
            rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
            have := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hα16_pos.le)
            rw [inv_mul_cancel_left₀ hα16_pos.ne'] at this
            exact this
          have hα_inv : α16⁻¹ = 16 / (Real.pi * (normNat c : ℝ) * η) := by
            simp only [α16]; field_simp [Real.pi_ne_zero, hnc_pos.ne', hη_pos.ne']
          rw [← hα_inv]
          exact (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)).trans h3
        calc (‖toComplex c‖ / 2) * Real.exp (-a) * ‖P₁ - P₀‖
            ≤ (‖toComplex c‖ / 2) * Real.exp (-a) *
                ((Real.pi * Real.sqrt (normNat c) / Real.sqrt 3) * (rEta c η - 1) * (normNat w : ℝ)) :=
              mul_le_mul_of_nonneg_left hP_diff (by positivity)
          _ = (‖toComplex c‖ / 2) * (rEta c η - 1) * (Real.pi * Real.sqrt (normNat c) / Real.sqrt 3) *
                ((normNat w : ℝ) * Real.exp (-a)) := by ring
          _ ≤ (‖toComplex c‖ / 2) * (rEta c η - 1) * (Real.pi * Real.sqrt (normNat c) / Real.sqrt 3) *
                ((16 / (Real.pi * (normNat c : ℝ) * η)) * Real.exp (-α16 * (normNat w : ℝ))) :=
              mul_le_mul_of_nonneg_left hnw_exp (by positivity)
          _ ≤ (‖toComplex c‖ / 2) * (rEta c η - 1) *
                ((8 * Real.sqrt (normNat c) / Real.sqrt 3) * (16 / (Real.pi * (normNat c : ℝ) * η))) *
                Real.exp (-α16 * (normNat w : ℝ)) := by
              have hpi_le : Real.pi ≤ 8 := by linarith [Real.pi_lt_four]
              have hle : Real.pi * Real.sqrt (normNat c) / Real.sqrt 3 ≤
                  8 * Real.sqrt (normNat c) / Real.sqrt 3 :=
                div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hpi_le hsqrtc_pos.le) hsqrt3_pos.le
              have := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ (‖toComplex c‖ / 2) * (rEta c η - 1))
              have := mul_le_mul_of_nonneg_right this
                (by positivity : 0 ≤ (16 / (Real.pi * (normNat c : ℝ) * η)) * Real.exp (-α16 * (normNat w : ℝ)))
              linarith
      calc ‖(A₁ - A₀) * E₁ * P₁ + A₀ * (E₁ - E₀) * P₁ + A₀ * E₀ * (P₁ - P₀)‖
          ≤ ‖(A₁ - A₀) * E₁ * P₁ + A₀ * (E₁ - E₀) * P₁‖ + ‖A₀ * E₀ * (P₁ - P₀)‖ := norm_add_le _ _
        _ ≤ ‖(A₁ - A₀) * E₁ * P₁‖ + ‖A₀ * (E₁ - E₀) * P₁‖ + ‖A₀ * E₀ * (P₁ - P₀)‖ :=
            add_le_add (norm_add_le _ _) le_rfl
        _ ≤ _ := by linarith [ht1, ht2, ht3]
    -- Sum hpt over w : EisensteinInt and multiply by ‖(η : ℂ)‖ = η!
    have hη_le1 : η ≤ 1 ∨ 1 < η := le_or_gt η 1
    -- Even better: for η ≤ 1, 1 + 4 + B/η ≤ (1 + 4 + B)/η, and for all η with 3 N(c) η² / 16 ≤ 1,
    -- η * (r_η - 1) * (5 + B/η) = (3 N(c) / 16) * η² * (5 η + B) ≤ ...!
    -- Wait: let's check η * (r_η - 1) * (5 + B/η) when η ≤ 1!
    -- Since r_η - 1 = (3 N(c) / 16) * η²:
    -- η * (r_η - 1) * (5 + B / η) = (3 N(c) / 16) * η * (5 * η² + B * η) ≤ (3 N(c) / 16) * η * (5 + B) * η!
    -- Actually even simpler: (r_η - 1) = (3 N(c) / 16) * η², so
    -- η * (r_η - 1) * (5 + B / η) = (3 N(c) / 16) * η * (5 * η + B) * η (only need η ≤ 1!).
    have hsum_dom := (summable_exp_neg_normNat hα16_pos).mul_left
      ((‖toComplex c‖ / 2) * (rEta c η - 1) *
        (1 + 4 + (8 * Real.sqrt (normNat c) / Real.sqrt 3) * (16 / (Real.pi * (normNat c : ℝ) * η))))
    have hnorm_sum : ‖∑' w : EisensteinInt, (eisensteinFourier (gaussQuadFn c η) (toComplex w) - mainTerm η w)‖ ≤
        (‖toComplex c‖ / 2) * (rEta c η - 1) *
          (1 + 4 + (8 * Real.sqrt (normNat c) / Real.sqrt 3) * (16 / (Real.pi * (normNat c : ℝ) * η))) *
          ∑' w : EisensteinInt, Real.exp (-α16 * (normNat w : ℝ)) := by
      calc ‖∑' w : EisensteinInt, (eisensteinFourier (gaussQuadFn c η) (toComplex w) - mainTerm η w)‖
          ≤ ∑' w : EisensteinInt, ‖eisensteinFourier (gaussQuadFn c η) (toComplex w) - mainTerm η w‖ :=
            norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hpt hsum_dom)
        _ ≤ ∑' w : EisensteinInt,
              (‖toComplex c‖ / 2) * (rEta c η - 1) *
                (1 + 4 + (8 * Real.sqrt (normNat c) / Real.sqrt 3) * (16 / (Real.pi * (normNat c : ℝ) * η))) *
                Real.exp (-α16 * (normNat w : ℝ)) :=
            Summable.tsum_le_tsum hpt
              (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hpt hsum_dom) hsum_dom
        _ = _ := tsum_mul_left
    -- Relate ∑' w, exp(-α16 N(w)) to ‖∑' w, realGauss (η N(c) / 16) (0 + 1 * w)‖!
    have hmass_eq : ‖((η * (normNat c : ℝ) / 16 : ℝ) : ℂ) *
        ∑' w : EisensteinInt, realGauss (η * (normNat c : ℝ) / 16) (toComplex (0 + 1 * w))‖ =
        (η * (normNat c : ℝ) / 16) * ∑' w : EisensteinInt, Real.exp (-α16 * (normNat w : ℝ)) := by
      have hrew : (fun w : EisensteinInt => realGauss (η * (normNat c : ℝ) / 16) (toComplex (0 + 1 * w))) =
          fun w : EisensteinInt => ((Real.exp (-α16 * (normNat w : ℝ)) : ℝ) : ℂ) := by
        ext w
        simp only [zero_add, one_mul, realGauss, ← Complex.normSq_eq_norm_sq, normSq_toComplex,
          Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_mul]
        congr 1; simp only [α16]; push_cast; ring
      rw [hrew, ← Complex.ofReal_tsum, ← Complex.ofReal_mul, Complex.norm_real,
        Real.norm_of_nonneg (mul_nonneg (by positivity) (tsum_nonneg fun _ => (Real.exp_pos _).le))]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hη_pos.le, hmass_eq]
    have hcoeff_le : η * ((‖toComplex c‖ / 2) * (rEta c η - 1) *
        (1 + 4 + (8 * Real.sqrt (normNat c) / Real.sqrt 3) * (16 / (Real.pi * (normNat c : ℝ) * η)))) ≤
        C_err * η * (η * (normNat c : ℝ) / 16) := by
      rw [hr_sub]
      simp only [C_err]
      have hB : (8 * Real.sqrt (normNat c) / Real.sqrt 3) * (16 / (Real.pi * (normNat c : ℝ) * η)) =
          ((8 * Real.sqrt (normNat c) / Real.sqrt 3) * (16 / (Real.pi * (normNat c : ℝ)))) / η := by
        ring
      rw [hB]
      have h5 : 1 + 4 + ((8 * Real.sqrt (normNat c) / Real.sqrt 3) * (16 / (Real.pi * (normNat c : ℝ)))) / η ≤
          (1 + 4 + (8 * Real.sqrt (normNat c) / Real.sqrt 3) * (16 / (Real.pi * (normNat c : ℝ)))) / η := by
        rw [add_div]
        have hle5 : (1 + 4 : ℝ) ≤ (1 + 4) / η :=
          (le_div_iff₀ hη_pos).mpr (by linarith)
        linarith
      have hmul_eq : η * ((‖toComplex c‖ / 2) * (3 * (normNat c : ℝ) * η ^ 2 / 16) *
          ((1 + 4 + (8 * Real.sqrt (normNat c) / Real.sqrt 3) * (16 / (Real.pi * (normNat c : ℝ)))) / η)) =
          (‖toComplex c‖ / 2) * (3 * (normNat c : ℝ) / 16) * (16 / (normNat c : ℝ)) *
            (1 + 4 + (8 * Real.sqrt (normNat c) / Real.sqrt 3) * (16 / (Real.pi * (normNat c : ℝ)))) *
            η * (η * (normNat c : ℝ) / 16) := by
        field_simp [hη_pos.ne', hnc_pos.ne']
      rw [← hmul_eq]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left h5 (by positivity)) hη_pos.le
    calc η * ‖∑' w : EisensteinInt, (eisensteinFourier (gaussQuadFn c η) (toComplex w) - mainTerm η w)‖
        ≤ η * ((‖toComplex c‖ / 2) * (rEta c η - 1) *
            (1 + 4 + (8 * Real.sqrt (normNat c) / Real.sqrt 3) * (16 / (Real.pi * (normNat c : ℝ) * η))) *
            ∑' w : EisensteinInt, Real.exp (-α16 * (normNat w : ℝ))) :=
          mul_le_mul_of_nonneg_left hnorm_sum hη_pos.le
      _ = (η * ((‖toComplex c‖ / 2) * (rEta c η - 1) *
            (1 + 4 + (8 * Real.sqrt (normNat c) / Real.sqrt 3) * (16 / (Real.pi * (normNat c : ℝ) * η))))) *
            ∑' w : EisensteinInt, Real.exp (-α16 * (normNat w : ℝ)) := by ring
      _ ≤ (C_err * η * (η * (normNat c : ℝ) / 16)) *
            ∑' w : EisensteinInt, Real.exp (-α16 * (normNat w : ℝ)) :=
          mul_le_mul_of_nonneg_right hcoeff_le (tsum_nonneg fun _ => (Real.exp_pos _).le)
      _ = C_err * η * ((η * (normNat c : ℝ) / 16) *
            ∑' w : EisensteinInt, Real.exp (-α16 * (normNat w : ℝ))) := by ring
  -- Step 4: Combine via poisson_eisenstein and tendsto_nhds_unique!
  have hpois_eq : ∀ η : ℝ, 0 < η →
      (η : ℂ) * ∑' z : EisensteinInt, gaussQuadFn c η (toComplex z) =
        (η : ℂ) * ∑' w : EisensteinInt, mainTerm η w +
        (η : ℂ) * ∑' w : EisensteinInt,
          (eisensteinFourier (gaussQuadFn c η) (toComplex w) - mainTerm η w) := by
    intro η hη
    have hadm := poissonAdmissible_gaussQuad hc hη
    rw [hadm.tsum_eq, ← mul_add]
    congr 1
    have hsum1 : Summable (fun w : EisensteinInt => eisensteinFourier (gaussQuadFn c η) (toComplex w)) := by
      simp_rw [eisensteinFourier_gaussQuad hc hη]
      have hrp := rEta_pos c η
      refine Summable.of_norm_bounded
        ((summable_exp_neg_normNat (by positivity : 0 < Real.pi * η * (normNat c : ℝ) / (4 * rEta c η))).mul_left
          ‖((‖toComplex c‖ / (2 * Real.sqrt (rEta c η)) : ℝ) : ℂ)‖) fun w => ?_
      rw [norm_mul, norm_mul, norm_eAdd, mul_one, Complex.norm_exp, neg_re, ofReal_re,
        ← Complex.normSq_eq_norm_sq, normSq_toComplex]
      have : -(Real.pi * η * (normNat c : ℝ) * (normNat w : ℝ) / (4 * rEta c η)) =
          -(Real.pi * η * (normNat c : ℝ) / (4 * rEta c η)) * (normNat w : ℝ) := by ring
      rw [this]
    have hsum2 : Summable (fun w : EisensteinInt => mainTerm η w) := by
      refine Summable.of_norm_bounded
        ((summable_exp_neg_normNat (by positivity : 0 < Real.pi * η * (normNat c : ℝ) / 4)).mul_left
          ‖((‖toComplex c‖ / 2 : ℝ) : ℂ)‖) fun w => ?_
      simp only [mainTerm, norm_mul, norm_eAdd, mul_one, Complex.norm_exp, neg_re, ofReal_re]
      have : -(Real.pi * η * (normNat c : ℝ) * (normNat w : ℝ) / 4) =
          -(Real.pi * η * (normNat c : ℝ) / 4) * (normNat w : ℝ) := by ring
      rw [this]
    rw [← hsum2.tsum_add (hsum1.sub hsum2)]
    refine tsum_congr fun w => by ring
  have htend_rhs : Tendsto (fun η : ℝ => (η : ℂ) * ∑' z : EisensteinInt, gaussQuadFn c η (toComplex z))
      (𝓝[>] 0) (𝓝 (C₀ * gammaQuadFormula c)) := by
    have hadd := htend_main.add htend_err
    rw [add_zero] at hadd
    exact hadd.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun η hη => (hpois_eq η hη).symm)
  have huniq : C₀ * GammaQuad c = C₀ * gammaQuadFormula c :=
    tendsto_nhds_unique htend_lhs htend_rhs
  exact mul_left_cancel₀ hC₀_ne huniq

end EisensteinInt
end QuasiRiemannHypothesis
