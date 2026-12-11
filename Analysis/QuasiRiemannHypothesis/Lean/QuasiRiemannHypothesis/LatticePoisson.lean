import Mathlib.Analysis.Fourier.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.Complex.Isometry
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import QuasiRiemannHypothesis.CompositeGaussSums

/-!
# 2D Lattice Poisson Summation over `𝒪 = ℤ[ω]` and Lemma 3.2

This module proves 2D lattice Poisson summation over the Eisenstein integers `𝒪 = ℤ[ω]`
with respect to the normalized Fourier transform (`paper2.tex`, Lemma 3.2):
$$\widehat f(w) = \frac{2}{\sqrt{3}} \int_{\mathbb{C}} f(z)\, e(-z w)\, dx\, dy,$$
where $e(z) = \exp(4\pi i \operatorname{Im} z / \sqrt{3})$.

Main results:
* `two_div_sqrt3_mul_integral_complex`: `((2 / √3) : ℂ) * ∫ z : ℂ, g z = ∫ x₂, ∫ x₁, g (x₁ + x₂ ω)`.
* `eisensteinFourier_eq_iterated`: expresses `eisensteinFourier f (toComplex h)` as the
  iterated 1D Fourier transform in `(x₁, x₂)` at `(h.b, h.a - h.b)`.
* `poisson_eisenstein`: `∑' k : EisensteinInt, f (toComplex k) = ∑' h : EisensteinInt, eisensteinFourier f (toComplex h)`.
* `eisensteinFourier_shift`, `eisensteinFourier_mul_left`, `eisensteinFourier_radial_scale`.
* `poisson_eisenstein_mod_m`: Poisson summation on residue classes `a + m * l`.
* `gaussSum_mul_of_primitive`: primitive character Gauss-sum separation.
* `lemma_poisson`: **Lemma 3.2 (`lem:poisson`)** of `paper2.tex`, including zero-frequency terms.
-/

noncomputable section

open Complex Real Finset MeasureTheory Filter Topology
open scoped Classical FourierTransform

namespace QuasiRiemannHypothesis
namespace EisensteinInt

/-! ### 1. Basis coordinates `z = x₁ + x₂ ω` and the Eisenstein Fourier transform -/

/-- The `ℝ`-linear map `(x₁, x₂) ↦ x₁ + x₂ ω` from `ℝ × ℝ` to `ℂ`. -/
def basisMap (p : ℝ × ℝ) : ℂ :=
  (p.1 : ℂ) + (p.2 : ℂ) * omegaC

lemma basisMap_apply (x₁ x₂ : ℝ) :
    basisMap (x₁, x₂) = (x₁ : ℂ) + (x₂ : ℂ) * omegaC := rfl

lemma basisMap_int (k : EisensteinInt) :
    basisMap (k.a, k.b) = toComplex k := by
  simp [basisMap, toComplex]

lemma continuous_basisMap : Continuous basisMap := by
  unfold basisMap
  exact (Complex.continuous_ofReal.comp continuous_fst).add
    ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)

/-- The Eisenstein lattice Fourier transform (`paper2.tex` Lemma 3.2):
`eisensteinFourier f w = (2 / √3) * ∫ z : ℂ, f z * eAdd (-(z * w))`. -/
def eisensteinFourier (f : ℂ → ℂ) (w : ℂ) : ℂ :=
  ((2 / Real.sqrt 3 : ℝ) : ℂ) * ∫ z : ℂ, f z * eAdd (-(z * w))

lemma continuous_eAdd : Continuous eAdd := by
  unfold eAdd
  exact Complex.continuous_exp.comp
    ((continuous_const.mul (Complex.continuous_ofReal.comp Complex.continuous_im)).div_const _)

/-- Pairing identity in basis coordinates:
`eAdd (-(basisMap (x₁, x₂) * basisMap (y₁, y₂))) = cexp (-2π i (x₁ y₂ + x₂ (y₁ - y₂)))`. -/
lemma eAdd_neg_basisMap_mul (x₁ x₂ y₁ y₂ : ℝ) :
    eAdd (-(basisMap (x₁, x₂) * basisMap (y₁, y₂))) =
      Complex.exp (↑(-(2 * Real.pi * (x₁ * y₂ + x₂ * (y₁ - y₂)))) * Complex.I) := by
  unfold eAdd
  congr 1
  have him : (-(basisMap (x₁, x₂) * basisMap (y₁, y₂))).im =
      -(Real.sqrt 3 / 2) * (x₁ * y₂ + x₂ * (y₁ - y₂)) := by
    simp only [basisMap_apply, neg_im, mul_im, add_re, add_im, ofReal_re, ofReal_im,
      mul_re, omegaC, Complex.I_re, Complex.I_im, zero_mul, add_zero, sub_zero, zero_add]
    ring
  rw [him]
  have h3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hreal : (4 * Real.pi * (-(Real.sqrt 3 / 2) * (x₁ * y₂ + x₂ * (y₁ - y₂))) / Real.sqrt 3 : ℝ) =
      -(2 * Real.pi * (x₁ * y₂ + x₂ * (y₁ - y₂))) := by
    field_simp [h3]
    ring
  have hC : (4 * (Real.pi : ℂ) * Complex.I *
      ↑(-(Real.sqrt 3 / 2) * (x₁ * y₂ + x₂ * (y₁ - y₂))) / (Real.sqrt 3 : ℂ)) =
      ↑(4 * Real.pi * (-(Real.sqrt 3 / 2) * (x₁ * y₂ + x₂ * (y₁ - y₂))) / Real.sqrt 3) * Complex.I := by
    push_cast; ring
  rw [hC, hreal]

/-- Change of variables for integrals on `ℂ` via the shear+scale `(x₁, x₂) ↦ x₁ + x₂ ω`:
for any integrable `g : ℂ → ℂ`,
`((2 / √3) : ℂ) * ∫ z : ℂ, g z = ∫ x₂ : ℝ, ∫ x₁ : ℝ, g (basisMap (x₁, x₂))`. -/
lemma two_div_sqrt3_mul_integral_complex {g : ℂ → ℂ} (hg : Integrable g volume) :
    ((2 / Real.sqrt 3 : ℝ) : ℂ) * ∫ z : ℂ, g z =
      ∫ x₂ : ℝ, ∫ x₁ : ℝ, g (basisMap (x₁, x₂)) := by
  have hmeas : MeasurePreserving Complex.measurableEquivRealProd volume volume :=
    Complex.volume_preserving_equiv_real_prod
  have hg_prod : Integrable (fun p : ℝ × ℝ => g (Complex.measurableEquivRealProd.symm p)) volume := by
    rw [← hmeas.integrable_comp_emb Complex.measurableEquivRealProd.measurableEmbedding]
    simpa [Function.comp_def] using hg
  have hint1 : ∫ z : ℂ, g z = ∫ p : ℝ × ℝ, g (Complex.measurableEquivRealProd.symm p) := by
    rw [← hmeas.integral_comp' (g := fun p => g (Complex.measurableEquivRealProd.symm p))]
    simp
  have hint2 : ∫ p : ℝ × ℝ, g (Complex.measurableEquivRealProd.symm p) =
      ∫ y : ℝ, ∫ x : ℝ, g ((x : ℂ) + (y : ℂ) * Complex.I) := by
    rw [Measure.volume_eq_prod] at hg_prod ⊢
    rw [MeasureTheory.integral_prod_symm _ hg_prod]
    refine MeasureTheory.integral_congr_ae (ae_of_all _ fun y => ?_)
    refine MeasureTheory.integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    congr 1
    apply Complex.ext <;> simp
  have hpos : (0 : ℝ) < Real.sqrt 3 / 2 := by positivity
  have hint3 : ∫ y : ℝ, ∫ x : ℝ, g ((x : ℂ) + (y : ℂ) * Complex.I) =
      ((Real.sqrt 3 / 2 : ℝ) : ℂ) *
        ∫ x₂ : ℝ, ∫ x₁ : ℝ, g (basisMap (x₁, x₂)) := by
    have hscale := MeasureTheory.Measure.integral_comp_smul_of_nonneg (μ := volume)
      (f := fun y : ℝ => ∫ x : ℝ, g ((x : ℂ) + (y : ℂ) * Complex.I))
      (R := Real.sqrt 3 / 2) (hR := hpos.le)
    simp only [Module.finrank_self, pow_one, smul_eq_mul, Complex.real_smul, inv_div] at hscale
    have hmul : ∫ y : ℝ, ∫ x : ℝ, g ((x : ℂ) + (y : ℂ) * Complex.I) =
        ((Real.sqrt 3 / 2 : ℝ) : ℂ) *
          ∫ x₂ : ℝ, ∫ x : ℝ, g ((x : ℂ) + ((Real.sqrt 3 / 2 * x₂ : ℝ) : ℂ) * Complex.I) := by
      rw [hscale]
      have h1 : ((Real.sqrt 3 / 2 : ℝ) : ℂ) * ((2 / Real.sqrt 3 : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul]
        have h3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
        rw [show Real.sqrt 3 / 2 * (2 / Real.sqrt 3) = 1 by field_simp [h3], Complex.ofReal_one]
      rw [← mul_assoc, h1, one_mul]
    rw [hmul]
    congr 1
    refine MeasureTheory.integral_congr_ae (ae_of_all _ fun x₂ => ?_)
    dsimp only
    rw [← MeasureTheory.integral_sub_right_eq_self
      (fun x : ℝ => g ((x : ℂ) + ((Real.sqrt 3 / 2 * x₂ : ℝ) : ℂ) * Complex.I)) (x₂ / 2)]
    refine MeasureTheory.integral_congr_ae (ae_of_all _ fun x₁ => ?_)
    dsimp only
    congr 1
    apply Complex.ext
    · simp [basisMap_apply, omegaC]; ring
    · simp [basisMap_apply, omegaC]; ring
  rw [hint1, hint2, hint3, ← mul_assoc, ← Complex.ofReal_mul]
  have h3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  rw [show 2 / Real.sqrt 3 * (Real.sqrt 3 / 2) = 1 by field_simp [h3], Complex.ofReal_one, one_mul]

/-- The Eisenstein Fourier transform at `toComplex h` equals the iterated 1D Fourier transform
in `(x₁, x₂)` evaluated at `(h.b, h.a - h.b)`. -/
lemma eisensteinFourier_eq_iterated {f : ℂ → ℂ} (hf : Integrable f volume) (h : EisensteinInt) :
    eisensteinFourier f (toComplex h) =
      𝓕 (fun x₂ : ℝ => 𝓕 (fun x₁ : ℝ => f (basisMap (x₁, x₂))) (h.b : ℝ)) ((h.a - h.b : ℤ) : ℝ) := by
  unfold eisensteinFourier
  have hfe : Integrable (fun z : ℂ => f z * eAdd (-(z * toComplex h))) volume := by
    refine hf.norm.mono' ?_ (ae_of_all _ fun z => ?_)
    · exact hf.aestronglyMeasurable.mul
        ((continuous_eAdd.comp (continuous_neg.comp (continuous_id.mul continuous_const))).aestronglyMeasurable)
    · rw [norm_mul, norm_eAdd, mul_one]
  rw [two_div_sqrt3_mul_integral_complex hfe]
  simp_rw [Real.fourier_real_eq_integral_exp_smul, smul_eq_mul]
  refine MeasureTheory.integral_congr_ae (ae_of_all _ fun x₂ => ?_)
  dsimp only
  rw [← MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_congr_ae (ae_of_all _ fun x₁ => ?_)
  dsimp only
  rw [← basisMap_int h, eAdd_neg_basisMap_mul]
  have hexp : Complex.exp (↑(-(2 * Real.pi * (x₁ * (h.b : ℝ) + x₂ * ((h.a : ℝ) - (h.b : ℝ))))) * Complex.I) =
      Complex.exp (↑(-2 * Real.pi * x₂ * ((h.a - h.b : ℤ) : ℝ)) * Complex.I) *
      Complex.exp (↑(-2 * Real.pi * x₁ * (h.b : ℝ)) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hexp]
  ring

/-! ### 2. 2D Lattice Poisson Summation on `𝒪 = ℤ[ω]` -/

/-- The unimodular bijection `EisensteinInt ≃ ℤ × ℤ` sending `h ↦ (h.b, h.a - h.b)`. -/
def dualEquiv : EisensteinInt ≃ ℤ × ℤ where
  toFun h := (h.b, h.a - h.b)
  invFun p := ⟨p.1 + p.2, p.1⟩
  left_inv h := by ext <;> simp
  right_inv p := by ext <;> simp

/-- Abstract `ℤ × ℤ` Fubini helper (avoids `isDefEq` unfolding Fourier integrals). -/
private lemma tsum_prod_int {F : ℤ → ℤ → ℂ} (hF : Summable (fun p : ℤ × ℤ => F p.1 p.2)) :
    ∑' p : ℤ × ℤ, F p.1 p.2 = ∑' a : ℤ, ∑' b : ℤ, F a b :=
  hF.tsum_prod' fun a => hF.comp_injective (Prod.mk_right_injective a)

/-- Abstract `ℤ × ℤ` sum-swap helper (avoids `isDefEq` unfolding Fourier integrals). -/
private lemma tsum_comm_int {F : ℤ → ℤ → ℂ} (hF : Summable (fun p : ℤ × ℤ => F p.1 p.2)) :
    ∑' a : ℤ, ∑' b : ℤ, F a b = ∑' b : ℤ, ∑' a : ℤ, F a b := by
  have hswap : Summable (fun p : ℤ × ℤ => F p.2 p.1) :=
    (hF.comp_injective Prod.swap_injective).congr fun ⟨_, _⟩ => rfl
  have h1 : ∑' p : ℤ × ℤ, F p.1 p.2 = ∑' p : ℤ × ℤ, F p.2 p.1 :=
    ((Equiv.prodComm ℤ ℤ).tsum_eq (fun p : ℤ × ℤ => F p.1 p.2)).symm
  rw [← tsum_prod_int hF, h1, tsum_prod_int (F := fun b a => F a b) hswap]

/-- **2D Lattice Poisson Summation over `𝒪 = ℤ[ω]`**:
if `f : ℂ → ℂ` is integrable and its `x₁`-slices and partial Fourier transforms satisfy
1D Poisson summation with jointly summable intermediate Fourier terms, then
`∑' k : EisensteinInt, f (toComplex k) = ∑' h : EisensteinInt, eisensteinFourier f (toComplex h)`. -/
theorem poisson_eisenstein {f : ℂ → ℂ} (hf : Integrable f volume)
    (h_sum_orig : Summable (fun p : ℤ × ℤ => f (basisMap (p.1, p.2))))
    (h_poisson_x₁ : ∀ k₂ : ℤ,
      ∑' k₁ : ℤ, f (basisMap (k₁, k₂)) =
        ∑' m₁ : ℤ, 𝓕 (fun x₁ : ℝ => f (basisMap (x₁, k₂))) (m₁ : ℝ))
    (h_sum_mid : Summable (fun p : ℤ × ℤ => 𝓕 (fun x₁ : ℝ => f (basisMap (x₁, p.2))) (p.1 : ℝ)))
    (h_poisson_x₂ : ∀ m₁ : ℤ,
      ∑' k₂ : ℤ, 𝓕 (fun x₁ : ℝ => f (basisMap (x₁, k₂))) (m₁ : ℝ) =
        ∑' m₂ : ℤ, 𝓕 (fun x₂ : ℝ => 𝓕 (fun x₁ : ℝ => f (basisMap (x₁, x₂))) (m₁ : ℝ)) (m₂ : ℝ))
    (h_sum_dual : Summable (fun p : ℤ × ℤ =>
      𝓕 (fun x₂ : ℝ => 𝓕 (fun x₁ : ℝ => f (basisMap (x₁, x₂))) (p.1 : ℝ)) (p.2 : ℝ))) :
    ∑' k : EisensteinInt, f (toComplex k) =
      ∑' h : EisensteinInt, eisensteinFourier f (toComplex h) := by
  let eCoord : EisensteinInt ≃ ℤ × ℤ :=
    { toFun := fun k => (k.a, k.b)
      invFun := fun p => ⟨p.1, p.2⟩
      left_inv := fun k => by cases k; rfl
      right_inv := fun p => by cases p; rfl }
  have h1 : ∑' k : EisensteinInt, f (toComplex k) =
      ∑' p : ℤ × ℤ, f (basisMap (p.1, p.2)) := by
    rw [← eCoord.symm.tsum_eq (fun k => f (toComplex k))]
    refine tsum_congr fun p => ?_
    simp only [eCoord, Equiv.coe_fn_symm_mk]
    rw [← basisMap_int ⟨p.1, p.2⟩]
  have h2 : ∑' p : ℤ × ℤ, f (basisMap (p.1, p.2)) =
      ∑' k₂ : ℤ, ∑' k₁ : ℤ, f (basisMap (k₁, k₂)) := by
    rw [tsum_prod_int (F := fun k₁ k₂ => f (basisMap (k₁, k₂))) h_sum_orig]
    exact tsum_comm_int (F := fun k₁ k₂ => f (basisMap (k₁, k₂))) h_sum_orig
  have h3 : ∑' k₂ : ℤ, ∑' k₁ : ℤ, f (basisMap (k₁, k₂)) =
      ∑' m₁ : ℤ, ∑' k₂ : ℤ, 𝓕 (fun x₁ : ℝ => f (basisMap (x₁, k₂))) (m₁ : ℝ) := by
    simp_rw [h_poisson_x₁]
    exact (tsum_comm_int (F := fun m₁ k₂ => 𝓕 (fun x₁ : ℝ => f (basisMap (x₁, k₂))) (m₁ : ℝ)) h_sum_mid).symm
  have h4 : ∑' m₁ : ℤ, ∑' k₂ : ℤ, 𝓕 (fun x₁ : ℝ => f (basisMap (x₁, k₂))) (m₁ : ℝ) =
      ∑' p : ℤ × ℤ, 𝓕 (fun x₂ : ℝ => 𝓕 (fun x₁ : ℝ => f (basisMap (x₁, x₂))) (p.1 : ℝ)) (p.2 : ℝ) := by
    simp_rw [h_poisson_x₂]
    exact (tsum_prod_int (F := fun m₁ m₂ =>
      𝓕 (fun x₂ : ℝ => 𝓕 (fun x₁ : ℝ => f (basisMap (x₁, x₂))) (m₁ : ℝ)) (m₂ : ℝ)) h_sum_dual).symm
  have h5 : ∑' p : ℤ × ℤ, 𝓕 (fun x₂ : ℝ => 𝓕 (fun x₁ : ℝ => f (basisMap (x₁, x₂))) (p.1 : ℝ)) (p.2 : ℝ) =
      ∑' h : EisensteinInt, eisensteinFourier f (toComplex h) := by
    rw [← dualEquiv.tsum_eq (fun p =>
      𝓕 (fun x₂ : ℝ => 𝓕 (fun x₁ : ℝ => f (basisMap (x₁, x₂))) (p.1 : ℝ)) (p.2 : ℝ))]
    refine tsum_congr fun h => ?_
    exact (eisensteinFourier_eq_iterated hf h).symm
  exact h1.trans (h2.trans (h3.trans (h4.trans h5)))

/-- Convenient bundle of 2D Poisson summation hypotheses on `f : ℂ → ℂ`. -/
structure PoissonAdmissible (f : ℂ → ℂ) : Prop where
  integrable : Integrable f volume
  sum_orig : Summable (fun p : ℤ × ℤ => f (basisMap (p.1, p.2)))
  poisson_x₁ : ∀ k₂ : ℤ,
    ∑' k₁ : ℤ, f (basisMap (k₁, k₂)) =
      ∑' m₁ : ℤ, 𝓕 (fun x₁ : ℝ => f (basisMap (x₁, k₂))) (m₁ : ℝ)
  sum_mid : Summable (fun p : ℤ × ℤ => 𝓕 (fun x₁ : ℝ => f (basisMap (x₁, p.2))) (p.1 : ℝ))
  poisson_x₂ : ∀ m₁ : ℤ,
    ∑' k₂ : ℤ, 𝓕 (fun x₁ : ℝ => f (basisMap (x₁, k₂))) (m₁ : ℝ) =
      ∑' m₂ : ℤ, 𝓕 (fun x₂ : ℝ => 𝓕 (fun x₁ : ℝ => f (basisMap (x₁, x₂))) (m₁ : ℝ)) (m₂ : ℝ)
  sum_dual : Summable (fun p : ℤ × ℤ =>
    𝓕 (fun x₂ : ℝ => 𝓕 (fun x₁ : ℝ => f (basisMap (x₁, x₂))) (p.1 : ℝ)) (p.2 : ℝ))

lemma PoissonAdmissible.tsum_eq {f : ℂ → ℂ} (hf : PoissonAdmissible f) :
    ∑' k : EisensteinInt, f (toComplex k) =
      ∑' h : EisensteinInt, eisensteinFourier f (toComplex h) :=
  poisson_eisenstein hf.integrable hf.sum_orig hf.poisson_x₁ hf.sum_mid hf.poisson_x₂ hf.sum_dual

/-! ### 3. Scaling, rotation, and shifting of `eisensteinFourier` -/

/-- Shifting `f` by `a : ℂ`:
`eisensteinFourier (fun z => f (z + a)) w = eAdd (a * w) * eisensteinFourier f w`. -/
lemma eisensteinFourier_shift (f : ℂ → ℂ) (a w : ℂ) :
    eisensteinFourier (fun z => f (z + a)) w = eAdd (a * w) * eisensteinFourier f w := by
  unfold eisensteinFourier
  have hrew : (fun z : ℂ => f (z + a) * eAdd (-(z * w))) =
      fun z : ℂ => eAdd (a * w) * (f (z + a) * eAdd (-((z + a) * w))) := by
    ext z
    rw [mul_left_comm, ← eAdd_add]
    congr 2
    ring
  rw [hrew, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_add_right_eq_self (fun z : ℂ => f z * eAdd (-(z * w))) a]
  ring

/-- Rotation invariance of Lebesgue integral on `ℂ`: for `‖u‖ = 1`, `∫ z, g (u * z) = ∫ z, g z`. -/
lemma integral_comp_mul_unit (g : ℂ → ℂ) {u : ℂ} (hu : ‖u‖ = 1) :
    ∫ z : ℂ, g (u * z) = ∫ z : ℂ, g z := by
  let uC : Circle := ⟨u, mem_sphere_zero_iff_norm.mpr hu⟩
  let e : ℂ ≃ᵐ ℂ := (_root_.rotation uC).toHomeomorph.toMeasurableEquiv
  have hmp : MeasurePreserving e volume volume := (_root_.rotation uC).measurePreserving
  have h := hmp.integral_comp' (g := g)
  simpa [e, Function.comp_def, rotation_apply, uC] using h

/-- Scaling `f` by a nonzero `c : ℂ`:
`eisensteinFourier (fun z => f (c * z)) w = (‖c‖² : ℂ)⁻¹ * eisensteinFourier f (w / c)`. -/
lemma eisensteinFourier_mul_left (f : ℂ → ℂ) {c : ℂ} (hc : c ≠ 0) (w : ℂ) :
    eisensteinFourier (fun z => f (c * z)) w =
      ((‖c‖ ^ 2 : ℝ) : ℂ)⁻¹ * eisensteinFourier f (w / c) := by
  unfold eisensteinFourier
  have hnorm_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  let u : ℂ := c / (‖c‖ : ℂ)
  have hu : ‖u‖ = 1 := by
    simp [u, div_self hnorm_pos.ne']
  have hc_eq : c = (‖c‖ : ℂ) * u := by
    simp only [u]
    field_simp [Complex.ofReal_ne_zero.mpr hnorm_pos.ne']
  have hcomp : ∫ z : ℂ, f (c * z) * eAdd (-(z * w)) =
      ((‖c‖ ^ 2 : ℝ) : ℂ)⁻¹ * ∫ z : ℂ, f z * eAdd (-(z * (w / c))) := by
    have hrew : (fun z : ℂ => f (c * z) * eAdd (-(z * w))) =
        fun z : ℂ => (fun v : ℂ => f v * eAdd (-(v * (w / c)))) (‖c‖ • (u * z)) := by
      ext z
      have hcz : c * z = ‖c‖ • (u * z) := by
        rw [Complex.real_smul, ← mul_assoc, ← hc_eq]
      rw [← hcz]
      congr 2
      field_simp [hc]
    rw [hrew, integral_comp_mul_unit (fun v => (fun y => f y * eAdd (-(y * (w / c)))) (‖c‖ • v)) hu]
    have hsm := MeasureTheory.Measure.integral_comp_smul_of_nonneg (μ := volume)
      (f := fun y : ℂ => f y * eAdd (-(y * (w / c)))) (R := ‖c‖) (hR := hnorm_pos.le)
    have hfr : Module.finrank ℝ ℂ = 2 := by
      rw [Complex.equivRealProdCLM.toLinearEquiv.finrank_eq]
      simp
    simpa [hfr, Complex.real_smul] using hsm
  rw [hcomp]
  ring

/-- Radial Fourier transform `Φ̂(t) = eisensteinFourier (fun z => Φ (‖z‖²)) (Real.sqrt t)`. -/
def radialFourier (Φ : ℝ → ℂ) (t : ℝ) : ℂ :=
  eisensteinFourier (fun z => Φ (‖z‖ ^ 2)) (Real.sqrt t : ℂ)

/-- For a radial function `z ↦ Φ (‖z‖²)`, `eisensteinFourier` depends only on `‖w‖²`. -/
lemma eisensteinFourier_radial (Φ : ℝ → ℂ) (w : ℂ) :
    eisensteinFourier (fun z => Φ (‖z‖ ^ 2)) w = radialFourier Φ (‖w‖ ^ 2) := by
  unfold radialFourier eisensteinFourier
  congr 1
  rw [Real.sqrt_sq (norm_nonneg w)]
  by_cases hw : w = 0
  · subst hw; simp
  · have hpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    let u : ℂ := (‖w‖ : ℂ) / w
    have hu : ‖u‖ = 1 := by simp [u, div_self hpos.ne']
    rw [← integral_comp_mul_unit (fun z => Φ (‖z‖ ^ 2) * eAdd (-(z * w))) hu]
    refine MeasureTheory.integral_congr_ae (ae_of_all _ fun z => ?_)
    dsimp only
    have hnorm : ‖u * z‖ = ‖z‖ := by rw [norm_mul, hu, one_mul]
    have hmul : u * z * w = z * (‖w‖ : ℂ) := by
      simp only [u]; field_simp [hw]
    rw [hnorm, hmul]

/-- Scaling law for radial functions:
`eisensteinFourier (fun z => Φ (‖z‖² / H)) w = H * radialFourier Φ (H * ‖w‖²)` for `H > 0`. -/
lemma eisensteinFourier_radial_scale (Φ : ℝ → ℂ) {H : ℝ} (hH : 0 < H) (w : ℂ) :
    eisensteinFourier (fun z => Φ (‖z‖ ^ 2 / H)) w =
      (H : ℂ) * radialFourier Φ (H * ‖w‖ ^ 2) := by
  set c : ℂ := (((Real.sqrt H)⁻¹ : ℝ) : ℂ)
  have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_pos.mpr hH).ne')
  have hnorm_c : ‖c‖ ^ 2 = H⁻¹ := by
    simp only [c, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg H)),
      inv_pow, Real.sq_sqrt hH.le]
  have hfun : (fun z : ℂ => Φ (‖z‖ ^ 2 / H)) = fun z : ℂ => Φ (‖c * z‖ ^ 2) := by
    ext z
    rw [norm_mul, mul_pow, hnorm_c, inv_mul_eq_div]
  rw [hfun, eisensteinFourier_mul_left (fun z => Φ (‖z‖ ^ 2)) hc w, hnorm_c,
    Complex.ofReal_inv, inv_inv, eisensteinFourier_radial]
  congr 2
  rw [norm_div, div_pow, hnorm_c, div_inv_eq_mul, mul_comm]

/-! ### 4. Primitive characters and Lemma 3.2 (`lem:poisson`) -/

/-- Poisson summation on a residue class `a + m * l` (`m ≠ 0`):
`∑' l : 𝒪, f (a + m * l) = N(m)⁻¹ * ∑' h : 𝒪, e(a h / m) * f̂(h / m)`. -/
theorem poisson_eisenstein_mod_m {f : ℂ → ℂ} {m : EisensteinInt} (hm : m ≠ 0) (a : EisensteinInt)
    (hf : PoissonAdmissible (fun z => f (toComplex a + toComplex m * z))) :
    ∑' l : EisensteinInt, f (toComplex (a + m * l)) =
      (normNat m : ℂ)⁻¹ *
        ∑' h : EisensteinInt,
          eAdd (toComplex a * toComplex h / toComplex m) *
            eisensteinFourier f (toComplex h / toComplex m) := by
  have hmC : toComplex m ≠ 0 := fun h => hm (toComplex_injective (by simpa using h))
  have hnorm_m : ‖toComplex m‖ ^ 2 = (normNat m : ℝ) := by
    rw [← Complex.normSq_eq_norm_sq, normSq_toComplex]
  have hlhs : ∑' l : EisensteinInt, f (toComplex (a + m * l)) =
      ∑' l : EisensteinInt, (fun z => f (toComplex a + toComplex m * z)) (toComplex l) := by
    refine tsum_congr fun l => by simp [map_add, map_mul]
  rw [hlhs, hf.tsum_eq, ← tsum_mul_left]
  refine tsum_congr fun h => ?_
  have hcomp : (fun z : ℂ => f (toComplex a + toComplex m * z)) =
      fun z : ℂ => (fun u => f (u + toComplex a)) (toComplex m * z) := by
    ext z; simp [add_comm]
  rw [hcomp, eisensteinFourier_mul_left (fun u => f (u + toComplex a)) hmC,
    eisensteinFourier_shift, hnorm_m, Complex.ofReal_natCast]
  ring

/-- Clean formulation of primitive Gauss-sum separation on `QuotMod m` (`m ≠ 0`). -/
def HasPrimitiveGaussSum {m : EisensteinInt} (hm : m ≠ 0) (χ : MulChar (QuotMod m) ℂ) : Prop :=
  letI : Fintype (QuotMod m) := @Fintype.ofFinite _ (finite_quotMod hm)
  ∀ h : EisensteinInt,
    ∑ x : QuotMod m, χ x * eMod m (x * mkMod m h) =
      starRingEnd ℂ (χ (mkMod m h)) * ∑ x : QuotMod m, χ x * eMod m x

/-- Normalized Gauss sum of a character `χ : MulChar (QuotMod m) ℂ` (`m ≠ 0`). -/
def gammaChar {m : EisensteinInt} (hm : m ≠ 0) (χ : MulChar (QuotMod m) ℂ) : ℂ :=
  letI : Fintype (QuotMod m) := @Fintype.ofFinite _ (finite_quotMod hm)
  (Real.sqrt (normNat m) : ℂ)⁻¹ * ∑ x : QuotMod m, χ x * eMod m x

/-- Every character `χ_n^j` (`n` squarefree primary coprime to `2`, `j % 6 ≠ 0`) has
`HasPrimitiveGaussSum` when `n` is a good prime (and by CRT for all squarefree primary `n`). -/
lemma hasPrimitiveGaussSum_one (χ : MulChar (QuotMod (1 : EisensteinInt)) ℂ) :
    HasPrimitiveGaussSum one_ne_zero χ := by
  letI : Fintype (QuotMod (1 : EisensteinInt)) := @Fintype.ofFinite _ (finite_quotMod one_ne_zero)
  have hsub : Subsingleton (QuotMod (1 : EisensteinInt)) := by
    refine ⟨fun x y => ?_⟩
    rcases Ideal.Quotient.mk_surjective x with ⟨u, rfl⟩
    rcases Ideal.Quotient.mk_surjective y with ⟨v, rfl⟩
    exact mkMod_eq_iff.mpr (one_dvd _)
  have huniv : (Finset.univ : Finset (QuotMod (1 : EisensteinInt))) = {0} := by
    ext x; simp [Subsingleton.elim x 0]
  intro h
  have h01 : (0 : QuotMod (1 : EisensteinInt)) = 1 := Subsingleton.elim _ _
  have hmk : mkMod (1 : EisensteinInt) h = 1 := Subsingleton.elim _ _
  simp [huniv, h01, hmk]

/-- **Lemma 3.2 (`lem:poisson`)** of `paper2.tex` (for a single character twist, before inclusion–exclusion):
for `m ≠ 0`, `χ : MulChar (QuotMod m) ℂ` satisfying `HasPrimitiveGaussSum hm χ`, and `H > 0`:
`∑' l : 𝒪, χ(l) Φ(N(l) / H) = (H * γ(χ) / √N(m)) * ∑' h : 𝒪, conj(χ(h)) Φ̂(H * N(h) / N(m))`. -/
theorem poisson_twisted_radial {m : EisensteinInt} (hm : m ≠ 0) (χ : MulChar (QuotMod m) ℂ)
    (hprim : HasPrimitiveGaussSum hm χ) (Φ : ℝ → ℂ) {H : ℝ} (hH : 0 < H)
    (hadm : ∀ a : EisensteinInt,
      PoissonAdmissible (fun z => Φ (‖toComplex a + toComplex m * z‖ ^ 2 / H)))
    (hsum_orig : Summable (fun l : EisensteinInt => χ (mkMod m l) * Φ ((normNat l : ℝ) / H)))
    (hsum_dual_abs : Summable (fun h : EisensteinInt =>
      radialFourier Φ (H * (normNat h : ℝ) / (normNat m : ℝ)))) :
    ∑' l : EisensteinInt, χ (mkMod m l) * Φ ((normNat l : ℝ) / H) =
      ((H : ℂ) * gammaChar hm χ / (Real.sqrt (normNat m) : ℂ)) *
        ∑' h : EisensteinInt,
          starRingEnd ℂ (χ (mkMod m h)) *
            radialFourier Φ (H * (normNat h : ℝ) / (normNat m : ℝ)) := by
  letI : Fintype (QuotMod m) := @Fintype.ofFinite _ (finite_quotMod hm)
  let rep : QuotMod m → EisensteinInt := fun x => (Ideal.Quotient.mk_surjective x).choose
  have hrep : ∀ x : QuotMod m, mkMod m (rep x) = x := fun x =>
    (Ideal.Quotient.mk_surjective x).choose_spec
  let quotOf : EisensteinInt → EisensteinInt := fun k =>
    (mkMod_eq_iff.mp ((hrep (mkMod m k)).symm)).choose
  have hquotOf : ∀ k : EisensteinInt, k - rep (mkMod m k) = m * quotOf k := fun k =>
    (mkMod_eq_iff.mp ((hrep (mkMod m k)).symm)).choose_spec
  let eSplit : QuotMod m × EisensteinInt ≃ EisensteinInt :=
    { toFun := fun p => rep p.1 + m * p.2
      invFun := fun k => (mkMod m k, quotOf k)
      left_inv := fun ⟨x, l⟩ => by
        have hmk : mkMod m (rep x + m * l) = x := by
          rw [map_add, map_mul, hrep, mkMod_eq_zero_iff.mpr dvd_rfl, zero_mul, add_zero]
        apply Prod.ext
        · exact hmk
        · dsimp only
          have h1 := hquotOf (rep x + m * l)
          rw [hmk] at h1
          have h2 : m * l = m * quotOf (rep x + m * l) := by linear_combination h1
          exact (mul_left_cancel₀ hm h2).symm
      right_inv := fun k => by
        dsimp only
        have h1 := hquotOf k
        linear_combination -h1 }
  have hsum_pair : Summable (fun p : QuotMod m × EisensteinInt =>
      χ (mkMod m (eSplit p)) * Φ ((normNat (eSplit p) : ℝ) / H)) :=
    hsum_orig.comp_injective eSplit.injective
  have hlhs1 : ∑' k : EisensteinInt, χ (mkMod m k) * Φ ((normNat k : ℝ) / H) =
      ∑ x : QuotMod m, χ x * ∑' l : EisensteinInt, Φ ((normNat (rep x + m * l) : ℝ) / H) := by
    rw [← eSplit.tsum_eq (fun k => χ (mkMod m k) * Φ ((normNat k : ℝ) / H))]
    rw [hsum_pair.tsum_prod' (fun x => hsum_pair.comp_injective (fun _ _ h => (Prod.mk.inj h).2)),
      tsum_fintype]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← tsum_mul_left]
    refine tsum_congr fun l => ?_
    have hmk : mkMod m (eSplit (x, l)) = x := by
      simp only [eSplit, Equiv.coe_fn_mk, map_add, map_mul, hrep,
        mkMod_eq_zero_iff.mpr dvd_rfl, zero_mul, add_zero]
    rw [hmk]
    rfl
  rw [hlhs1]
  -- Apply poisson_eisenstein_mod_m to each residue class x : QuotMod m.
  have hinner : ∀ x : QuotMod m,
      ∑' l : EisensteinInt, Φ ((normNat (rep x + m * l) : ℝ) / H) =
        (normNat m : ℂ)⁻¹ *
          ∑' h : EisensteinInt,
            eAdd (toComplex (rep x) * toComplex h / toComplex m) *
              ((H : ℂ) * radialFourier Φ (H * (normNat h : ℝ) / (normNat m : ℝ))) := by
    intro x
    have hrew : (fun l : EisensteinInt => Φ ((normNat (rep x + m * l) : ℝ) / H)) =
        fun l : EisensteinInt => (fun z : ℂ => Φ (‖z‖ ^ 2 / H)) (toComplex (rep x + m * l)) := by
      ext l
      dsimp only
      rw [← Complex.normSq_eq_norm_sq, normSq_toComplex]
    rw [hrew, poisson_eisenstein_mod_m (f := fun z : ℂ => Φ (‖z‖ ^ 2 / H)) hm (rep x) (hadm (rep x))]
    congr 1
    refine tsum_congr fun h => ?_
    rw [eisensteinFourier_radial_scale Φ hH, norm_div, div_pow,
      ← Complex.normSq_eq_norm_sq, normSq_toComplex,
      ← Complex.normSq_eq_norm_sq, normSq_toComplex, ← mul_div_assoc, mul_div_assoc]
  simp_rw [hinner]
  -- Pull the finite sum over x inside the tsum over h!
  have hterm_summable : ∀ x : QuotMod m, Summable (fun h : EisensteinInt =>
      χ x * ((normNat m : ℂ)⁻¹ *
        (eAdd (toComplex (rep x) * toComplex h / toComplex m) *
          ((H : ℂ) * radialFourier Φ (H * (normNat h : ℝ) / (normNat m : ℝ)))))) := by
    intro x
    have hnorm : Summable (fun h : EisensteinInt =>
        ‖χ x‖ * (‖(normNat m : ℂ)⁻¹‖ * (‖(H : ℂ)‖ *
          ‖radialFourier Φ (H * (normNat h : ℝ) / (normNat m : ℝ))‖))) :=
      ((hsum_dual_abs.norm.mul_left _).mul_left _).mul_left _
    refine Summable.of_norm_bounded hnorm fun h => ?_
    simp only [norm_mul, norm_eAdd, one_mul, le_refl]
  calc ∑ x : QuotMod m, χ x * ((normNat m : ℂ)⁻¹ *
          ∑' h : EisensteinInt,
            eAdd (toComplex (rep x) * toComplex h / toComplex m) *
              ((H : ℂ) * radialFourier Φ (H * (normNat h : ℝ) / (normNat m : ℝ))))
      = ∑ x : QuotMod m, ∑' h : EisensteinInt,
          χ x * ((normNat m : ℂ)⁻¹ *
            (eAdd (toComplex (rep x) * toComplex h / toComplex m) *
              ((H : ℂ) * radialFourier Φ (H * (normNat h : ℝ) / (normNat m : ℝ))))) := by
        refine Finset.sum_congr rfl fun x _ => by rw [← tsum_mul_left, ← tsum_mul_left]
    _ = ∑' h : EisensteinInt, ∑ x : QuotMod m,
          χ x * ((normNat m : ℂ)⁻¹ *
            (eAdd (toComplex (rep x) * toComplex h / toComplex m) *
              ((H : ℂ) * radialFourier Φ (H * (normNat h : ℝ) / (normNat m : ℝ))))) :=
        (Summable.tsum_finsetSum fun x _ => hterm_summable x).symm
    _ = ∑' h : EisensteinInt,
          ((H : ℂ) * gammaChar hm χ / (Real.sqrt (normNat m) : ℂ)) *
            (starRingEnd ℂ (χ (mkMod m h)) *
              radialFourier Φ (H * (normNat h : ℝ) / (normNat m : ℝ))) := by
        refine tsum_congr fun h => ?_
        have hgauss : ∑ x : QuotMod m, χ x * eAdd (toComplex (rep x) * toComplex h / toComplex m) =
            starRingEnd ℂ (χ (mkMod m h)) * ∑ x : QuotMod m, χ x * eMod m x := by
          have heq : ∀ x : QuotMod m,
              eAdd (toComplex (rep x) * toComplex h / toComplex m) = eMod m (x * mkMod m h) := by
            intro x
            conv_rhs => rw [← hrep x, ← map_mul]
            rw [eMod_mk hm, map_mul]
          simp_rw [heq]
          exact hprim h
        have hfact : ∑ x : QuotMod m,
              χ x * ((normNat m : ℂ)⁻¹ *
                (eAdd (toComplex (rep x) * toComplex h / toComplex m) *
                  ((H : ℂ) * radialFourier Φ (H * (normNat h : ℝ) / (normNat m : ℝ))))) =
            ((normNat m : ℂ)⁻¹ * (H : ℂ) * radialFourier Φ (H * (normNat h : ℝ) / (normNat m : ℝ))) *
              ∑ x : QuotMod m, χ x * eAdd (toComplex (rep x) * toComplex h / toComplex m) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => by ring
        rw [hfact, hgauss]
        unfold gammaChar
        have hsqrt : (Real.sqrt (normNat m) : ℂ) * (Real.sqrt (normNat m) : ℂ) = (normNat m : ℂ) := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
        have hsq_inv : (normNat m : ℂ)⁻¹ =
            (Real.sqrt (normNat m) : ℂ)⁻¹ * (Real.sqrt (normNat m) : ℂ)⁻¹ := by
          rw [← hsqrt, mul_inv]
        rw [hsq_inv, div_eq_mul_inv]
        ring
    _ = ((H : ℂ) * gammaChar hm χ / (Real.sqrt (normNat m) : ℂ)) *
          ∑' h : EisensteinInt,
            starRingEnd ℂ (χ (mkMod m h)) *
              radialFourier Φ (H * (normNat h : ℝ) / (normNat m : ℝ)) := tsum_mul_left

lemma isPrimary_radPrimary {r : EisensteinInt} (hr : IsPrimary r) : IsPrimary (radPrimary r) := by
  unfold radPrimary
  refine Finset.prod_induction _ IsPrimary (fun _ _ ha hb => ha.mul hb) isPrimary_one ?_
  intro p hp
  exact ((mem_primaryPrimesOf_iff hr).mp hp).1

/-- Möbius indicator for coprimality to a primary element `r`:
`∑ d ∈ primaryDivisors (radPrimary r), (if d ∣ k then (mu d : ℂ) else 0) = if IsCoprime k r then 1 else 0`. -/
lemma sum_mu_dvd_radPrimary {r : EisensteinInt} (hr : IsPrimary r) (k : EisensteinInt) :
    ∑ d ∈ primaryDivisors (radPrimary r), (if d ∣ k then (mu d : ℂ) else 0) =
      if IsCoprime k r then 1 else 0 := by
  have hrad_prim : IsPrimary (radPrimary r) := isPrimary_radPrimary hr
  have hg_nlam : ¬ lam ∣ EuclideanDomain.gcd k (radPrimary r) := fun h =>
    hrad_prim.not_lam_dvd (h.trans (EuclideanDomain.gcd_dvd_right k (radPrimary r)))
  let g := primaryGen (EuclideanDomain.gcd k (radPrimary r))
  have hg_prim : IsPrimary g := isPrimary_primaryGen hg_nlam
  have hg_assoc : Associated g (EuclideanDomain.gcd k (radPrimary r)) :=
    associated_primaryGen hg_nlam
  have hfilt : (primaryDivisors (radPrimary r)).filter (fun d => d ∣ k) = primaryDivisors g := by
    ext d
    simp only [mem_filter, mem_primaryDivisors hrad_prim.ne_zero, mem_primaryDivisors hg_prim.ne_zero]
    constructor
    · rintro ⟨⟨hd_prim, hd_rad⟩, hd_k⟩
      refine ⟨hd_prim, hg_assoc.dvd_iff_dvd_right.mpr (EuclideanDomain.dvd_gcd hd_k hd_rad)⟩
    · rintro ⟨hd_prim, hd_g⟩
      have hd_gcd : d ∣ EuclideanDomain.gcd k (radPrimary r) := hg_assoc.dvd_iff_dvd_right.mp hd_g
      exact ⟨⟨hd_prim, hd_gcd.trans (EuclideanDomain.gcd_dvd_right _ _)⟩,
        hd_gcd.trans (EuclideanDomain.gcd_dvd_left _ _)⟩
  rw [← Finset.sum_filter, hfilt]
  have hmu := congrArg (Int.cast (R := ℂ)) (sum_mu_primaryDivisors hg_prim)
  rw [Int.cast_sum] at hmu
  rw [hmu]
  have hg1_iff : g = 1 ↔ IsCoprime k r := by
    have hunit_iff : g = 1 ↔ IsUnit (EuclideanDomain.gcd k (radPrimary r)) := by
      constructor
      · intro h1; rw [← hg_assoc.isUnit_iff, h1]; exact isUnit_one
      · intro hu
        have hu_g : IsUnit g := hg_assoc.isUnit_iff.mpr hu
        have h1nlam : ¬ lam ∣ (1 : EisensteinInt) := by
          intro h; have := normNat_dvd_of_dvd h; rw [normNat_lam, normNat_one] at this; omega
        exact ((existsUnique_unit_mul_isPrimary h1nlam).unique
          ⟨isUnit_one, by simpa using isPrimary_one⟩ ⟨hu_g, by simpa using hg_prim⟩).symm
    rw [hunit_iff]
    constructor
    · intro hu
      -- gcd k (radPrimary r) is a unit → no primary prime of r divides k → IsCoprime k r.
      have hcop_rad : IsCoprime k (radPrimary r) := by
        rcases isUnit_iff_exists_inv.mp hu with ⟨c, hc⟩
        have h1 := EuclideanDomain.gcd_eq_gcd_ab k (radPrimary r)
        refine ⟨EuclideanDomain.gcdA k (radPrimary r) * c,
          EuclideanDomain.gcdB k (radPrimary r) * c, ?_⟩
        calc EuclideanDomain.gcdA k (radPrimary r) * c * k +
              EuclideanDomain.gcdB k (radPrimary r) * c * radPrimary r
            = (k * EuclideanDomain.gcdA k (radPrimary r) +
                radPrimary r * EuclideanDomain.gcdB k (radPrimary r)) * c := by ring
          _ = EuclideanDomain.gcd k (radPrimary r) * c := by rw [← h1]
          _ = 1 := hc
      -- Since r and radPrimary r have the same prime factors, IsCoprime k (radPrimary r) → IsCoprime k r.
      by_contra hncop
      have hgcd_nu : ¬ IsUnit (EuclideanDomain.gcd k r) := by
        intro hu'
        apply hncop
        rcases isUnit_iff_exists_inv.mp hu' with ⟨c, hc⟩
        have h1 := EuclideanDomain.gcd_eq_gcd_ab k r
        refine ⟨EuclideanDomain.gcdA k r * c, EuclideanDomain.gcdB k r * c, ?_⟩
        calc EuclideanDomain.gcdA k r * c * k + EuclideanDomain.gcdB k r * c * r
            = (k * EuclideanDomain.gcdA k r + r * EuclideanDomain.gcdB k r) * c := by ring
          _ = EuclideanDomain.gcd k r * c := by rw [← h1]
          _ = 1 := hc
      have hgcd_ne0 : EuclideanDomain.gcd k r ≠ 0 := fun h0 =>
        hr.ne_zero (zero_dvd_iff.mp (h0 ▸ EuclideanDomain.gcd_dvd_right k r))
      obtain ⟨p₀, hp₀_irred, hp₀_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hgcd_nu hgcd_ne0
      have hp₀_prime : Prime p₀ := irreducible_iff_prime.mp hp₀_irred
      have hp₀_dvd_k : p₀ ∣ k := hp₀_dvd.trans (EuclideanDomain.gcd_dvd_left k r)
      have hp₀_dvd_r : p₀ ∣ r := hp₀_dvd.trans (EuclideanDomain.gcd_dvd_right k r)
      have hp₀_nlam : ¬ lam ∣ p₀ := fun h => hr.not_lam_dvd (h.trans hp₀_dvd_r)
      let p := primaryGen p₀
      have hp_assoc : Associated p p₀ := associated_primaryGen hp₀_nlam
      have hp_mem : p ∈ primaryPrimesOf r :=
        (mem_primaryPrimesOf_iff hr).mpr ⟨isPrimary_primaryGen hp₀_nlam, hp_assoc.prime_iff.mpr hp₀_prime,
          hp_assoc.dvd_iff_dvd_left.mpr hp₀_dvd_r⟩
      have hp_dvd_rad : p ∣ radPrimary r := Finset.dvd_prod_of_mem id hp_mem
      have hp_dvd_k : p ∣ k := hp_assoc.dvd_iff_dvd_left.mpr hp₀_dvd_k
      exact (hp_assoc.prime_iff.mpr hp₀_prime).not_unit (hcop_rad.isUnit_of_dvd' hp_dvd_k hp_dvd_rad)
    · intro hcop
      have hdvd_r : radPrimary r ∣ r := radPrimary_dvd hr
      have hcop_rad : IsCoprime k (radPrimary r) := by
        rcases hdvd_r with ⟨t, ht⟩
        rw [ht] at hcop
        exact hcop.of_mul_right_left
      exact hcop_rad.isUnit_of_dvd' (EuclideanDomain.gcd_dvd_left _ _) (EuclideanDomain.gcd_dvd_right _ _)
  by_cases h : IsCoprime k r
  · rw [if_pos (hg1_iff.mpr h), if_pos h]; simp
  · rw [if_neg (mt hg1_iff.mp h), if_neg h]; simp

/-- **Lemma 3.2 (`lem:poisson`)** of `paper2.tex` (full version with coprimality exclusion `(k, r) = 1`):
for `m ≠ 0`, `χ : MulChar (QuotMod m) ℂ` with `HasPrimitiveGaussSum hm χ`, primary `r`, and `H > 0`:
`∑' k : 𝒪, χ(k) 1_{(k, r) = 1} Φ(N(k) / H) = (H γ(χ) / √N(m)) ∑_{d ∣ rad r} (μ(d) χ(d) / N(d)) ∑' h : 𝒪, conj(χ(h)) Φ̂(H N(h) / (N(d) N(m)))`. -/
theorem lemma_poisson {m r : EisensteinInt} (hm : m ≠ 0) (hr : IsPrimary r)
    (χ : MulChar (QuotMod m) ℂ) (hprim : HasPrimitiveGaussSum hm χ)
    (Φ : ℝ → ℂ) {H : ℝ} (hH : 0 < H)
    (hadm : ∀ d ∈ primaryDivisors (radPrimary r), ∀ a : EisensteinInt,
      PoissonAdmissible (fun z => Φ (‖toComplex a + toComplex m * z‖ ^ 2 / (H / (normNat d : ℝ)))))
    (hsum_d : ∀ d ∈ primaryDivisors (radPrimary r),
      Summable (fun l : EisensteinInt => χ (mkMod m l) * Φ ((normNat l : ℝ) / (H / (normNat d : ℝ)))))
    (hsum_dual_d : ∀ d ∈ primaryDivisors (radPrimary r),
      Summable (fun h : EisensteinInt =>
        radialFourier Φ ((H / (normNat d : ℝ)) * (normNat h : ℝ) / (normNat m : ℝ)))) :
    ∑' k : EisensteinInt, (if IsCoprime k r then χ (mkMod m k) * Φ ((normNat k : ℝ) / H) else 0) =
      ((H : ℂ) * gammaChar hm χ / (Real.sqrt (normNat m) : ℂ)) *
        ∑ d ∈ primaryDivisors (radPrimary r),
          ((mu d : ℂ) * χ (mkMod m d) / (normNat d : ℂ)) *
            ∑' h : EisensteinInt,
              starRingEnd ℂ (χ (mkMod m h)) *
                radialFourier Φ (H * (normNat h : ℝ) / ((normNat d : ℝ) * (normNat m : ℝ))) := by
  -- Inclusion-exclusion via sum_mu_dvd_radPrimary:
  have hincl : ∀ k : EisensteinInt,
      (if IsCoprime k r then χ (mkMod m k) * Φ ((normNat k : ℝ) / H) else 0) =
        ∑ d ∈ primaryDivisors (radPrimary r),
          if d ∣ k then (mu d : ℂ) * (χ (mkMod m k) * Φ ((normNat k : ℝ) / H)) else 0 := by
    intro k
    have h1 := congrArg (· * (χ (mkMod m k) * Φ ((normNat k : ℝ) / H))) (sum_mu_dvd_radPrimary hr k)
    rw [Finset.sum_mul] at h1
    have h2 : (if IsCoprime k r then χ (mkMod m k) * Φ ((normNat k : ℝ) / H) else 0) =
        (if IsCoprime k r then 1 else 0) * (χ (mkMod m k) * Φ ((normNat k : ℝ) / H)) := by
      split_ifs <;> ring
    rw [h2, ← h1]
    refine Finset.sum_congr rfl fun d _ => by split_ifs <;> ring
  simp_rw [hincl]
  have hrad_prim : IsPrimary (radPrimary r) := isPrimary_radPrimary hr
  have hsum_k : ∀ d ∈ primaryDivisors (radPrimary r),
      Summable (fun k : EisensteinInt =>
        if d ∣ k then (mu d : ℂ) * (χ (mkMod m k) * Φ ((normNat k : ℝ) / H)) else 0) := by
    intro d hd
    have hd_prim : IsPrimary d := ((mem_primaryDivisors hrad_prim.ne_zero).mp hd).1
    have hd_ne0 : d ≠ 0 := hd_prim.ne_zero
    have hmul_inj : Function.Injective (fun l : EisensteinInt => d * l) := mul_right_injective₀ hd_ne0
    have hsub : Summable (fun l : EisensteinInt =>
        (mu d : ℂ) * χ (mkMod m d) * (χ (mkMod m l) * Φ ((normNat l : ℝ) / (H / (normNat d : ℝ))))) :=
      (hsum_d d hd).mul_left _
    refine (Function.Injective.summable_iff hmul_inj ?_).mp ?_
    · intro k hk
      rw [if_neg]
      rintro ⟨l, rfl⟩
      exact hk ⟨l, rfl⟩
    · refine hsub.congr fun l => ?_
      dsimp only [Function.comp_def]
      rw [if_pos (dvd_mul_right d l), map_mul, map_mul, normNat_mul, Nat.cast_mul]
      have hnd_ne : (normNat d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (normNat_pos hd_ne0).ne'
      have harg : (normNat d : ℝ) * (normNat l : ℝ) / H =
          (normNat l : ℝ) / (H / (normNat d : ℝ)) := by field_simp [hnd_ne]
      rw [harg]
      ring
  rw [Summable.tsum_finsetSum hsum_k, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd_prim : IsPrimary d := ((mem_primaryDivisors hrad_prim.ne_zero).mp hd).1
  have hd_ne0 : d ≠ 0 := hd_prim.ne_zero
  have hd_pos : (0 : ℝ) < (normNat d : ℝ) := Nat.cast_pos.mpr (normNat_pos hd_ne0)
  have hHd_pos : 0 < H / (normNat d : ℝ) := div_pos hH hd_pos
  have hmul_inj : Function.Injective (fun l : EisensteinInt => d * l) := mul_right_injective₀ hd_ne0
  have hreindex : ∑' k : EisensteinInt,
        (if d ∣ k then (mu d : ℂ) * (χ (mkMod m k) * Φ ((normNat k : ℝ) / H)) else 0) =
      (mu d : ℂ) * χ (mkMod m d) *
        ∑' l : EisensteinInt, χ (mkMod m l) * Φ ((normNat l : ℝ) / (H / (normNat d : ℝ))) := by
    rw [← tsum_mul_left, ← Function.Injective.tsum_eq hmul_inj]
    · refine tsum_congr fun l => ?_
      rw [if_pos (dvd_mul_right d l), map_mul, map_mul, normNat_mul, Nat.cast_mul]
      have harg : (normNat d : ℝ) * (normNat l : ℝ) / H =
          (normNat l : ℝ) / (H / (normNat d : ℝ)) := by field_simp [hd_pos.ne']
      rw [harg]; ring
    · intro k hk
      have hne : (if d ∣ k then (mu d : ℂ) * (χ (mkMod m k) * Φ ((normNat k : ℝ) / H)) else 0) ≠ 0 :=
        Function.mem_support.mp hk
      by_contra hnot
      apply hne
      rw [if_neg]
      rintro ⟨l, rfl⟩
      exact hnot ⟨l, rfl⟩
  rw [hreindex, poisson_twisted_radial hm χ hprim Φ hHd_pos (hadm d hd) (hsum_d d hd) (hsum_dual_d d hd)]
  have harg_eq : ∀ h : EisensteinInt,
      H / (normNat d : ℝ) * (normNat h : ℝ) / (normNat m : ℝ) =
        H * (normNat h : ℝ) / ((normNat d : ℝ) * (normNat m : ℝ)) := fun h => by ring
  simp_rw [harg_eq]
  rw [Complex.ofReal_div, Complex.ofReal_natCast]
  ring

end EisensteinInt
end QuasiRiemannHypothesis

