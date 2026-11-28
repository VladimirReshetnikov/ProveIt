import Lib.DiscreteSeries.Bessel.SchurBound

/-!
# Direct scalar Schur integration: source candidates

STATUS: UNCOMPILED against the complete GRH project.

These are proof candidates using actual declarations retained from the pinned
source f05a07be3bda29ddd100931fdb4bb28aeeaaa52b. They do not invoke the old
`lintegral_sq_convolve_convolve_le`, its abstract Orbit section, or its Lp
embedding. This file contains no `sorry` or replacement axiom, but a syntactically
complete proof candidate is not a claim of kernel verification.

The original SchurBound file is imported only to make its retained declarations
available during integration. Ultimately move the new declarations before the
public theorem and delete the obsolete helper block only after compilation.

Still to add: the scalar adjoint/Fubini lemma and its extended-valued TT* bound,
as described in report.pdf, Sections 3–6. The separately checked algebraic core
does not supply those integration facts automatically.
-/

noncomputable section

namespace New.SchurDirect

open MeasureTheory ContinuousLinearMap InnerProductSpace ENNReal

variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasureSpace G] [BorelSpace G] [(volume : Measure G).IsHaarMeasure]
  [(volume : Measure G).IsMulRightInvariant] [LocallyCompactSpace G] [PolishSpace G]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The involution in the scalar convolution algebra. -/
def convStar (x : G → ℂ) (g : G) : ℂ := starRingEnd ℂ (x g⁻¹)

/-- Repackage the retained scalar correlation theorem as a convolution identity.
The side `x * x⋆`, rather than `x⋆ * x`, is essential. -/
theorem scalar_corner {x ψ : G → ℂ} {d : ℝ} (hx : Integrable x)
    (hψ : IsIdempotentKernel ψ) (hψ_one : ψ 1 = d)
    (hψ_bdd : IsBoundedMeasurable ψ) (hx_conv : convolve ψ x = x) :
    convolve x (convStar x) =
      fun g ↦ (((∫ a : G, ‖x a‖ ^ 2) / d : ℝ) : ℂ) * ψ g := by
  funext g
  have h_corr := hψ.integral_mul_conj_translate hx hψ_one hψ_bdd hx_conv 1 g
  calc
    convolve x (convStar x) g
        = ∫ a : G, x (g * a) * starRingEnd ℂ (x a) := by
          simp [convolve, convStar, mul_comm]
    _ = ∫ a : G, x a * starRingEnd ℂ (x (g⁻¹ * a)) := by
          simpa only [inv_mul_cancel_left] using
            (integral_mul_left_eq_self
              (fun a : G ↦ x a * starRingEnd ℂ (x (g⁻¹ * a))) g)
    _ = ψ g / d * (∫ a : G, ‖x a‖ ^ 2 : ℝ) := by simpa using h_corr
    _ = (((∫ a : G, ‖x a‖ ^ 2) / d : ℝ) : ℂ) * ψ g := by
          push_cast
          ring

variable {F : G → E} {ψ c Z : G → ℂ} {d : ℝ}
  {ν : Measure G} [SFinite ν] {S : Subgroup G}
  {ρ : Measure S} [SFinite ρ] [HasCutoff ρ G] [ρ.IsInvInvariant]

/-- Exact norm transfer from the scalar left ideal to the quotient realization.

It is obtained from the retained quotient Gram identity and two uses of the
retained Fubini lemma. It does not construct a map into an abstract Lp space.
Boundedness and integrability of the convolutions are supplied by the existing
source hypotheses. -/
theorem exact_quotient_norm_sq
    (hν : orbitMeasure ρ volume = ν) (hc : ∀ s : G, ‖c s‖ = 1)
    (hF : IsBoundedMeasurable F)
    (hF_left : ∀ s ∈ S, ∀ y : G, F (s * y) = c s • F y)
    (hF_int : Integrable F ν) (hψ : IsIdempotentKernel ψ)
    (hψ_one : ψ 1 = d) (hF_conv : convolve F ψ = F)
    (hZ : Integrable Z) (hZ_conv : convolve ψ Z = Z) :
    (∫ y : G, ‖convolve F Z y‖ ^ 2 ∂ν) =
      ((∫ y : G, ‖F y‖ ^ 2 ∂ν) / d) * (∫ a : G, ‖Z a‖ ^ 2) := by
  let q : ℝ := ∫ y : G, ‖F y‖ ^ 2 ∂ν
  let Φ : G → E := convolve F Z
  have hΦ : IsBoundedMeasurable Φ := hF.convolve_right hZ
  have h_gram (a b : G) :
      (∫ y : G, ⟪F (y * a), F (y * b)⟫_ℂ ∂ν) =
        ψ (a⁻¹ * b) / d * (q : ℂ) :=
    hF.integral_inner_translate hν hc hF_left hF_int hψ hψ_one hF_conv a b
  have h_coeff (a : G) :
      (∫ y : G, ⟪F (y * a), Φ y⟫_ℂ ∂ν) =
        ((q / d : ℝ) : ℂ) * Z a⁻¹ := by
    change (∫ y : G, ⟪F (y * a), convolve F Z y⟫_ℂ ∂ν) = _
    rw [hF.integral_inner_convolve hν hc hF_left hF_int hZ
      (hF.comp (measurable_mul_const a))]
    calc
      (∫ b : G, Z b⁻¹ * ∫ y : G, ⟪F (y * a), F (y * b)⟫_ℂ ∂ν)
          = ((q / d : ℝ) : ℂ) * convolve ψ Z a⁻¹ := by
            simp only [h_gram, convolve, smul_eq_mul, ← integral_const_mul]
            congr 1
            funext b
            push_cast
            ring
      _ = ((q / d : ℝ) : ℂ) * Z a⁻¹ := by rw [hZ_conv]
  have h_coeff_star (a : G) :
      (∫ y : G, ⟪Φ y, F (y * a)⟫_ℂ ∂ν) =
        ((q / d : ℝ) : ℂ) * starRingEnd ℂ (Z a⁻¹) := by
    calc
      (∫ y : G, ⟪Φ y, F (y * a)⟫_ℂ ∂ν)
          = starRingEnd ℂ (∫ y : G, ⟪F (y * a), Φ y⟫_ℂ ∂ν) := by
            simp [← integral_conj, inner_conj_symm]
      _ = ((q / d : ℝ) : ℂ) * starRingEnd ℂ (Z a⁻¹) := by
            rw [h_coeff]
            simp
  apply Complex.ofReal_injective
  change ((∫ y : G, ‖Φ y‖ ^ 2 ∂ν : ℝ) : ℂ) =
    ((q / d * (∫ a : G, ‖Z a‖ ^ 2) : ℝ) : ℂ)
  calc
    ((∫ y : G, ‖Φ y‖ ^ 2 ∂ν : ℝ) : ℂ)
        = ∫ y : G, ⟪Φ y, Φ y⟫_ℂ ∂ν := by
          simp [inner_self_eq_norm_sq_to_K, ← integral_complex_ofReal]
    _ = ∫ a : G, Z a⁻¹ * ∫ y : G, ⟪Φ y, F (y * a)⟫_ℂ ∂ν :=
          hF.integral_inner_convolve hν hc hF_left hF_int hZ hΦ
    _ = ∫ a : G, ((q / d : ℝ) : ℂ) * ((‖Z a⁻¹‖ ^ 2 : ℝ) : ℂ) := by
          apply integral_congr_ae
          exact .of_forall fun a ↦ by
            rw [h_coeff_star, mul_left_comm, Complex.mul_conj']
    _ = ((q / d * (∫ a : G, ‖Z a‖ ^ 2) : ℝ) : ℂ) := by
          simp [integral_const_mul, ← integral_complex_ofReal, integral_inv_eq_self]

end New.SchurDirect
