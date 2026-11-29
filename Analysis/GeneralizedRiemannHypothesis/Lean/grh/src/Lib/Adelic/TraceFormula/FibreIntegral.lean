import Lib.Adelic.TraceFormula.InvariantDistribution
import Lib.DiscreteSeries.Haar.CayleyChart

/-!
# Integration over the fibres of a conjugation map

A group `Γ` acts on a group `G` by conjugation through `j : Γ → G`. Let `X` be a slice of a closed
set `C ⊆ G` (`IsSlice`): the map `(g, y) ↦ g y g⁻¹` from `Γ × X` onto `C` is open in the sense of
`IsSlice.eventually_exists_conj_mem`, and its fibres are the orbits of a closed subgroup `H` of `Γ`.

Integration over the fibres takes a test function `Ψ` on `Γ × G` to a test function on `C`. A test
function on `G` that extends it is an image of `Ψ` (`IsImage`).

Functions on `Γ × X` and on `C` are handled as restrictions of test functions on `Γ × G` and on `G`.

Notions from other files:
* `TestFunction G`: the locally constant functions of compact support from `G` to `ℂ`.
* `TestFunction.translate (a, b) f`: the test function `x ↦ f (a⁻¹ * x * b)`.
* `compactMean ρ L x`: the mean of the orbit of the vector `x` under a compact subgroup `L`.

## Relation to the literature

Known result: descent of invariant distributions to a slice, after Harish-Chandra.
-/

open Set Topology Filter MeasureTheory Pointwise

namespace New
variable {G Γ : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [Group Γ] [TopologicalSpace Γ]

open New.TestFunction

/-! ### Uniqueness of Haar measure, with a parameter (for Step 2) -/

/-! ### Slices and images -/

/-- `X` is a slice of the closed set `C ⊆ G` for conjugation by `Γ` through `j`: the map
`(g, y) ↦ g y g⁻¹` takes `Γ × X` onto `C`, its fibres are the orbits `{(g h, h⁻¹ y h) | h ∈ H}` of
the closed subgroup `H`, and it is open in the sense of `eventually_exists_conj_mem`. -/
structure IsSlice (j : Γ →ₜ* G) (H : Subgroup Γ) (C X : Set G) : Prop where
  /-- `H` is closed. -/
  isClosed_subgroup : IsClosed (H : Set Γ)
  /-- `C` is closed. -/
  isClosed : IsClosed C
  /-- `C` is the set of the conjugates of the elements of `X`. -/
  mem_iff : ∀ x : G, x ∈ C ↔ ∃ g : Γ, (j g)⁻¹ * x * j g ∈ X
  /-- A conjugate of an element of `X` lies in `X` exactly if the conjugating element is in `H`. -/
  conj_mem_iff : ∀ y ∈ X, ∀ g : Γ, (j g)⁻¹ * y * j g ∈ X ↔ g ∈ H
  /-- For every neighbourhood `O` of `1` in `Γ`, the points of `C` near a point of `X` are conjugate
  into `X` by elements of `O`. -/
  eventually_exists_conj_mem :
    ∀ O ∈ 𝓝 (1 : Γ), ∀ y ∈ X, ∀ᶠ x : G in 𝓝[C] y, ∃ o ∈ O, (j o)⁻¹ * x * j o ∈ X

omit [IsTopologicalGroup G] [T2Space G] in
/-- The set `C` of the conjugates of the elements of a slice `X` is stable under conjugation by
`Γ`. -/
lemma IsSlice.conj_mem {j : Γ →ₜ* G} {H : Subgroup Γ} {C X : Set G} (hX : IsSlice j H C X) {x : G}
    (hx : x ∈ C) (a : Γ) : (j a)⁻¹ * x * j a ∈ C := by
  obtain ⟨g, hg⟩ := (hX.mem_iff x).1 hx
  exact (hX.mem_iff _).2 ⟨a⁻¹ * g, by simpa [mul_assoc] using hg⟩

variable {G Γ : Type} [Group G] [TopologicalSpace G]
  [Group Γ] [TopologicalSpace Γ] [MeasurableSpace Γ]

/-- The integral of `Ψ` over the orbit `{(g h, h⁻¹ y h) | h ∈ H}` of `(g, y)`, for a measure `ν` on
`H`; here `h` acts on `y` through `j`. -/
noncomputable def fibreIntegral (j : Γ →ₜ* G) {H : Subgroup Γ} (ν : Measure H)
    (Ψ : TestFunction (Γ × G)) (g : Γ) (y : G) : ℂ :=
  ∫ h : H, Ψ.1 (g * h, (j h)⁻¹ * y * j h) ∂ν

/-- `f` is an image of `Ψ`: its value at `g y g⁻¹`, for `g ∈ Γ` and `y ∈ X`, is the integral of `Ψ`
over the `H`-orbit of `(g, y)`. -/
def IsImage (j : Γ →ₜ* G) {H : Subgroup Γ} (ν : Measure H) (X : Set G) (Ψ : TestFunction (Γ × G))
    (f : TestFunction G) : Prop :=
  ∀ g : Γ, ∀ y ∈ X, f.1 (j g * y * (j g)⁻¹) = fibreIntegral j ν Ψ g y

variable {j : Γ →ₜ* G} {H : Subgroup Γ} {ν : Measure H} {C X : Set G}
  {Ψ Ψ' : TestFunction (Γ × G)} {f f' : TestFunction G} {I : TestFunction G →ₗ[ℂ] ℂ}

lemma IsImage.smul (hf : IsImage j ν X Ψ f) (c : ℂ) : IsImage j ν X (c • Ψ) (c • f) :=
  fun g y hy ↦ by simp [hf g y hy, fibreIntegral, integral_const_mul]

/-- Let `f` be an image of `Ψ` (its value at `g y g⁻¹`, for `y ∈ X`, is the integral of `Ψ` over the
`H`-orbit of `(g, y)`), and let `Ψ'` be the left translate of `Ψ` by `a` in the first variable. Then
the conjugate `x ↦ f (a⁻¹ x a)` is an image of `Ψ'`. -/
lemma IsImage.conjugate [IsTopologicalGroup G] [T2Space G] (hf : IsImage j ν X Ψ f) {a : Γ}
    (h_left : ∀ (g : Γ) (y : G), Ψ'.1 (g, y) = Ψ.1 (a⁻¹ * g, y)) :
    IsImage j ν X Ψ' (conjugate j a f) := by
  intro g y hy
  have h_conj : (j a)⁻¹ * (j g * y * (j g)⁻¹) * j a = j (a⁻¹ * g) * y * (j (a⁻¹ * g))⁻¹ := by
    simp [mul_assoc]
  calc (TestFunction.conjugate j a f).1 (j g * y * (j g)⁻¹)
      = f.1 (j (a⁻¹ * g) * y * (j (a⁻¹ * g))⁻¹) := by rw [conjugate_apply, h_conj]
    _ = fibreIntegral j ν Ψ (a⁻¹ * g) y := hf (a⁻¹ * g) y hy
    _ = fibreIntegral j ν Ψ' g y := by simp only [fibreIntegral, h_left, mul_assoc]

variable [IsTopologicalGroup Γ] [BorelSpace Γ] [ν.IsHaarMeasure]

/-- For a closed subgroup `H` and a Haar measure `ν` on it, a test function on `Γ × G` is integrable
along the orbit `h ↦ (g h, h⁻¹ y h)`. -/
lemma TestFunction.integrable_mul_conj [IsTopologicalGroup G] [T2Space G]
    [T2Space Γ] (hH : IsClosed (H : Set Γ)) (Ψ : TestFunction (Γ × G)) (g : Γ) (y : G) :
    Integrable (fun h : H ↦ Ψ.1 (g * h, (j h)⁻¹ * y * j h)) ν := by
  obtain ⟨h_const, h_compact, -⟩ :
      (fun h : Γ ↦ Ψ.1 (g * h, (j h)⁻¹ * y * j h)) ∈ TestFunction Γ :=
    schwartzBruhat.comp Ψ.2 (fun p : Γ × G ↦ g⁻¹ * p.1) (fun h ↦ inv_mul_cancel_left g h)
      (mapsTo_univ _ _) (by fun_prop) (by fun_prop)
  exact (h_const.continuous.comp continuous_subtype_val).integrable_of_hasCompactSupport
    (h_compact.comp_isClosedEmbedding hH.isClosedEmbedding_subtypeVal)

/-- Let `H` be closed, and let `f` and `f'` be images of `Ψ` and `Ψ'` (their values at `g y g⁻¹`,
for `y ∈ X`, are the integrals over the `H`-orbit of `(g, y)`). Then `f + f'` is an image of
`Ψ + Ψ'`. -/
lemma IsImage.add [IsTopologicalGroup G] [T2Space G]
    [T2Space Γ] (hH : IsClosed (H : Set Γ)) (hf : IsImage j ν X Ψ f)
    (hf' : IsImage j ν X Ψ' f') : IsImage j ν X (Ψ + Ψ') (f + f') := by
  intro g y hy
  simp only [Submodule.coe_add, Pi.add_apply, hf g y hy, hf' g y hy, fibreIntegral]
  exact (integral_add (integrable_mul_conj hH Ψ g y) (integrable_mul_conj hH Ψ' g y)).symm

end New
