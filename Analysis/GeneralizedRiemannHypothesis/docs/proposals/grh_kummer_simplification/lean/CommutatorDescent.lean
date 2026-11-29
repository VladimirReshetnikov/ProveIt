import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Algebra.Module.Basic

/-!
# Normalized commutator descent

This is an independent component of the proposed simplification, checked against the
repository's pinned Mathlib revision. It does not import or assert the GRH theorem.

Let `H` contain every commutator in `G`, and let `c : H → M` be additive and
equivariant for the character `χ`. To avoid bookkeeping with subtype witnesses,
we represent `c` by a function on `G` whose laws are required only on `H`.
Every occurrence of `c` in the conclusions is at an element of `H`, so its values
outside `H` have no effect.

For a fixed `γ`, `g ↦ c ⁅γ, g⁆` is a `χ`-cocycle, vanishes at `γ`, and restricts
to `(χ γ - 1) • c` on `H`. If `χ γ - 1` is a unit, dividing by that unit gives
the unique cocycle extending `c` and vanishing at `γ`.

No characteristic-zero, torsion-freeness, finiteness, topology, or assumption
that `χ` is trivial on `H` is used.
-/

namespace CommutatorDescent

open scoped commutatorElement

variable {G R M : Type*} [Group G] [CommRing R] [AddCommGroup M] [Module R M]

/-- A scalar-character one-cocycle, with the convention `b (gk) = b g + χ g • b k`. -/
def IsCocycle (χ : G →* Rˣ) (b : G → M) : Prop :=
  ∀ g k : G, b (g * k) = b g + (χ g : R) • b k

/-- An additive homomorphism on `H`, equivariant under conjugation by `G`.
The total function is only a representation of a function whose domain is `H`. -/
structure EquivariantOn (χ : G →* Rˣ) (H : Subgroup G) (c : G → M) : Prop where
  map_one : c 1 = 0
  map_mul : ∀ g k : G, g ∈ H → k ∈ H → c (g * k) = c g + c k
  conjugate : ∀ g h : G, h ∈ H → c (g * h * g⁻¹) = (χ g : R) • c h

variable {χ : G →* Rˣ} {H : Subgroup G} {c : G → M}

lemma EquivariantOn.map_inv (hc : EquivariantOn χ H c) {h : G} (hh : h ∈ H) :
    c h⁻¹ = -c h := by
  apply eq_neg_iff_add_eq_zero.mpr
  simpa [hc.map_one, add_comm] using
    (hc.map_mul h h⁻¹ hh (H.inv_mem hh)).symm

/-- Containing all commutators gives the conjugation stability needed below. -/
lemma conjugate_mem (hcomm : ∀ g k : G, ⁅g, k⁆ ∈ H) {h : G} (hh : h ∈ H) (g : G) :
    g * h * g⁻¹ ∈ H := by
  simpa [commutatorElement_def, mul_assoc] using H.mul_mem (hcomm g h) hh

/-- The denominator-free commutator cocycle. -/
def commutatorCocycle (γ : G) (c : G → M) (g : G) : M := c ⁅γ, g⁆

theorem commutator_isCocycle (hc : EquivariantOn χ H c)
    (hcomm : ∀ g k : G, ⁅g, k⁆ ∈ H) (γ : G) :
    IsCocycle χ (commutatorCocycle γ c) := by
  intro g k
  change c ⁅γ, g * k⁆ = c ⁅γ, g⁆ + (χ g : R) • c ⁅γ, k⁆
  rw [commutatorElement_mul_right_eq_mul_conj]
  rw [show ⁅γ, g⁆ * g * ⁅γ, k⁆ * g⁻¹ = ⁅γ, g⁆ * (g * ⁅γ, k⁆ * g⁻¹) by
    simp only [mul_assoc]]
  rw [hc.map_mul _ _ (hcomm γ g) (conjugate_mem hcomm (hcomm γ k) g),
    hc.conjugate g _ (hcomm γ k)]

theorem commutator_at_normalizer (hc : EquivariantOn χ H c) (γ : G) :
    commutatorCocycle γ c γ = 0 := by
  simp [commutatorCocycle, hc.map_one]

theorem commutator_restrict (hc : EquivariantOn χ H c)
    (hcomm : ∀ g k : G, ⁅g, k⁆ ∈ H) (γ : G) {h : G} (hh : h ∈ H) :
    commutatorCocycle γ c h = ((χ γ : R) - 1) • c h := by
  rw [commutatorCocycle, commutatorElement_def,
    hc.map_mul _ _ (conjugate_mem hcomm hh γ) (H.inv_mem hh),
    hc.conjugate γ h hh, hc.map_inv hh]
  rw [sub_smul, one_smul, sub_eq_add_neg]

/-- Divide the commutator cocycle by a specified unit. The equation identifying the unit
with `χ γ - 1` is needed only for the restriction and uniqueness statements. -/
def normalizedCocycle (γ : G) (c : G → M) (u : Rˣ) (g : G) : M :=
  (u⁻¹ : Rˣ) • commutatorCocycle γ c g

theorem normalized_isCocycle (hc : EquivariantOn χ H c)
    (hcomm : ∀ g k : G, ⁅g, k⁆ ∈ H) (γ : G) (u : Rˣ) :
    IsCocycle χ (normalizedCocycle γ c u) := by
  intro g k
  simp only [normalizedCocycle, commutator_isCocycle hc hcomm γ g k, smul_add]
  rw [smul_comm (u⁻¹ : Rˣ) (χ g : R)]

theorem normalized_at_normalizer (hc : EquivariantOn χ H c) (γ : G) (u : Rˣ) :
    normalizedCocycle γ c u γ = 0 := by
  simp [normalizedCocycle, commutator_at_normalizer hc]

theorem normalized_restrict (hc : EquivariantOn χ H c)
    (hcomm : ∀ g k : G, ⁅g, k⁆ ∈ H) (γ : G) (u : Rˣ)
    (hu : (u : R) = (χ γ : R) - 1) {h : G} (hh : h ∈ H) :
    normalizedCocycle γ c u h = c h := by
  rw [normalizedCocycle, commutator_restrict hc hcomm γ hh, ← hu]
  simp [Units.smul_def, smul_smul, ← Units.val_mul]

lemma character_commutator (χ : G →* Rˣ) (g k : G) : χ ⁅g, k⁆ = 1 := by
  rw [map_commutatorElement, commutatorElement_eq_one_iff_commute]
  exact Commute.all _ _

/-- Any normalized cocycle extending `c` is forced by its values on commutators.
This proves uniqueness without assuming that `G/H` is finite or cyclic. -/
theorem normalized_unique (hcomm : ∀ g k : G, ⁅g, k⁆ ∈ H)
    (γ : G) (u : Rˣ) (hu : (u : R) = (χ γ : R) - 1)
    {b : G → M} (hb : IsCocycle χ b) (hbγ : b γ = 0)
    (hbc : ∀ h : G, h ∈ H → b h = c h) : b = normalizedCocycle γ c u := by
  funext g
  have hgroup : γ * g = ⁅γ, g⁆ * (g * γ) := by
    simp [commutatorElement_def, mul_assoc]
  have hrelation := congrArg b hgroup
  rw [hb γ g, hb ⁅γ, g⁆ (g * γ), hb g γ, hbγ,
    character_commutator χ γ g, hbc _ (hcomm γ g)] at hrelation
  simp only [zero_add, Units.val_one, one_smul, smul_zero, add_zero] at hrelation
  have hscaled : (u : R) • b g = c ⁅γ, g⁆ := by
    rw [hu, sub_smul, one_smul, sub_eq_iff_eq_add]
    exact hrelation
  calc
    b g = (u⁻¹ : Rˣ) • ((u : R) • b g) := by
      simp [Units.smul_def, smul_smul, ← Units.val_mul]
    _ = normalizedCocycle γ c u g := by rw [hscaled]; rfl

/-- The complete normalized descent statement. -/
theorem existsUnique_normalized_extension (hc : EquivariantOn χ H c)
    (hcomm : ∀ g k : G, ⁅g, k⁆ ∈ H) (γ : G) (u : Rˣ)
    (hu : (u : R) = (χ γ : R) - 1) :
    ∃! b : G → M, IsCocycle χ b ∧ b γ = 0 ∧ ∀ h : G, h ∈ H → b h = c h := by
  refine ⟨normalizedCocycle γ c u, ?_, ?_⟩
  · exact ⟨normalized_isCocycle hc hcomm γ u, normalized_at_normalizer hc γ u,
      fun h hh ↦ normalized_restrict hc hcomm γ u hu hh⟩
  · intro b hb
    exact normalized_unique hcomm γ u hu hb.1 hb.2.1 hb.2.2

#print axioms commutator_isCocycle
#print axioms commutator_restrict
#print axioms existsUnique_normalized_extension

end CommutatorDescent
