import New.Reduction.Lattices.ColengthSelectedMinor
import New.UpperBound.ElementaryDivisors.ElementaryDivisorTheorem

/-!
# Finite colength certificates for the original edge Hecke operator
-/

noncomputable section

namespace New.FrobeniusCycle

open Matrix Finset Submodule
open scoped Classical Pointwise

variable {N k r : ℕ} {W O : Type} [NeZero N] [CommRing W] [IsLocalRing W]
  [CommRing O] {X I H : Type} [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I]
  [Fintype H] [DecidableEq H] [Fintype (ParahoricCosets W k r)]

/-- The original edge Hecke operator in the finite class and weight
coordinates. -/
def edgeHeckeMatrix (T : FrobeniusCycle N W O) (n : ℕ) (J : I ≃ Exponents N k n × H)
    (𝓔 : EdgeCoordinates W O k r X H) : Matrix (X × I) (X × I) O :=
  let e := LinearEquiv.curry O O X I
  (e.symm.toLinearMap ∘ₗ T.edgeHeckeOperator n J 𝓔 ∘ₗ e.toLinearMap).toMatrix'

theorem edgeHeckeMatrix_mulVec (T : FrobeniusCycle N W O) (n : ℕ)
    (J : I ≃ Exponents N k n × H) (𝓔 : EdgeCoordinates W O k r X H) (v : X × I → O) :
    T.edgeHeckeMatrix n J 𝓔 *ᵥ v = fun a ↦ T.edgeHeckeOperator n J 𝓔 (fun x i ↦ v (x,i)) a.1 a.2 := by
  simp only [edgeHeckeMatrix, LinearMap.toMatrix'_mulVec]
  rfl

/-- Each entry is the finite sum of precisely the original edges with
the prescribed origin. The diagonal scaling in this formula uses
natural powers of the prime. -/
theorem edgeHeckeMatrix_apply (T : FrobeniusCycle N W O) (n : ℕ)
    (J : I ≃ Exponents N k n × H) (𝓔 : EdgeCoordinates W O k r X H)
    (x y : X) (i j : I) :
    T.edgeHeckeMatrix n J 𝓔 (x,i) (y,j) =
      ∑ b : ParahoricCosets W k r, if 𝓔.origin (x,b) = y then
        𝓔.transition (x,b) (J i).2 (J j).2 *
          (T.letterRep n (𝓔.originBasisChange (x,b)) * T.depthPower k n r *
            T.letterRep n (𝓔.terminusBasisChange b)) (J j).1 (J i).1 else 0 := by
  rw [edgeHeckeMatrix, LinearMap.toMatrix'_apply]
  change T.edgeHeckeOperator n J 𝓔 (fun z l ↦ (Pi.single (y,j) (1 : O) : X × I → O) (z,l)) x i = _
  rw [edgeHeckeOperator_apply]
  refine sum_congr rfl fun b _ ↦ ?_
  by_cases h : 𝓔.origin (x,b) = y
  · simp [Pi.single_apply, Prod.mk.injEq, h, mul_ite]
  · simp [Prod.mk.injEq, h]

variable [IsDomain O] [ValuationRing O] {M : Type} [AddCommGroup M] [Module O M]

/-- The original colength bound for the intertwining operator is
equivalent to a selected minor of the actual augmented edge matrix. -/
theorem isOntoUpToColength_iff_edge_selected_minor (T : FrobeniusCycle N W O) (n : ℕ)
    (J : I ≃ Exponents N k n × H) (𝓔 : EdgeCoordinates W O k r X H)
    (f : (X → I → O) →ₗ[O] M) (hf : Function.Injective f) (Y : Module.End O M)
    (hY : Y ∘ₗ f = f ∘ₗ T.edgeHeckeOperator n J 𝓔) (m : ℕ) (c : ℝ) :
    IsOntoUpToColength (T.p : O) f.range m Y c ↔
      ∃ l : ℕ, l ≤ c ∧ ∃ s : X × I → (X × I) ⊕ (X × I),
        ((colengthAugmentedMatrix (T.edgeHeckeMatrix n J 𝓔) ((T.p : O)^m)).submatrix id s).det ∣
          (T.p : O)^l := by
  let e := LinearEquiv.curry O O X I
  let g := f ∘ₗ e.toLinearMap
  have hg : Function.Injective g := hf.comp e.injective
  have hRange : g.range = f.range := by
    rw [show g = f ∘ₗ e.toLinearMap from rfl, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top]
  have hMatrix : Y ∘ₗ g = g ∘ₗ (T.edgeHeckeMatrix n J 𝓔).mulVecLin := by
    apply LinearMap.ext
    intro v
    change Y (f (e v)) = f (e (T.edgeHeckeMatrix n J 𝓔 *ᵥ v))
    rw [T.edgeHeckeMatrix_mulVec]
    exact LinearMap.congr_fun hY _
  have hKeep : f.range.map Y ≤ f.range := by
    rintro _ ⟨_, ⟨F, rfl⟩, rfl⟩
    exact ⟨T.edgeHeckeOperator n J 𝓔 F, (LinearMap.congr_fun hY F).symm⟩
  simp only [IsOntoUpToColength, hKeep, true_and]
  apply exists_congr
  intro l
  rw [← hRange, colengthDvd_intertwined_iff_exists_selected_minor _ g hg Y hMatrix]

/-- The elementary-divisor estimate produces a certificate using
only columns of the literal edge operator and the modulus columns. -/
theorem elementary_divisors_exists_edge_selected_minor [CharZero O] (T : FrobeniusCycle N W O)
    (hp : ¬IsUnit (T.p : O)) {n m : ℕ} {θ : ℝ} (hLarge : T.IsLargeDegree k n r θ)
    (J : I ≃ Exponents N k n × H) (𝓔 : EdgeCoordinates W O k r X H)
    (f : (X → I → O) →ₗ[O] M) (hf : Function.Injective f) (Y : Module.End O M)
    (hY : Y ∘ₗ f = f ∘ₗ T.edgeHeckeOperator n J 𝓔) :
    ∃ l : ℕ, l ≤ (3 * T.divisorConstant k n r + θ * m) * (Nat.card X * Nat.card I) ∧
      ∃ s : X × I → (X × I) ⊕ (X × I),
        ((colengthAugmentedMatrix (T.edgeHeckeMatrix n J 𝓔) ((T.p : O)^m)).submatrix id s).det ∣
          (T.p : O)^l :=
  (T.isOntoUpToColength_iff_edge_selected_minor n J 𝓔 f hf Y hY m _).1
    (T.elementary_divisors hp hLarge J 𝓔 f hY m)

end New.FrobeniusCycle
