import MaskedAverages
import Mathlib.Topology.LocallyConstant.Algebra
import Mathlib.Topology.Algebra.Support
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Isomorphisms

/-! Application on the actual carrier used by ProveIt's TestFunction.
For T = New.TestFunction X, the membership characterization below is Iff.rfl.
Taking X to be a closed locus gives its intrinsic test-function space. -/
namespace CompactLocalization

open Set Finset Function

variable {X : Type*} [TopologicalSpace X]
variable (T : Submodule ℂ (X → ℂ))
variable (hT : ∀ f, f ∈ T ↔ IsLocallyConstant f ∧ HasCompactSupport f ∧ support f ⊆ Set.univ)

/-- Pulling a test back along a homeomorphism preserves membership. -/
def pullTest (g : X ≃ₜ X) (f : T) : T :=
  ⟨f.val ∘ g, (hT _).mpr ⟨((hT _).mp f.property).1.comp_continuous g.continuous,
    ((hT _).mp f.property).2.1.comp_isClosedEmbedding g.isClosedEmbedding, subset_univ _⟩⟩

/-- A relatively clopen mask preserves the test space, including when
the patch itself is noncompact. -/
noncomputable def maskTest {S : Set X} (hS : IsClopen S) (f : T) : T :=
  ⟨(LocallyConstant.charFn ℂ hS : X → ℂ) * f.val,
    (hT _).mpr ⟨(LocallyConstant.charFn ℂ hS).isLocallyConstant.mul ((hT _).mp f.property).1,
      ((hT _).mp f.property).2.1.mul_left, subset_univ _⟩⟩

variable {K U : Type*} [Fintype K] [Fintype U] [Nonempty U]

/-- Localization for a K-invariant test and a clopen patch. The assumptions
are finite-orbit statements on the underlying topological space. The
invariant functional acts only on compactly supported locally constant tests. -/
theorem test_eq_zero_of_one_patch (L : T →ₗ[ℂ] ℂ) (g : K → X ≃ₜ X)
    (h : U → X ≃ₜ X) {S : Set X} (hS : IsClopen S) (f : T) {c : ℂ} (hc : c ≠ 0)
    (hcover : ∀ x, (f : X → ℂ) x ≠ 0 →
      (∑ k, (LocallyConstant.charFn ℂ hS : X → ℂ) (g k x)) = c)
    (hglobal : ∀ k w, L (pullTest T hT (g k) w) = L w)
    (hlocal : ∀ u w, L (pullTest T hT (h u) w) = L w)
    (hfixed : ∀ k x, (f : X → ℂ) (g k x) = f.val x)
    (hstable : ∀ u x, h u x ∈ S ↔ x ∈ S)
    (hvan : ∀ x ∈ S, (∑ u, f.val (h u x)) = 0) : L f = 0 := by
  classical
  let m := (LocallyConstant.charFn ℂ hS : X → ℂ)
  have hsum : (∑ u, (fun y ↦ m y * f.val y) ∘ h u) = 0 := by
    apply masked_translate_sum_zero (fun u x ↦ h u x)
    · intro u x
      simp only [m, LocallyConstant.coe_charFn, Set.indicator_apply, Pi.one_apply, hstable]
    · intro x hm
      apply hvan x
      by_contra hx
      exact hm (by simp [m, LocallyConstant.coe_charFn, Set.indicator_of_notMem hx])
  apply vanish_on_test_space L (fun k ↦ pullTest T hT (g k)) (fun u ↦ pullTest T hT (h u))
    f (fun _ : K ↦ maskTest T hT hS f) hc hglobal hlocal
  · apply Subtype.ext
    funext x
    change (∑ k, (pullTest T hT (g k) (maskTest T hT hS f) : T)).val x = (c • f).val x
    simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
    change (∑ k, m (g k x) * f.val (g k x)) = c * f.val x
    simp only [hfixed, ← Finset.sum_mul]
    by_cases hx : f.val x = 0
    · simp [hx]
    · rw [hcover x hx]
  · intro k
    apply Subtype.ext
    funext x
    simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_zero, Pi.zero_apply]
    change (∑ u : U, m (h u x) * f.val (h u x)) = 0
    simpa only [Finset.sum_apply, Function.comp_apply, Pi.zero_apply] using congrFun hsum x

/-- A supported invariant functional descends through restriction to a
closed locus, preserving every pullback which commutes with restriction. The
surjectivity hypothesis is the repository's test-function extension theorem. -/
theorem descend_invariant {V W J : Type*} [AddCommGroup V] [AddCommGroup W]
    [Module ℂ V] [Module ℂ W] (restrict : V →ₗ[ℂ] W) (onto : Surjective restrict)
    (L : V →ₗ[ℂ] ℂ) (supported : restrict.ker ≤ L.ker)
    (up : J → V → V) (down : J → W → W)
    (comm : ∀ j v, restrict (up j v) = down j (restrict v))
    (invariant : ∀ j v, L (up j v) = L v) :
    ∃ l : W →ₗ[ℂ] ℂ, (∀ v, l (restrict v) = L v) ∧ ∀ j w, l (down j w) = l w := by
  let l : W →ₗ[ℂ] ℂ := (restrict.liftOfSurjective onto) ⟨L, supported⟩
  have heq (v : V) : l (restrict v) = L v := LinearMap.equivOfSurjective_apply onto supported
  refine ⟨l, heq, fun j w ↦ ?_⟩
  obtain ⟨v, rfl⟩ := onto w
  rw [← comm, heq, heq, invariant]

end CompactLocalization
