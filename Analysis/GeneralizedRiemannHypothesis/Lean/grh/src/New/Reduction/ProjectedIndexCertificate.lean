import New.Reduction.ShortAndEnough

/-!
# The carrying matrix for one original projected source family

The same matrix provided by the source colength acts on the projected
family. Its determinant divides the original power of the prime and
it satisfies the target condition for all allowed twists.
-/

noncomputable section

namespace New.Data

open Finset Module

set_option autoImplicit false
set_option maxHeartbeats 620000

variable {P : Parameters} (D : Data P)

/-- Retain the actual determinant divisibility in the local source
colength, through the original projection and rounded gain. -/
theorem exists_projectedPoincare_local_index_certificate {n : ℕ}
    (ι : PrimePadicIso) (s : D.chosenGL) (φ : Fin n → D.ramifiedSourceForms)
    (hφ : ∀ j, φ j ∈ D.integralRamified) :
    ∃ (e : ℕ) (u : Matrix (Fin n) (Fin n) ι.integers),
      (e : ℝ) ≤ (D.allowedLoss ι.prime / 2) * finrank ℂ D.SourceForm ∧
      u.det ∣ ((ι.prime : ℕ) : ι.integers)^e ∧
      ∀ i, ∑ j : Fin n, u i j • D.projectedPoincare s (φ j) ∈
        D.targetLattice.scaledIntegralVectors ι (D.gainExponent ι.prime) := by
  let : Fact (Nat.Prime ι.prime) := ⟨ι.prime.prop⟩
  let : PadicPlace ι.prime := ι.place
  obtain ⟨e, S, he, hIndex, hGauge⟩ := exists_colengthDvd_gaugeLe_compositeLift (D := D) (p := ι.prime)
  let C := D.ramifiedSourceForms.subtype.restrictScalars ι.integers
  let A := (D.projectedPoincare s).restrictScalars ι.integers
  obtain ⟨u, hu, hS⟩ := hIndex n (fun j ↦ (φ j : D.SourceForm)) fun j ↦ hφ j ι
  refine ⟨e, u, he, hu, fun i ↦ ?_⟩
  let ψ : D.ramifiedSourceForms := ∑ j : Fin n, u i j • φ j
  have hψ : (ψ : D.SourceForm) ∈ S := by
    change C (∑ j : Fin n, u i j • φ j) ∈ S
    simpa only [map_sum, map_smul] using (show
      (∑ j : Fin n, u i j • C (φ j)) ∈ S from hS i)
  have mem : A ψ ∈ D.targetLattice.scaledIntegralVectors ι (D.gainExponent ι.prime) :=
    D.projectedPoincare_mem_integralVectors s fun ϑ Ψ hΨ hQ ↦ hGauge ϑ Ψ hΨ hQ ψ hψ ψ.prop
  change (∑ j : Fin n, u i j • A (φ j)) ∈ _
  simpa only [ψ, map_sum, map_smul] using mem

end New.Data

end
