import Lib.CM.FiniteTorsionJetOrbit
import Lib.CM.FiniteCurveJetLocalField
import Lib.General.Geometry.FiniteComplexOrbitField

/-!
# A bounded coefficient field for finite torsion theta prefixes

The common pair of lattice residues bounds the simultaneous Galois
orbit over the curve parameter field. This gives a degree bound
independent of both the Taylor cutoff and the size of the shift list.
-/

noncomputable section

namespace New.CMLattice

open NumberField IntermediateField Module ComplexConjugate

variable {d : ℕ} [PrimeSevenModEight d] (C : CMLattice d)

/-- All the finite prefixes of the chosen torsion translates share one
coefficient field of the asserted degree over the quadratic CM field. -/
theorem exists_torsionTheta_coefficientField (Ω : ℂ)
    (hΛ : ∀ {z : ℂ}, z ∈ C.latticeModule ↔ ∃ a ∈ quadInt d, Ω * a = z)
    (S : Finset (QuadField d)) (N : ℕ) (hN : 0 < N)
    (hS : ∀ s ∈ S, (N : ℂ) * (s : ℂ) ∈ quadInt d) (B : ℕ) :
    ∃ L : IntermediateField (QuadField d) ℂ, Module.Finite (QuadField d) L ∧
      finrank (QuadField d) L ≤
        (12 * Fintype.card (ClassGroup (𝓞 (QuadField d)))) * (2*N^2)^2 ∧
      ∀ s ∈ S, ∀ i < B,
        PowerSeries.coeff i (taylorAtZero (C.twistedTranslate 1 (s * Ω) C.θ)) ∈ L := by
  classical
  let K := QuadField d
  let A := K⟮C.a₁⟯
  have : FiniteDimensional K A := IntermediateField.adjoin.finiteDimensional C.isIntegral_curveParameter
  have : Countable K := (Module.finBasis ℚ K).equivFun.injective.countable
  have : Countable A := (Module.finBasis K A).equivFun.injective.countable
  let I := (↥S) × Fin B
  let R := Fin (2*N^2) × Fin (2*N^2)
  let x (t : I) : ℂ := PowerSeries.coeff t.2.val
    (taylorAtZero (C.twistedTranslate 1 (t.1.val * Ω) C.θ))
  let y (r : R) (t : I) : ℂ := PowerSeries.coeff t.2.val
    (taylorAtZero (C.twistedTranslate 1 (t.1.val * C.periodResidueRepresentative r.1 r.2) C.θ))
  have cover (σ : Gal(ℂ/A)) : ∃ r, ∀ t, σ (x t) = y r t := by
    have fix : (σ.restrictScalars K) C.a₁ = C.a₁ := σ.commutes (AdjoinSimple.gen K C.a₁)
    obtain ⟨a, b, h⟩ :=
      C.torsionTheta_galois_period_residue Ω hΛ S N hN hS (σ.restrictScalars K) fix
    refine ⟨(a, b), fun t => ?_⟩
    have eq := congrArg (PowerSeries.coeff t.2.val) (h t.1.val t.1.property)
    rw [taylorVia, PowerSeries.coeff_map] at eq
    exact eq
  obtain ⟨E, hE, hDim, hmem⟩ := exists_coefficientField_of_covered_finite_orbit x y cover
  let L := E.restrictScalars K
  have finite : Module.Finite K E := Module.Finite.trans A E
  have hBase : finrank K A ≤ 12 * Fintype.card (ClassGroup (𝓞 (QuadField d))) := by
    rw [IntermediateField.adjoin.finrank C.isIntegral_curveParameter]
    exact C.natDegree_minpoly_curveParameter_le
  refine ⟨L, finite, ?_, fun s hs i hi => hmem (⟨s, hs⟩, ⟨i, hi⟩)⟩
  change finrank K E ≤ _
  rw [← Module.finrank_mul_finrank K A E]
  exact Nat.mul_le_mul hBase (by simpa only [R, Fintype.card_prod, Fintype.card_fin, pow_two] using hDim)

/-- The same bound transfers to the actual chosen local embedding. -/
theorem exists_torsionTheta_localCoefficientField {p : ℕ} [Fact p.Prime] [PadicPlace p] (Ω : ℂ)
    (hΛ : ∀ {z : ℂ}, z ∈ C.latticeModule ↔ ∃ a ∈ quadInt d, Ω * a = z)
    (S : Finset (QuadField d)) (N : ℕ) (hN : 0 < N)
    (hS : ∀ s ∈ S, (N : ℂ) * (s : ℂ) ∈ quadInt d) (B : ℕ) :
    ∃ E : IntermediateField ℚ_[p] ℂ_[p], Module.Finite ℚ_[p] E ∧
      finrank ℚ_[p] E ≤ (24 * Fintype.card (ClassGroup (𝓞 (QuadField d)))) * (2*N^2)^2 ∧
      ∀ s ∈ S, ∀ i < B,
        PowerSeries.coeff i (taylorVia ιₚ (C.twistedTranslate 1 (s * Ω) C.θ)) ∈ E := by
  obtain ⟨L, finite, degree, coeff⟩ := C.exists_torsionTheta_coefficientField Ω hΛ S N hN hS B
  have : Module.Finite ℚ L := Module.Finite.trans (QuadField d) L
  let f := ιₚ.comp (algebraMap L ℂ)
  obtain ⟨E, hE, hDim, hCoe⟩ := exists_local_field_of_finite_rational_field (p := p) f
  have dL : finrank ℚ L ≤ (24 * Fintype.card (ClassGroup (𝓞 (QuadField d)))) * (2*N^2)^2 := by
    rw [← Module.finrank_mul_finrank ℚ (QuadField d) L, QuadField.finrank_eq_two,
      show 24 * Fintype.card (ClassGroup (𝓞 (QuadField d))) =
        2 * (12 * Fintype.card (ClassGroup (𝓞 (QuadField d)))) from by omega, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ degree
  refine ⟨E, hE, hDim.trans dL, fun s hs i hi => ?_⟩
  simpa only [f, taylorVia, PowerSeries.coeff_map, RingHom.comp_apply, IntermediateField.algebraMap_apply]
    using hCoe ⟨_, coeff s hs i hi⟩

end New.CMLattice

end
