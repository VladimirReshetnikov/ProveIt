import New.Reduction.Lattices.ColengthSmithPrimePowers
import New.UpperBound.Divisibility.MarkedPadicPowerBasisInput

/-! The exact selected edge matrix has its Smith restrictions in the marked source field. -/

noncomputable section

namespace New.Data

open Module Padic NumberField IntermediateField Matrix
open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 760000

variable {P : Parameters} {D : Data P} {p : ℕ} [Fact p.Prime] [PadicPlace p]
  {Λ : Finset (FinPlace D.E)} {l : FinPlace D.E}

private theorem normal_closure_eq_embedding_range (f : D.E →ₐ[ℚ] ℂ) :
    normalClosure ℚ D.E ℂ = f.fieldRange := by
  let : Normal ℚ f.fieldRange := Normal.of_algEquiv f.equivFieldRange
  refine le_antisymm (normalClosure_le_iff.2 ?_) f.fieldRange_le_normalClosure
  intro g
  let g' := g.comp f.equivFieldRange.symm.toAlgHom
  rw [← g'.fieldRange_of_normal]
  rintro _ ⟨x, rfl⟩
  exact ⟨f.equivFieldRange x, by simp [g']⟩

/-- A matrix of actual embedded source coefficients lifts to the
same marked and unramified field. Its Smith exponents respect the
original determinant budget. -/
theorem IsMarked.exists_source_smith_projection (mark : D.IsMarked Λ) (hl : l ∈ Λ)
    {I : Type*} [Fintype I] [DecidableEq I] (A : Matrix I I embValRing)
    (hField : ∀ i j, ((A i j : embValRing) : ℂ) ∈ normalClosure ℚ D.E ℂ)
    (e : ℕ) (detBound : A.det ∣ (p : embValRing)^e) :
    ∃ (σ : D.E →+* PadicAlgCl p), placeOfEmb σ = l ∧
      let L := adjoin ℚ_[p] (Set.range σ)
      let O := integralClosure ℤ_[p] L
      ∃ B : Matrix I I O,
        (∀ i j, padicIntegralClosureMap L (B i j) = ιₚ (A i j : ℂ)) ∧
        ∃ (g : (Matrix I I O)ˣ) (E : I → ℕ), (∑ j, E j) ≤ e ∧
          ∀ x : I → O, x ∈ B.mulVecLin.range ↔
            ∀ j, (p : O)^(E j) ∣ (g⁻¹.val *ᵥ x) j := by
  obtain ⟨τ, σ, hσ, hLift⟩ := mark.exists_algebraic_marked_embedding hl
  refine ⟨σ, hσ, ?_⟩
  let L := adjoin ℚ_[p] (Set.range σ)
  let O := integralClosure ℤ_[p] L
  let f := RingHom.equivRatAlgHom D.E ℂ (Φ τ)
  have coeff (i j : I) : ∃ a : D.E, (Φ τ) a = (A i j : ℂ) := by
    have h := hField i j
    rw [normal_closure_eq_embedding_range f] at h
    exact h
  choose a ha using coeff
  let z (i j : I) : L := ⟨σ (a i j), IntermediateField.subset_adjoin _ _ ⟨a i j, rfl⟩⟩
  have zRead (i j : I) : ((z i j : PadicAlgCl p) : ℂ_[p]) = ιₚ (A i j : ℂ) :=
    (hLift (a i j)).trans (congrArg ιₚ (ha i j))
  let B : Matrix I I O := fun i j => padicResidueRepresentative L (z i j) (by
    rw [zRead]
    exact (A i j).prop)
  have read (i j : I) : padicIntegralClosureMap L (B i j) = ιₚ (A i j : ℂ) := zRead i j
  refine ⟨B, read, ?_⟩
  let v := ιₚ.comp embValRing.subtype
  have mapped : B.map (padicIntegralClosureMap L) = A.map v := by
    ext i j
    exact read i j
  have sameDet : padicIntegralClosureMap L B.det = v A.det := by
    rw [RingHom.map_det, RingHom.map_det, show (padicIntegralClosureMap L).mapMatrix B = B.map _ from rfl,
      show v.mapMatrix A = A.map v from rfl, mapped]
  have integralOrder := (Valuation.integer.integers ((NormedField.valuation (K := ℂ_[p])).comap ιₚ))
  have hDet : B.det ∣ (p : O)^e := by
    apply (padicIntegralClosure_dvd_iff L _ _).2
    have h := integralOrder.dvd_iff_le.1 detBound
    change ‖v ((p : embValRing)^e)‖₊ ≤ ‖v A.det‖₊ at h
    have compare : ‖v ((p : embValRing)^e)‖ ≤ ‖v A.det‖ := by exact_mod_cast h
    simpa only [sameDet, map_pow, map_natCast] using compare
  let : ValuationRing O := ValuationRing.iff_dvd_total.2 ⟨fun x y => by
    rw [padicIntegralClosure_dvd_iff, padicIntegralClosure_dvd_iff]
    exact le_total _ _⟩
  have nonunit (x : O) : ¬IsUnit x ↔ (p : O) ∣ x :=
    mark.prime_dvd_iff_nonunit_generated_padic_field hl σ hσ x
  have pNonzero : (p : O) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  exact smith_prime_power_projection_of_det_dvd pNonzero ((nonunit _).2 dvd_rfl)
    (fun x hx => (nonunit x).1 hx) B e hDet

variable {X I : Type} [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I]
  {N k r n : ℕ} [NeZero N] {Q : D.Φ → Prop} [DecidablePred Q]
  [Fintype (ParahoricCosets (l.valuationSubringAtPrime D.E) k r)]

/-- Apply the marked Smith budget to the exact edge selection,
including columns from the original scalar identity block. -/
theorem IsMarked.exists_edge_selected_smith_projection (mark : D.IsMarked Λ) (hl : l ∈ Λ)
    (T : FrobeniusCycle N (l.valuationSubringAtPrime D.E) embValRing)
    (J : I ≃ Exponents N k n × WeylIndex (D.X 0) (fun τ : {τ : D.Φ // ¬Q τ} ↦ D.columnCount τ))
    (𝓔 : EdgeCoordinates (l.valuationSubringAtPrime D.E) embValRing k r X
      (WeylIndex (D.X 0) (fun τ : {τ : D.Φ // ¬Q τ} ↦ D.columnCount τ)))
    (hField : ∀ i j, (T.edgeHeckeMatrix n J 𝓔 i j : ℂ) ∈ normalClosure ℚ D.E ℂ)
    (s : X × I → (X × I) ⊕ (X × I)) (j e : ℕ)
    (detBound : ((colengthAugmentedMatrix (T.edgeHeckeMatrix n J 𝓔)
      ((p : embValRing)^j)).submatrix id s).det ∣ (p : embValRing)^e) :
    let A := (colengthAugmentedMatrix (T.edgeHeckeMatrix n J 𝓔) ((p : embValRing)^j)).submatrix id s
    ∃ (σ : D.E →+* PadicAlgCl p), placeOfEmb σ = l ∧
      let L := adjoin ℚ_[p] (Set.range σ)
      let O := integralClosure ℤ_[p] L
      ∃ B : Matrix (X × I) (X × I) O,
        (∀ i j, padicIntegralClosureMap L (B i j) = ιₚ (A i j : ℂ)) ∧
        ∃ (g : (Matrix (X × I) (X × I) O)ˣ) (E : X × I → ℕ), (∑ j, E j) ≤ e ∧
          ∀ x : X × I → O, x ∈ B.mulVecLin.range ↔
            ∀ j, (p : O)^(E j) ∣ (g⁻¹.val *ᵥ x) j := by
  intro A
  refine mark.exists_source_smith_projection hl A (fun i c => ?_) e detBound
  cases hs : s c with
  | inl b => simpa [A, colengthAugmentedMatrix, hs] using hField i b
  | inr b =>
    by_cases eq : i = b
    · subst b
      simpa [A, colengthAugmentedMatrix, hs, smul_eq_mul] using
        (pow_mem ((normalClosure ℚ D.E ℂ).natCast_mem p) j)
    · simp [A, colengthAugmentedMatrix, hs, Matrix.one_apply_ne eq]

end New.Data

end
