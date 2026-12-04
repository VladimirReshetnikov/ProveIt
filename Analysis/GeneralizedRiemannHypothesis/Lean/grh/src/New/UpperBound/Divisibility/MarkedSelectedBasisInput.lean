import New.UpperBound.Divisibility.MarkedPackedSmithInput

/-! The original elementary-divisor bound supplies the selected marked Smith input. -/

noncomputable section

namespace New.Data

open Matrix Padic NumberField IntermediateField Polynomial
open scoped BigOperators Polynomial

set_option autoImplicit false
set_option maxHeartbeats 630000

variable {P : Parameters} {D : Data P} {p : ℕ} [Fact p.Prime] [PadicPlace p]
  {Λ : Finset (FinPlace D.E)} {l : FinPlace D.E}
  {X I M : Type} [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I]
  [AddCommGroup M] [Module embValRing M]
  {N k r n j : ℕ} [NeZero N] {Q : D.Φ → Prop} [DecidablePred Q]
  [Fintype (ParahoricCosets (l.valuationSubringAtPrime D.E) k r)]

/-- Choose the actual augmented edge minor by the original
elementary-divisor bound and retain its original budget through
the marked Smith and prescribed monic presentations. -/
theorem IsMarked.exists_selected_edge_basis_input (mark : D.IsMarked Λ) (hl : l ∈ Λ)
    (T : FrobeniusCycle N (l.valuationSubringAtPrime D.E) embValRing)
    (prime : T.p = p) {θ : ℝ} (hLarge : T.IsLargeDegree k n r θ)
    (J : I ≃ Exponents N k n × WeylIndex (D.X 0) (fun τ : {τ : D.Φ // ¬Q τ} ↦ D.columnCount τ))
    (𝓔 : EdgeCoordinates (l.valuationSubringAtPrime D.E) embValRing k r X
      (WeylIndex (D.X 0) (fun τ : {τ : D.Φ // ¬Q τ} ↦ D.columnCount τ)))
    (hField : ∀ i j, (T.edgeHeckeMatrix n J 𝓔 i j : ℂ) ∈ normalClosure ℚ D.E ℂ)
    (f : (X → I → embValRing) →ₗ[embValRing] M)
    (injective : Function.Injective f) (Y : Module.End embValRing M)
    (hY : Y ∘ₗ f = f ∘ₗ T.edgeHeckeOperator n J 𝓔)
    (u : (ZMod D.q₁)ˣ) (hu : (u : ZMod D.q₁) = -(p : ZMod D.q₁)) (W : ℕ)
    (irred : Irreducible (Polynomial.X^(orderOf u) + ∑ i ∈ Finset.range (orderOf u),
      monomial i (((W / p^i) % p : ℕ) : ZMod p))) :
    let m := Fintype.card (X × I)
    let index := Fintype.equivFin (X × I)
    let d := orderOf u
    ∃ e : ℕ, e ≤ (3 * T.divisorConstant k n r + θ * j) * (Nat.card X * Nat.card I) ∧
      ∃ s : X × I → (X × I) ⊕ (X × I),
        let A := Matrix.submatrix
          ((colengthAugmentedMatrix (T.edgeHeckeMatrix n J 𝓔) ((p : embValRing)^j)).submatrix id s)
          index.symm index.symm
        ∃ σ : D.E →+* PadicAlgCl p, placeOfEmb σ = l ∧
          let L := adjoin ℚ_[p] (Set.range σ)
          let O := integralClosure ℤ_[p] L
          ∃ B : Matrix (Fin m) (Fin m) O,
            (∀ i c, padicIntegralClosureMap L (B i c) = ιₚ (A i c : ℂ)) ∧
            ∃ (g : (Matrix (Fin m) (Fin m) O)ˣ) (E : Fin m → ℕ), (∑ t, E t) ≤ e ∧
              (∀ x : Fin m → O, x ∈ B.mulVecLin.range ↔
                ∀ t, (p : O)^(E t) ∣ (g⁻¹.val *ᵥ x) t) ∧
              Nonempty (IsAdjoinRootMonic O (padicDigitMonicPolynomial (p := p) d W)) := by
  intro m index d
  have nonunit : ¬IsUnit (T.p : embValRing) := by
    simpa only [prime] using (not_isUnit_natCast_embValRing (p := p))
  obtain ⟨e, budget, s, hs⟩ :=
    T.elementary_divisors_exists_edge_selected_minor (m := j) nonunit hLarge J 𝓔 f injective Y hY
  refine ⟨e, budget, s, ?_⟩
  let A₀ := (colengthAugmentedMatrix (T.edgeHeckeMatrix n J 𝓔) ((p : embValRing)^j)).submatrix id s
  let A := A₀.submatrix index.symm index.symm
  have detBound : A.det ∣ (p : embValRing)^e := by
    rw [show A = A₀.submatrix index.symm index.symm from rfl, det_submatrix_equiv_self]
    simpa only [prime] using hs
  have field (i c : Fin m) : (A i c : ℂ) ∈ normalClosure ℚ D.E ℂ := by
    let i₀ := index.symm i
    let c₀ := index.symm c
    cases hc : s c₀ with
    | inl b => simpa [A, A₀, colengthAugmentedMatrix, i₀, c₀, hc] using hField i₀ b
    | inr b =>
      by_cases eq : i₀ = b
      · simpa [A, A₀, colengthAugmentedMatrix, i₀, c₀, hc, eq, smul_eq_mul] using
          (pow_mem ((normalClosure ℚ D.E ℂ).natCast_mem p) j)
      · simp [A, A₀, colengthAugmentedMatrix, i₀, c₀, hc, Matrix.one_apply_ne eq]
  exact mark.exists_source_packed_smith_basis hl A field e detBound u hu W irred

end New.Data

end
