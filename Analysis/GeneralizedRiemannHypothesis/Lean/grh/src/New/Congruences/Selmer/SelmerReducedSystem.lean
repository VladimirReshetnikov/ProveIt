import New.Congruences.Selmer.OneSystem
import New.Congruences.Selmer.FiniteReducedRows

/-!
# Finite rows at the actual Selmer specialization
-/

noncomputable section

namespace New.Selmer

open Matrix MvPolynomial

set_option autoImplicit false
set_option maxHeartbeats 420000

variable {E n σ O : Type} [Field E] [EmbeddedNumberField E] [Fintype n]
  [DecidableEq n] [Fintype σ] [CommRing O] {q ℓ M : ℕ} [NeZero ℓ]
  {S : Set (FinPlace E)} {h : σ → Gal(Ω/E) →* Multiplicative (ZMod q)}
  {ρ : Gal(Ω/E) →* Matrix n n O}

/-- At a point over a finite auxiliary prime-power quotient, the
entire original Selmer kernel is computed by the distinct evaluated
rows. The matrix retains exactly the rows of the original system. -/
theorem exists_finite_reduced_selmer_system (hChar : ∀ j : σ, IsLocallyConstant (h j))
    (hρ : IsLocallyConstant (reduceModPow ℓ M ρ)) (hS : S.Finite)
    (L : Set (Gal(Ω/E) →₀ Matrix n n O)) :
    ∃ (r k : Type) (_ : Fintype k) (A : Matrix r k (MvPolynomial σ O)),
      ∀ (O' : Type) [CommRing O'] [Finite (QuotSpan (ℓ ^ M : O'))]
        (e : O →+* O') (x : σ → O'),
        let Q := QuotSpan (ℓ ^ M : O')
        let reduced := (A.map (eval₂Hom e x)).map (algebraMap O' Q)
        Nat.card (finiteReducedRows reduced) ≤ Nat.card Q ^ Fintype.card k ∧
        Nonempty (selmerAtPoint ℓ M h ρ S L e x ≃ₗ[O']
          (matrixKernel (finiteReducedRowMatrix reduced) Q).restrictScalars O') := by
  obtain ⟨r, k, fintype, A, original⟩ := exists_matrix_selmerAtPoint_equiv hChar hρ hS L
  refine ⟨r, k, fintype, A, ?_⟩
  intro O' _ _ e x
  dsimp only
  refine ⟨card_finiteReducedRows_le _, ?_⟩
  obtain ⟨equiv⟩ := original O' e x
  exact ⟨equiv.trans (LinearEquiv.ofEq _ _ (matrixKernel_finiteReducedRowMatrix_map _))⟩

end New.Selmer

end
