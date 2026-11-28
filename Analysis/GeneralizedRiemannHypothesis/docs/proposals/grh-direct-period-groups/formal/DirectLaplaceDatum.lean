import New.Appendix.DiscreteSeries.Periods
import New.Appendix.DiscreteSeries.Positions

/-!
A proposed constructor for the period-group refactor. It only imports the
analytic period theorem and the algebraic identities for a stationary position.
This file is a port candidate. It has not been elaborated with the pinned
toolchain. The concrete diagonal witnesses at the two applications are given
in the report.
-/

open Matrix ComplexConjugate

namespace New.DiscreteSeries

variable {n m X S : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
  [Fintype X] [DecidableEq X] [Group S] {ε : n → ℤˣ} {η : m → ℤˣ}
  {l : HCParam ε} {k : HCParam η} {M M' d : ℕ} {e : X ⊕ Fin M ≃ n}
  {e' : X ⊕ Fin M' ≃ m} {v : Matrix n (Fin (d + 1)) ℂ} {i₀ : Matrix n m ℂ}

/-- Assemble the datum of Laplace's method on the integrating group itself. -/
theorem IsStationary.isLaplaceDatum_onGroup {j : S →* USign ε × USign η}
    {σ : S → ℂ} {B : ℝ} (hP : IsStationary l k e e' d v i₀)
    (hl : IsSteep l B e)
    (hX : ∀ x : X, η (e' (Sum.inl x)) = 1 ∧ k.lowestKType (e' (Sum.inl x)) = 0)
    (hk : ∀ i i' : m, 0 ≤ k.lowestKType i ∧ (η i ≠ η i' → k.lowestKType i ≤ 3 * B))
    (hL : ∀ s : S, LowersFlag d v (subOnePair j s).1 (σ s))
    (hI : ∀ s : S, InducesOn d v i₀ (subOnePair j s).1 (subOnePair j s).2)
    (hdiag : ∀ u ∈ unitaryGroup X ℂ, ∃ s : S,
      subOnePair j s =
        (inclMatrix ℂ (e ∘ Sum.inl) * (u - 1) * (inclMatrix ℂ (e ∘ Sum.inl))ᴴ,
         inclMatrix ℂ (e' ∘ Sum.inl) * (u - 1) * (inclMatrix ℂ (e' ∘ Sum.inl))ᴴ)) :
    IsLaplaceDatum l k j (e' ∘ Sum.inl) B e (fun s ↦ σ s - conj (σ s)) := by
  have hmul (s t : S) : σ (s * t) = σ s + σ t := by
    apply hP.lowersFlag_unique (hL (s * t))
    simpa only [subOnePair, map_mul] using (hL s).mul (hL t)
  have hinv (s : S) : σ s⁻¹ = -σ s :=
    (MonoidHom.mk' (Multiplicative.ofAdd ∘ σ) hmul).map_inv s
  have hadj (s : S) :
      LowersFlag d v (formAdjoint ε ε (subOnePair j s).1) (-σ s) := by
    simpa only [subOnePair, formAdjoint_sub_one, map_inv, hinv] using hL s⁻¹
  refine
    { toIsSteep := hl
      phase_eq := fun s ↦ ?_
      trace_eq := fun s ↦ hP.trace_eq (hL s) (hI s) (hadj s)
      phase_mul := fun s t ↦ by rw [hmul, map_add, add_sub_add_comm]
      re_phase_eq_zero := fun s ↦ by simp
      sign_weight_right := hX
      weight_nonneg_and_le := hk
      exists_diagonal := hdiag }
  simpa only [map_neg, sub_eq_add_neg] using hP.phase_eq (hL s) (hI s) (hadj s)

end New.DiscreteSeries
