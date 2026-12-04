import New.UpperBound.Divisibility.EdgeColengthSelectedMinor
import New.UpperBound.Divisibility.MarkedEdgeMonicMinor
import New.UpperBound.Divisibility.MarkedEdgeSelectedPayment
import New.UpperBound.Divisibility.PadicMarkedSourceWords

/-! The original elementary-divisor estimate selects the exact
marked source rows and pays their determinant. -/

noncomputable section

namespace New.Data

open NumberField Matrix Padic Polynomial IntermediateField
open scoped BigOperators Polynomial

set_option autoImplicit false
set_option maxHeartbeats 820000

variable {P : Parameters} {D : Data P} {p : ℕ} [Fact p.Prime] [PadicPlace p]
  {V X I H M : Type} [CommRing V] [IsLocalRing V] [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I] [Fintype H] [DecidableEq H]
  [AddCommGroup M] [Module embValRing M]
  {N k r n j : ℕ} [NeZero N] {l : FinPlace D.E}
  [Fintype (ParahoricCosets V k r)]

private theorem augmented_selected_reindex {R T : Type*} [CommRing R] [DecidableEq T]
    {m : ℕ} (A : Matrix T T R) (a : R) (b : Fin m ≃ T) (s : T → T ⊕ T) :
    let s' := fun (i : Fin m) => Sum.map b.symm b.symm (s (b i))
    (colengthAugmentedMatrix (A.submatrix b b) a).submatrix id s' =
      ((colengthAugmentedMatrix A a).submatrix id s).submatrix b b := by
  intro s'
  ext u v
  cases hv : s (b v) with
  | inl c =>
    simp [s', colengthAugmentedMatrix, submatrix, hv]
  | inr c =>
    simp only [s', colengthAugmentedMatrix, submatrix_apply, id_eq, hv, Sum.map_inr, Sum.elim_inr,
      Matrix.smul_apply, Matrix.one_apply, b.eq_symm_apply]

/-- The selected marked input and payment, with the original
edge determinant budget and row addresses. -/
abbrev MarkedEdgePaidWords
    (T : FrobeniusCycle N V embValRing)
    (J : I ≃ Exponents N k n × H)
    (𝓔 : EdgeCoordinates V embValRing k r X H)
    (hLetter : ∀ s x, T.embedding s x ∈ D.integralSourceCoefficients (p := p))
    (hTransition : ∀ t i j, 𝓔.transition t i j ∈ D.integralSourceCoefficients (p := p))
    (θ : ℝ) (FWord : ℕ) : Prop :=
  let m := Fintype.card (X × I)
  let R := RawEdgeInput X (ParahoricCosets V k r) H N k
  let v := Fintype.card R
  let index := (Fintype.equivFin (X × I)).symm
  let rawIndex := Fintype.equivFin R
  let F := padicDigitMonicPolynomial (p := p) (orderOf (D.placeOfInt (-p))) FWord
  ∃ e : ℕ, e ≤ (3 * T.divisorConstant k n r + θ * j) * (Nat.card X * Nat.card I) ∧
    ∃ s : Fin m → Fin m ⊕ Fin m,
      ∃ (τ : D.Φ) (σ : D.E →+* PadicAlgCl p), placeOfEmb σ = l ∧
        ∃ hσ : ∀ x : D.E, (σ x : ℂ_[p]) = ιₚ ((Φ τ) x),
          let L := adjoin ℚ_[p] (Set.range σ)
          let O := integralClosure ℤ_[p] L
          ∃ basis : IsAdjoinRootMonic O F,
            let Q := Ideal.Quotient.mk (padicResidueIdeal L (e+1))
            let a := markedEdgeRawIntegrals τ σ hσ T 𝓔 hLetter hTransition
            let rawWord := padicMonicRawWord L basis (e+1) (a ∘ rawIndex.symm)
            let read := fun u ↦ readPadicMonicWordRow L basis (e+1) rawWord (F.natDegree*(rawIndex u).val)
            let A := (colengthAugmentedMatrix ((T.edgeHeckeMatrix n J 𝓔).submatrix index index)
              ((p : embValRing)^j)).submatrix id s
            let B := (colengthAugmentedMatrix (edgeMatrixFromRaw T J 𝓔 index a)
              ((p : O)^j)).submatrix id s
            let C := (colengthAugmentedMatrix (edgeMatrixFromRaw T J 𝓔 index read)
              ((p : PadicResidueQuotient L (e+1))^j)).submatrix id s
            A.det ∣ (p : embValRing)^e ∧ rawWord < (p^(e+1))^(v*F.natDegree) ∧ B.map Q = C ∧
              ∃ AWord < (p^(e+1))^((m*m)*F.natDegree), ∃ W < (p^(e+1))^F.natDegree,
                (∀ i t, readPadicMonicWordRow L basis (e+1) AWord (F.natDegree*(t.val+m*i.val)) =
                  C i t) ∧
                C.det * readPadicMonicWordRow L basis (e+1) W 0 = (p : PadicResidueQuotient L (e+1))^e

/-- The original scaled-edge elementary-divisor estimate returns a
row-major Smith input and its bounded payment word in the prescribed
marked power basis. The selected matrix is also identified with the
contraction of the original raw word in that quotient. -/
theorem IsMarked.exists_selected_edge_paid_words {Λ : Finset (FinPlace D.E)}
    (mark : D.IsMarked Λ) (hl : l ∈ Λ)
    (T : FrobeniusCycle N V embValRing)
    (prime : T.p = p) {θ : ℝ} (hLarge : T.IsLargeDegree k n r θ)
    (J : I ≃ Exponents N k n × H)
    (𝓔 : EdgeCoordinates V embValRing k r X H)
    (f : (X → I → embValRing) →ₗ[embValRing] M) (injective : Function.Injective f)
    (Y : Module.End embValRing M) (intertwines : Y ∘ₗ f = f ∘ₗ T.edgeHeckeOperator n J 𝓔)
    (hLetter : ∀ s x, T.embedding s x ∈ D.integralSourceCoefficients (p := p))
    (hTransition : ∀ t i j, 𝓔.transition t i j ∈ D.integralSourceCoefficients (p := p))
    (FWord : ℕ) (irreducible : let d := orderOf (D.placeOfInt (-p))
      Irreducible (Polynomial.X^d + ∑ i ∈ Finset.range d,
        Polynomial.monomial i (((FWord / p^i) % p : ℕ) : ZMod p))) :
    MarkedEdgePaidWords (l := l) (j := j) T J 𝓔 hLetter hTransition θ FWord := by
  classical
  unfold MarkedEdgePaidWords
  intro m R v index rawIndex F
  have nonunit : ¬IsUnit (T.p : embValRing) := by
    simpa only [prime] using (not_isUnit_natCast_embValRing (p := p))
  obtain ⟨e, budget, select, selected⟩ :=
    T.elementary_divisors_exists_edge_selected_minor (m := j) nonunit hLarge J 𝓔 f injective Y intertwines
  let s := fun (i : Fin m) => Sum.map index.symm index.symm (select (index i))
  let A := (colengthAugmentedMatrix ((T.edgeHeckeMatrix n J 𝓔).submatrix index index)
    ((p : embValRing)^j)).submatrix id s
  have actual : A.det ∣ (p : embValRing)^e := by
    unfold A s
    rw [augmented_selected_reindex, det_submatrix_equiv_self]
    simpa only [prime] using selected
  obtain ⟨τ, σ, place, hσ, ⟨basis⟩⟩ := mark.exists_conductor_monic_power_basis hl FWord irreducible
  refine ⟨e, budget, s, τ, σ, place, hσ, basis, actual, ?_⟩
  let L := adjoin ℚ_[p] (Set.range σ)
  let O := integralClosure ℤ_[p] L
  let Q := Ideal.Quotient.mk (padicResidueIdeal L (e+1))
  let a := markedEdgeRawIntegrals τ σ hσ T 𝓔 hLetter hTransition
  let B := (colengthAugmentedMatrix (edgeMatrixFromRaw T J 𝓔 index a) ((p : O)^j)).submatrix id s
  let rawWord := padicMonicRawWord L basis (e+1) (a ∘ rawIndex.symm)
  let read := fun u ↦ readPadicMonicWordRow L basis (e+1) rawWord (F.natDegree*(rawIndex u).val)
  let C := (colengthAugmentedMatrix (edgeMatrixFromRaw T J 𝓔 index read)
    ((p : PadicResidueQuotient L (e+1))^j)).submatrix id s
  have proof := marked_edge_selected_lift_reads τ σ hσ basis T J 𝓔 hLetter hTransition rawIndex index e j s
  obtain ⟨bound, hread, hquotient⟩ := proof
  obtain ⟨AWord, inputBound, W, paymentBound, rows, payment⟩ := paid_marked_source_words L basis A B hread e actual
  have matching : B.map Q = C := hquotient
  have pays : C.det * readPadicMonicWordRow L basis (e+1) W 0 = (p : PadicResidueQuotient L (e+1))^e := by
    rw [← matching]
    exact payment
  exact ⟨bound, matching, AWord, inputBound, W, paymentBound,
    fun i t => (rows i t).trans (congrFun (congrFun matching i) t), pays⟩

end New.Data

end
