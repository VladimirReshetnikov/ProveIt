import New.UpperBound.Divisibility.MarkedEdgeMonicWords
import New.UpperBound.Divisibility.PadicMarkedDeterminantPayment

/-! The selected determinant payment uses the matrix obtained by
contracting the literal marked inputs, in the same power basis and
at the original prime-power precision. -/

noncomputable section

namespace New.Data

open NumberField Matrix Padic Polynomial IntermediateField

set_option autoImplicit false
set_option maxHeartbeats 800000

variable {P : Parameters} {D : Data P} {p : ℕ} [Fact p.Prime] [PadicPlace p]
  {X I H : Type} [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I] [Fintype H] [DecidableEq H]
  {N k r n m M : ℕ} [NeZero N] {l : FinPlace D.E}
  [Fintype (ParahoricCosets (l.valuationSubringAtPrime D.E) k r)]

/-- The Hecke matrix computed by contracting the supplied values at
the original raw input addresses. -/
def edgeMatrixFromRaw {R : Type} [CommRing R]
    (T : FrobeniusCycle N (l.valuationSubringAtPrime D.E) embValRing)
    (J : I ≃ Exponents N k n × H)
    (𝓔 : EdgeCoordinates (l.valuationSubringAtPrime D.E) embValRing k r X H)
    (index : Fin m ≃ X × I)
    (a : RawEdgeInput X (ParahoricCosets (l.valuationSubringAtPrime D.E) k r) H N k → R) :
    Matrix (Fin m) (Fin m) R := fun i j ↦
  let (x,u) := index i
  let (y,v) := index j
  rawEdgeContraction a 𝓔.origin T.p (T.depth k n r) x y (J u).1 (J v).1 (J u).2 (J v).2

private theorem augmented_selected_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (A : Matrix (Fin m) (Fin m) R) (a : R) (s : Fin m → Fin m ⊕ Fin m) :
    ((colengthAugmentedMatrix A a).submatrix id s).map f =
      (colengthAugmentedMatrix (A.map f) (f a)).submatrix id s := by
  ext i j
  cases hj : s j with
  | inl b => simp only [Matrix.map_apply, submatrix_apply, id_eq, colengthAugmentedMatrix, hj, Sum.elim_inl]
  | inr b =>
    by_cases eq : i = b
    · subst b
      simp [submatrix, colengthAugmentedMatrix, hj, smul_eq_mul]
    · change f (((colengthAugmentedMatrix A a).submatrix id s) i j) = _
      simpa only [submatrix_apply, id_eq, colengthAugmentedMatrix, hj, Sum.elim_inr, Matrix.smul_apply,
        Matrix.one_apply_ne eq, smul_eq_mul, mul_zero] using f.map_zero

/-- The literal selected lift maps to the original integral source
columns and to their contraction from the literal marked raw word. -/
theorem marked_edge_selected_lift_reads (τ : D.Φ) (σ : D.E →+* PadicAlgCl p)
    (hσ : ∀ x : D.E, (σ x : ℂ_[p]) = ιₚ ((Φ τ) x)) {F : ℤ_[p][X]}
    (basis : IsAdjoinRootMonic (integralClosure ℤ_[p] (adjoin ℚ_[p] (Set.range σ))) F)
    (T : FrobeniusCycle N (l.valuationSubringAtPrime D.E) embValRing)
    (J : I ≃ Exponents N k n × H)
    (𝓔 : EdgeCoordinates (l.valuationSubringAtPrime D.E) embValRing k r X H)
    (hLetter : ∀ s x, T.embedding s x ∈ D.integralSourceCoefficients (p := p))
    (hTransition : ∀ t i j, 𝓔.transition t i j ∈ D.integralSourceCoefficients (p := p))
    (rawIndex : RawEdgeInput X (ParahoricCosets (l.valuationSubringAtPrime D.E) k r) H N k ≃ Fin M)
    (index : Fin m ≃ X × I) (e j : ℕ) (s : Fin m → Fin m ⊕ Fin m) :
    let L := adjoin ℚ_[p] (Set.range σ)
    let O := integralClosure ℤ_[p] L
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
    rawWord < (p^(e+1))^(M*F.natDegree) ∧
      (∀ i c, padicIntegralClosureMap L (B i c) = ιₚ (A i c : ℂ)) ∧ B.map Q = C := by
  intro L O Q a rawWord read A B C
  obtain ⟨bound, hread⟩ :=
    marked_edge_raw_monic_word_reads τ σ hσ basis T 𝓔 hLetter hTransition rawIndex (e+1) (Nat.succ_pos e)
  have exactA : (edgeMatrixFromRaw T J 𝓔 index a).map (padicIntegralClosureMap L) =
      ((T.edgeHeckeMatrix n J 𝓔).submatrix index index).map (ιₚ.comp embValRing.subtype) := by
    ext i c
    exact T.rawEdgeContraction_lift J 𝓔 (ιₚ.comp embValRing.subtype) (padicIntegralClosureMap L)
      a (markedEdgeRawIntegrals_apply τ σ hσ T 𝓔 hLetter hTransition)
        (index i).1 (index c).1 (index i).2 (index c).2
  have exactC : (edgeMatrixFromRaw T J 𝓔 index a).map Q = edgeMatrixFromRaw T J 𝓔 index read := by
    ext i c
    have atCell := rawEdgeContraction_map (R := integralClosure ℤ_[p] L) (S := PadicResidueQuotient L (e+1))
      Q a 𝓔.origin T.p (T.depth k n r)
      (index i).1 (index c).1 (J (index i).2).1 (J (index c).2).1 (J (index i).2).2 (J (index c).2).2
    rw [show Q ∘ a = read from funext fun u ↦ (hread u).symm] at atCell
    exact atCell
  refine ⟨bound, ?_, ?_⟩
  · have align : B.map (padicIntegralClosureMap L) = A.map (ιₚ.comp embValRing.subtype) := by
      unfold A B
      rw [augmented_selected_map, augmented_selected_map, exactA]
      simp only [map_pow, map_natCast]
    intro i c
    exact congrFun (congrFun align i) c
  · calc
      B.map Q = (colengthAugmentedMatrix ((edgeMatrixFromRaw T J 𝓔 index a).map Q)
          (Q ((p : O)^j))).submatrix id s :=
        augmented_selected_map (R := O) (S := PadicResidueQuotient L (e+1)) Q _ _ s
      _ = C := by unfold C; rw [exactC, map_pow, map_natCast]

/-- The original bound pays the determinant of the matrix contracted
from the literal marked raw word. The payment is itself a bounded
word in the same power basis. -/
theorem marked_edge_raw_selected_payment (τ : D.Φ) (σ : D.E →+* PadicAlgCl p)
    (hσ : ∀ x : D.E, (σ x : ℂ_[p]) = ιₚ ((Φ τ) x)) {F : ℤ_[p][X]}
    (basis : IsAdjoinRootMonic (integralClosure ℤ_[p] (adjoin ℚ_[p] (Set.range σ))) F)
    (T : FrobeniusCycle N (l.valuationSubringAtPrime D.E) embValRing)
    (J : I ≃ Exponents N k n × H)
    (𝓔 : EdgeCoordinates (l.valuationSubringAtPrime D.E) embValRing k r X H)
    (hLetter : ∀ s x, T.embedding s x ∈ D.integralSourceCoefficients (p := p))
    (hTransition : ∀ t i j, 𝓔.transition t i j ∈ D.integralSourceCoefficients (p := p))
    (rawIndex : RawEdgeInput X (ParahoricCosets (l.valuationSubringAtPrime D.E) k r) H N k ≃ Fin M)
    (index : Fin m ≃ X × I) (e j : ℕ) (s : Fin m → Fin m ⊕ Fin m) :
    let L := adjoin ℚ_[p] (Set.range σ)
    let O := integralClosure ℤ_[p] L
    let a := markedEdgeRawIntegrals τ σ hσ T 𝓔 hLetter hTransition
    let rawWord := padicMonicRawWord L basis (e+1) (a ∘ rawIndex.symm)
    let read := fun u ↦ readPadicMonicWordRow L basis (e+1) rawWord (F.natDegree*(rawIndex u).val)
    let A := (colengthAugmentedMatrix ((T.edgeHeckeMatrix n J 𝓔).submatrix index index)
      ((p : embValRing)^j)).submatrix id s
    let B := (colengthAugmentedMatrix (edgeMatrixFromRaw T J 𝓔 index a)
      ((p : O)^j)).submatrix id s
    let C := (colengthAugmentedMatrix (edgeMatrixFromRaw T J 𝓔 index read)
      ((p : PadicResidueQuotient L (e+1))^j)).submatrix id s
    A.det ∣ (p : embValRing)^e →
    rawWord < (p^(e+1))^(M*F.natDegree) ∧
      ∃ W < (p^(e+1))^F.natDegree,
        C.det * readPadicMonicWordRow L basis (e+1) W 0 = (p : PadicResidueQuotient L (e+1))^e := by
  intro L O a rawWord read A B C paid
  obtain ⟨rawBound, sourceRead, quotientRead⟩ :=
    marked_edge_selected_lift_reads τ σ hσ basis T J 𝓔 hLetter hTransition rawIndex index e j s
  obtain ⟨W, wordBound, pays⟩ := padic_monic_paid_word_of_source_det L basis A B sourceRead e paid
  refine ⟨rawBound, W, wordBound, ?_⟩
  have matching : B.map (Ideal.Quotient.mk (padicResidueIdeal L (e+1))) = C := quotientRead
  simpa only [matching] using pays

end New.Data

end
