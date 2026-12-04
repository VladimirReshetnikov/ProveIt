import New.UpperBound.Divisibility.MarkedSelectedEdgePaidWords
import New.UpperBound.Divisibility.MarkOperator

/-! The original Frobenius-cycle construction supplies all the edge
data needed by the marked selected-word and payment theorem. -/

noncomputable section

namespace New.Data

open Matrix NumberField Padic Polynomial Module ComplexConjugate Columns Gf Finset
open scoped BigOperators Polynomial

set_option autoImplicit false
set_option maxHeartbeats 790000

/-- Apply evaluation at the original representatives to show that two
source families with equal forms agree in every coordinate. -/
private theorem sourceFormOfValues_injective {P : Parameters} {D : Data P} {p : ℕ}
    [Fact p.Prime] [PadicPlace p] {ρ : StdClasses (D.levelX 0) → Gf D.E (D.X 0)}
    (hρ : ∀ x : StdClasses (D.levelX 0), DoubleCoset.mk stdRatPoints (D.levelX 0) (ρ x) = x) :
    Function.Injective (sourceFormOfValues hρ) := by
  intro F G eq
  funext x i
  apply Subtype.ext
  have value := congrArg (fun φ : D.SourceForm => φ.val.val (ρ x) i) eq
  simpa only [sourceFormOfValues_apply_rep] using value

/-- The actual edge data and paid source words for the given
original scaled-Hecke cycle. -/
abbrev OriginalScaledHeckePaidWords {P : Parameters} {D : Data P} {p : ℕ}
    [Fact p.Prime] [PadicPlace p] {Λ : Finset (FinPlace D.E)} {l : FinPlace D.E} {N : ℕ}
    [NeZero N] [Fintype (ParahoricCosets (valuationRingAt l) D.k (D.ceilLogLifts p))]
    (mark : D.IsMarked Λ) (hl : l ∈ Λ)
    (T : FrobeniusCycle N (valuationRingAt l) embValRing) (Q : D.Φ → Prop) [DecidablePred Q]
    (θ : ℝ) (j FWord : ℕ) : Prop :=
  let r := D.ceilLogLifts p
  let H := WeylIndex (D.X 0) (fun τ : {τ : D.Φ // ¬Q τ} ↦ D.columnCount τ)
  letI : DecidableEq (StdClasses (D.levelX 0)) := Classical.decEq _
  ∃ (C : HeckeEdges D.k p r (D.levelX 0) (mark.isSplit hl))
    (J : WeylIndex (D.X 0) D.columnCount ≃ Exponents N D.k D.a × H)
    (E : EdgeCoordinates (valuationRingAt l) embValRing D.k r (StdClasses (D.levelX 0)) H),
    E.origin = C.origin ∧ E.originBasisChange = C.originBasisChange ∧
    E.terminusBasisChange = (fun (b : ParahoricCosets (valuationRingAt l) D.k r) ↦ b.out⁻¹) ∧
    (∀ e, schur (fun τ : {τ : D.Φ // ¬Q τ} ↦ D.columnCount τ)
      (fun τ ↦ (C.rationalPart e).val.val.map ((Φ τ.val).comp conj)) =
        (E.transition e).val.map embValRing.subtype) ∧
    ∃ (hLetter : ∀ s x, T.embedding s x ∈ D.integralSourceCoefficients (p := p))
      (hTransition : ∀ e i t, E.transition e i t ∈ D.integralSourceCoefficients (p := p)),
      MarkedEdgePaidWords (D := D) (l := l) (j := j) T J E hLetter hTransition θ FWord

/-- The original scaled Hecke operator provides its literal marked
edge coordinates, selected matrix, and bounded payment word at the
original elementary-divisor budget. -/
theorem IsMarked.exists_original_scaledHecke_paid_words {P : Parameters} {D : Data P} {p : ℕ}
    [Fact p.Prime] [PadicPlace p] {Λ : Finset (FinPlace D.E)} {l : FinPlace D.E} {N : ℕ}
    {Q : D.Φ → Prop} [decidable : DecidablePred Q] [live : NeZero N]
    [parahoricFintype : Fintype (ParahoricCosets (valuationRingAt l) D.k (D.ceilLogLifts p))]
    (mark : D.IsMarked Λ) (hl : l ∈ Λ)
    (T : FrobeniusCycle N (valuationRingAt l) embValRing) (prime : T.p = p) (t : ZMod N ≃ Subtype Q)
    (places : ∀ τ : D.Φ, Q τ ↔ τ ∈ D.aPlaces ∧ (inducedPlace τ = l ∨ inducedPlace τ = star l))
    (embeddings : ∀ (i : ZMod N) (x : valuationRingAt l),
      T.embedding i x = (if T.isEven i then Φ (t i).val else (Φ (t i)).comp conj) x)
    (scaling : heckeScalingExponent l = D.a * #{i : ZMod N | T.isEven i})
    {θ : ℝ} (large : T.IsLargeDegree D.k D.a (D.ceilLogLifts p) θ) (j FWord : ℕ)
    (irreducible : let d := orderOf (D.placeOfInt (-p))
      Irreducible (Polynomial.X^d + ∑ i ∈ Finset.range d,
        Polynomial.monomial i (((FWord / p^i) % p : ℕ) : ZMod p))) :
    OriginalScaledHeckePaidWords mark hl T Q θ j FWord := by
  classical
  unfold OriginalScaledHeckePaidWords
  intro r H
  have hr : r < D.k := by linarith [large.block_pos, large.two_mul_block_le]
  obtain ⟨C, J, E, hOrigin, hOriginBasis, hTerminus, hSchur, hOperator⟩ :=
    exists_edge_coordinates_for_scaledHeckeOperator mark hl T prime t places embeddings scaling hr inferInstance
  have hLetter (s : ZMod N) (x : valuationRingAt l) : T.embedding s x ∈ D.integralSourceCoefficients (p := p) :=
    original_frobenius_letter_mem_integralSourceCoefficients (valuationRingAt l) T (fun i ↦ (t i).val) embeddings s x
  have hTransition (e : ClassEdges (D.levelX 0) l D.k r) (i t₀ : H) :
      E.transition e i t₀ ∈ D.integralSourceCoefficients (p := p) :=
    original_schur_transition_mem_integralSourceCoefficients (C.rationalPart e).val.val
      (E.transition e) (hSchur e) i t₀
  let f := sourceFormOfValues C.mk_rep
  have packet := mark.exists_selected_edge_paid_words (j := j) hl T prime large J E f
    (sourceFormOfValues_injective C.mk_rep) (mark.scaledHeckeOperator ⟨l, hl⟩) hOperator
    hLetter hTransition FWord irreducible
  exact ⟨C, J, E, hOrigin, hOriginBasis, hTerminus, hSchur, hLetter, hTransition, packet⟩

/-- At the original marked place, use the original orbit, scaling,
and size estimate to produce the paid selected words. -/
theorem IsMarked.exists_scaledHecke_paid_words {P : Parameters} {D : Data P} {p : ℕ}
    [Fact p.Prime] [PadicPlace p] {Λ : Finset (FinPlace D.E)} {l : FinPlace D.E}
    (mark : D.IsMarked Λ) (hl : l ∈ Λ) (j FWord : ℕ)
    (irreducible : let d := orderOf (D.placeOfInt (-p))
      Irreducible (Polynomial.X^d + ∑ i ∈ Finset.range d,
        Polynomial.monomial i (((FWord / p^i) % p : ℕ) : ZMod p))) :
    ∃ (N : ℕ) (nonzero : NeZero N),
      letI : NeZero N := nonzero
      ∃ (T : FrobeniusCycle N (valuationRingAt l) embValRing) (t : ZMod N → D.Φ)
        (parahoric : Fintype (ParahoricCosets (valuationRingAt l) D.k (D.ceilLogLifts p))),
        let Q := fun σ : D.Φ => σ ∈ Set.range t
        letI : DecidablePred Q := fun _ => Classical.propDecidable _
        letI : Fintype (ParahoricCosets (valuationRingAt l) D.k (D.ceilLogLifts p)) := parahoric
        T.p = p ∧ 3 * T.divisorConstant D.k D.a (D.ceilLogLifts p) ≤
          12 * D.heckeScalingExponent l / (D.m * p) ∧
        OriginalScaledHeckePaidWords mark hl T Q (1 / (D.m ^ 2 * D.f)) j FWord := by
  classical
  obtain ⟨N, nonzero, cycle, t, hprime, injective, places, embedding, scaling, large, cost⟩ :=
    mark.exists_scaledHecke_frobenius_input hl
  let : NeZero N := nonzero
  let properties (S : ValuationSubring D.E) (T : FrobeniusCycle N S embValRing) :=
    T.p = p ∧ (∀ (i : ZMod N) (x : S),
      T.embedding i x = (if T.isEven i then Φ (t i) else (Φ (t i)).comp (starRingEnd D.E)) x) ∧
      heckeScalingExponent l = D.a * #{i : ZMod N | T.isEven i} ∧
      T.IsLargeDegree D.k D.a (D.ceilLogLifts p) (1 / (D.m ^ 2 * D.f)) ∧
      3 * T.divisorConstant D.k D.a (D.ceilLogLifts p) ≤ 12 * D.heckeScalingExponent l / (D.m * p)
  have transfer (S : ValuationSubring D.E) (same : S = valuationRingAt l)
      (T : FrobeniusCycle N S embValRing) (h : properties S T) :
      ∃ T' : FrobeniusCycle N (valuationRingAt l) embValRing, properties (valuationRingAt l) T' := by
    subst same
    exact ⟨T, h⟩
  obtain ⟨T, prime, embeddings, scaled, largeDegree, costBound⟩ :=
    transfer _ l.valuationSubringAtPrime_eq_valuationSubring cycle ⟨hprime, embedding, scaling, large, cost⟩
  have := T.finite_residueField
  let parahoric : Fintype (ParahoricCosets (valuationRingAt l) D.k (D.ceilLogLifts p)) := .ofFinite _
  let : Fintype (ParahoricCosets (valuationRingAt l) D.k (D.ceilLogLifts p)) := parahoric
  exact ⟨N, nonzero, T, t, parahoric, prime, costBound,
    mark.exists_original_scaledHecke_paid_words (decidable := fun _ => Classical.propDecidable _)
      (live := nonzero) (parahoricFintype := parahoric) hl T prime (.ofInjective t injective) places embeddings scaled
      largeDegree j FWord irreducible⟩

end New.Data

end
