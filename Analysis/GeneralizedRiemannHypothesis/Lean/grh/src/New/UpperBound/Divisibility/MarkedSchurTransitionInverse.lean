import New.UpperBound.Divisibility.MarkedEdgeMonicWords

/-! The inverse of the actual edge weight transition uses the same
marked coefficient field as the forward Schur transition. -/

noncomputable section

namespace New.Data

open Padic NumberField Matrix ComplexConjugate
open scoped BigOperators Polynomial

set_option autoImplicit false
set_option maxHeartbeats 540000

variable {P : Parameters} {D : Data P} {p : ℕ} [Fact p.Prime] [PadicPlace p]
  {Q : D.Φ → Prop} [DecidablePred Q]

/-- For the literal rational part, substitution of its inverse is the
inverse transition in the original Schur basis. -/
theorem original_schur_transition_inverse_map
    (z : GL (D.X 0) D.E)
    (G : GL (WeylIndex (D.X 0) (fun τ : {τ : D.Φ // ¬Q τ} ↦ D.columnCount τ)) embValRing)
    (hG : schur (fun τ : {τ : D.Φ // ¬Q τ} ↦ D.columnCount τ)
      (fun τ ↦ z.val.map ((Φ τ.val).comp conj)) = G.val.map embValRing.subtype) :
    schur (fun τ : {τ : D.Φ // ¬Q τ} ↦ D.columnCount τ)
      (fun τ ↦ (z⁻¹).val.map ((Φ τ.val).comp conj)) = (G⁻¹).val.map embValRing.subtype := by
  classical
  let κ := fun τ : {τ : D.Φ // ¬Q τ} ↦ D.columnCount τ
  let f := fun τ : {τ : D.Φ // ¬Q τ} ↦ z.val.map ((Φ τ.val).comp conj)
  let g := fun τ : {τ : D.Φ // ¬Q τ} ↦ (z⁻¹).val.map ((Φ τ.val).comp conj)
  have one (τ : {τ : D.Φ // ¬Q τ}) : f τ * g τ = 1 := by
    let map : D.E →+* ℂ := (Φ τ.val).comp conj
    change z.val.map map * (z⁻¹).val.map map = 1
    rw [← Matrix.map_mul, z.mul_inv, Matrix.map_one] <;> simp
  have left : G.val.map embValRing.subtype * schur κ g = 1 := by
    rw [← hG, show schur (fun τ : {τ : D.Φ // ¬Q τ} ↦ D.columnCount τ)
          (fun τ ↦ z.val.map ((Φ τ.val).comp conj)) = schur κ f from rfl,
      ← schur_mul_left FitsRanks.refl g f]
    exact schur_one (κ := κ) (fun τ => f τ * g τ) one
  have right : (G⁻¹).val.map embValRing.subtype * G.val.map embValRing.subtype = 1 := by
    rw [← Matrix.map_mul, G.inv_mul, Matrix.map_one] <;> simp
  change schur κ g = (G⁻¹).val.map embValRing.subtype
  calc
    _ = ((G⁻¹).val.map embValRing.subtype * G.val.map embValRing.subtype) * schur κ g := by rw [right, Matrix.one_mul]
    _ = _ := by rw [Matrix.mul_assoc, left, Matrix.mul_one]

/-- Inverse Schur entries also belong to the integral coefficient
subring used by the original raw edge input. -/
theorem original_schur_transition_inverse_mem_integralSourceCoefficients
    (z : GL (D.X 0) D.E)
    (G : GL (WeylIndex (D.X 0) (fun τ : {τ : D.Φ // ¬Q τ} ↦ D.columnCount τ)) embValRing)
    (hG : schur (fun τ : {τ : D.Φ // ¬Q τ} ↦ D.columnCount τ)
      (fun τ ↦ z.val.map ((Φ τ.val).comp conj)) = G.val.map embValRing.subtype)
    (i j : WeylIndex (D.X 0) (fun τ : {τ : D.Φ // ¬Q τ} ↦ D.columnCount τ)) :
    (G⁻¹).val i j ∈ D.integralSourceCoefficients (p := p) :=
  original_schur_transition_mem_integralSourceCoefficients ((z⁻¹).val) G⁻¹
    (original_schur_transition_inverse_map z G hG) i j

/-- The actual transition and inverse have exact bounded words in the
same marked basis and the same given row and column order. Their
decoded product is the literal identity at that precision. -/
theorem marked_schur_transition_inverse_words
    (τ : D.Φ) (σ : D.E →+* PadicAlgCl p) (hσ : ∀ x : D.E, (σ x : ℂ_[p]) = ιₚ ((Φ τ) x))
    {F : ℤ_[p][X]} (basis : IsAdjoinRootMonic (integralClosure ℤ_[p] (IntermediateField.adjoin ℚ_[p] (Set.range σ))) F)
    (z : GL (D.X 0) D.E)
    (G : GL (WeylIndex (D.X 0) (fun η : {η : D.Φ // ¬Q η} ↦ D.columnCount η)) embValRing)
    (hG : schur (fun η : {η : D.Φ // ¬Q η} ↦ D.columnCount η)
      (fun η ↦ z.val.map ((Φ η.val).comp conj)) = G.val.map embValRing.subtype)
    {m : ℕ}
    (ordinal : (WeylIndex (D.X 0) (fun η : {η : D.Φ // ¬Q η} ↦ D.columnCount η) ×
      WeylIndex (D.X 0) (fun η : {η : D.Φ // ¬Q η} ↦ D.columnCount η)) ≃ Fin m)
    (h : ℕ) (hh : 0 < h) :
    let L := IntermediateField.adjoin ℚ_[p] (Set.range σ)
    let φ := (Ideal.Quotient.mk (padicResidueIdeal L h)).comp (D.markedSourceIntegralMap τ σ hσ).val
    let lift (A : Matrix _ _ embValRing) (mem : ∀ i j, A i j ∈ D.integralSourceCoefficients (p := p)) : Matrix _ _ _ :=
      fun i j ↦ ⟨A i j, mem i j⟩
    let forward := lift G.val (original_schur_transition_mem_integralSourceCoefficients z.val G hG)
    let backward := lift (G⁻¹).val (original_schur_transition_inverse_mem_integralSourceCoefficients z G hG)
    let read (W : ℕ) : Matrix _ _ (PadicResidueQuotient L h) :=
      fun i j ↦ readPadicMonicWordRow L basis h W (F.natDegree*(ordinal (i,j)).val)
    ∃ U < (p^h)^(m*F.natDegree), ∃ V < (p^h)^(m*F.natDegree),
      read U = forward.map φ ∧ read V = backward.map φ ∧ read U * read V = 1 := by
  classical
  intro L φ lift forward backward read
  let R := D.integralSourceCoefficients (p := p)
  let O := integralClosure ℤ_[p] L
  let q := Ideal.Quotient.mk (padicResidueIdeal L h)
  let ι := (D.markedSourceIntegralMap τ σ hσ).val
  let H := WeylIndex (D.X 0) (fun η : {η : D.Φ // ¬Q η} ↦ D.columnCount η)
  let rows (A : Matrix H H R) (s : Fin m) : O :=
    let ij := ordinal.symm s
    ι (A ij.1 ij.2)
  let word (A : Matrix H H R) := padicMonicRawWord L basis h (rows A)
  have reads (A : Matrix H H R) : read (word A) = A.map φ := by
    ext i j
    simpa only [read, word, rows, ordinal.symm_apply_apply, Matrix.map_apply, φ, RingHom.comp_apply] using
      read_padic_monic_raw_word_row L basis h (rows A) (ordinal (i,j))
  have inverse : forward * backward = 1 := by
    apply Matrix.map_injective (f := R.subtype) Subtype.val_injective
    change (forward * backward).map R.subtype = (1 : Matrix H H R).map R.subtype
    rw [Matrix.map_mul, Matrix.map_one R.subtype (map_zero _) (map_one _)]
    exact G.mul_inv
  refine ⟨word forward, padic_monic_raw_word_lt L basis h hh _, word backward,
    padic_monic_raw_word_lt L basis h hh _, reads forward, reads backward, ?_⟩
  rw [reads forward, reads backward, ← Matrix.map_mul, inverse, Matrix.map_one φ (map_zero _) (map_one _)]

end New.Data

end
