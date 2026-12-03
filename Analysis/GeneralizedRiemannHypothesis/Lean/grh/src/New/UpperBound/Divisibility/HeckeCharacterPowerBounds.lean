import Lib.General.NumberTheory.SUnitsAndClassNumber
import Lib.ClassField.HeckeCharacter.TameHeckePowerIdentity
import New.Reduction.Data.LevelAndTwists

/-!
# An explicit exponent for the source Hecke character values

The same exponent applies to the character at every lift stage.
It uses the order of the original chosen-place character and the
residue groups at the actual finite twist level.
-/

noncomputable section

open NumberField Finset

namespace New.Data

variable {P : Parameters} (D : Data P)

/-- A common exponent of the finite tame part of the source lift
characters at every stage. -/
def chainHeckeTameExponent (ϑ : D.TameChar) : ℕ :=
  P.q₂ D.towerExp * ∏ w ∈ ϑ.Q, (w.q - 1)

theorem chainHeckeTameExponent_pos (ϑ : D.TameChar) : 0 < D.chainHeckeTameExponent ϑ := by
  exact Nat.mul_pos (NeZero.pos _) (prod_pos fun w _ ↦ Nat.sub_pos_of_lt w.one_lt_q)

theorem chainHeckeTameExponent_le_normQ (ϑ : D.TameChar) :
    D.chainHeckeTameExponent ϑ ≤ P.q₂ D.towerExp * ϑ.normQ := by
  unfold chainHeckeTameExponent
  exact Nat.mul_le_mul_left _ (Finset.prod_le_prod fun w _ ↦ Nat.sub_le w.q 1)

theorem liftTamePart_pow_chainHeckeTameExponent (ϑ : D.TameChar) (j : ℕ) (w : FinPlace D.E) :
    D.liftTamePart (ϑ.pow j) j w ^ D.chainHeckeTameExponent ϑ = 1 := by
  classical
  by_cases hw : w ∈ ϑ.Q
  · let := Fintype.ofFinite (ResField w)
    have hPow : D.liftTamePart (ϑ.pow j) j w ^ (w.q - 1) = 1 := by
      apply orderOf_dvd_iff_pow_eq_one.mp
      simpa only [← Nat.card_eq_fintype_card, card_ResField] using
        MulChar.orderOf_dvd_card_sub_one (ResField w) (D.liftTamePart (ϑ.pow j) j w)
    have hDiv : w.q - 1 ∣ D.chainHeckeTameExponent ϑ :=
      (dvd_prod_of_mem (fun v : FinPlace D.E ↦ v.q - 1) hw).trans
        ⟨P.q₂ D.towerExp, by rw [chainHeckeTameExponent, mul_comm]⟩
    obtain ⟨a, ha⟩ := hDiv
    rw [ha, pow_mul, hPow, one_pow]
  · have hOutside : D.liftTamePart (ϑ.pow j) j w ^ P.q₂ D.towerExp = 1 :=
      D.chiMLocal_zpow_mul_pow_eq_one j ((ϑ.pow j).tamePart_eq_one w hw)
    rw [chainHeckeTameExponent, pow_mul, hOutside, one_pow]

/-- The class-number and tame exponent for every literal source
uniformizer value. -/
def chainHeckeCharacterExponent (ϑ : D.TameChar) : ℕ :=
  classNumber D.E * D.chainHeckeTameExponent ϑ

theorem chainHeckeCharacterExponent_pos (ϑ : D.TameChar) :
    0 < D.chainHeckeCharacterExponent ϑ :=
  Nat.mul_pos (classNumber_pos D.E) (D.chainHeckeTameExponent_pos ϑ)

/-- The class-number estimate and the conductor in the different
bound the exponent from the source degree and finite tame level. -/
def chainHeckeCharacterExponentBound (ϑ : D.TameChar) : ℕ :=
  (2 ^ (2 * D.f) * D.cyclotomicConductor ^ (2 * D.f)) ^ (2 * D.f + 1) *
    (P.q₂ D.towerExp * ϑ.normQ)

theorem chainHeckeCharacterExponent_le_bound (ϑ : D.TameChar) :
    D.chainHeckeCharacterExponent ϑ ≤ D.chainHeckeCharacterExponentBound ϑ := by
  have hConductor : 0 < D.cyclotomicConductor := Nat.mul_pos (NeZero.pos _) P.d_prime.pos
  have hDiscr : (discr D.E).natAbs ≤ D.cyclotomicConductor ^ (2 * D.f) := by
    apply Nat.le_of_dvd (pow_pos hConductor _)
    change (discr D.E).natAbs ∣ D.cyclotomicConductor ^ (2 * Core.numInfPlaces D.E)
    rw [← finrank_eq_two_mul_card_infinitePlace D.E, ← absNorm_differentIdeal D.E (𝓞 D.E),
      ← RingOfIntegers.rank, ← Ideal.absNorm_span_natCast]
    exact Ideal.absNorm_dvd_absNorm_of_le
      ((Ideal.span_singleton_le_iff_mem _).2 P.conductor_mem_differentIdeal)
  unfold chainHeckeCharacterExponent chainHeckeCharacterExponentBound
  apply Nat.mul_le_mul _ (D.chainHeckeTameExponent_le_normQ ϑ)
  calc classNumber D.E ≤ (2 ^ (2 * D.f) * (discr D.E).natAbs) ^ (2 * D.f + 1) := by
        simpa only [finrank_eq_two_mul_card_infinitePlace D.E] using classNumber_le D.E
    _ ≤ _ := Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hDiscr) _

/-- One principal generator for the chosen uniformizer controls the
source character powers for every tame twist and every lift stage. -/
theorem exists_chainChar_atUniformizer_pow_eq_embeddingProduct (l : FinPlace D.E) :
    let y := locIdele l (uniformizer l)
    ∃ γ : D.Eˣ, y ^ classNumber D.E / principalIdele γ ∈ idelesUnitOff ∅ ∧
      ∀ (ϑ : D.TameChar) (j : ℕ),
        let h := D.hasWeight_liftChar (ϑ := ϑ.pow j) (j := j)
        ((D.chainChar ϑ j).baseChange.atUniformizer l) ^ D.chainHeckeCharacterExponent ϑ =
          (∏ τ : D.E →+* ℂ, τ (γ : D.E) ^
            (-h.baseChangeAlgebraic.val.snd.toAdd τ)) ^ D.chainHeckeTameExponent ϑ := by
  let y := locIdele l (uniformizer l)
  obtain ⟨_, ⟨γ, rfl⟩, u, hu, hDecomp⟩ :=
    Subgroup.mem_sup.1 (pow_classNumber_mem_principal_sup y)
  have hγ : y ^ classNumber D.E / principalIdele γ ∈ idelesUnitOff ∅ := by
    rwa [← hDecomp, mul_div_cancel_left]
  refine ⟨γ, hγ, fun ϑ j ↦ ?_⟩
  simpa only [chainHeckeCharacterExponent, HeckeChar.atUniformizer, y] using
    (D.hasWeight_liftChar (ϑ := ϑ.pow j) (j := j)).baseChange_finPart_pow_eq_embeddingProduct_of_unitQuotient
      (D.chainHeckeTameExponent ϑ) (D.liftTamePart_pow_chainHeckeTameExponent ϑ j) hγ

/-- The bounded power of the actual source character value lies in
the finite normal closure of the source CM field. -/
theorem chainChar_atUniformizer_pow_mem_normalClosure (ϑ : D.TameChar) (j : ℕ)
    (l : FinPlace D.E) :
    ((D.chainChar ϑ j).baseChange.atUniformizer l) ^ D.chainHeckeCharacterExponent ϑ ∈
      IntermediateField.normalClosure ℚ D.E ℂ := by
  simpa only [chainHeckeCharacterExponent, HeckeChar.atUniformizer] using
    (D.hasWeight_liftChar (ϑ := ϑ.pow j) (j := j)).baseChange_finPart_pow_mem_normalClosure
      (D.chainHeckeTameExponent ϑ) (D.liftTamePart_pow_chainHeckeTameExponent ϑ j)
      (locIdele l (uniformizer l))

/-- The source tower is normal over the rationals. Its embedding field
has the same degree, twice the number of infinite places. -/
theorem chainHeckeEmbeddingField_finrank :
    Module.finrank ℚ (IntermediateField.normalClosure ℚ D.E ℂ) = 2 * D.f := by
  let f : D.E →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let K := f.fieldRange
  let e := f.equivFieldRange
  let _ : Normal ℚ K := Normal.of_algEquiv e
  have hEq : IntermediateField.normalClosure ℚ D.E ℂ = K := by
    refine le_antisymm (normalClosure_le_iff.mpr ?_) f.fieldRange_le_normalClosure
    intro g
    let g' := g.comp e.symm.toAlgHom
    have hRange : g'.fieldRange = K := g'.fieldRange_of_normal
    rw [← hRange]
    rintro x ⟨y, rfl⟩
    exact ⟨e y, by simp [g']⟩
  rw [hEq, ← f.equivFieldRange.toLinearEquiv.finrank_eq]
  exact finrank_eq_two_mul_card_infinitePlace D.E

/-- The actual source value has the displayed monic degree over
the field generated by the source embeddings. -/
theorem chainChar_atUniformizer_exists_monic (ϑ : D.TameChar) (j : ℕ) (l : FinPlace D.E) :
    let L := IntermediateField.normalClosure ℚ D.E ℂ
    let χ := (D.chainChar ϑ j).baseChange.atUniformizer l
    ∃ f : Polynomial L, f.Monic ∧ f.natDegree = D.chainHeckeCharacterExponent ϑ ∧
      Polynomial.aeval χ f = 0 := by
  let χ := (D.chainChar ϑ j).baseChange.atUniformizer l
  let n := D.chainHeckeCharacterExponent ϑ
  let c : IntermediateField.normalClosure ℚ D.E ℂ :=
    ⟨χ ^ n, D.chainChar_atUniformizer_pow_mem_normalClosure ϑ j l⟩
  refine ⟨Polynomial.X ^ n - Polynomial.C c,
    Polynomial.monic_X_pow_sub_C c (D.chainHeckeCharacterExponent_pos ϑ).ne',
    Polynomial.natDegree_X_pow_sub_C, ?_⟩
  simp [χ, n, c]

end New.Data
