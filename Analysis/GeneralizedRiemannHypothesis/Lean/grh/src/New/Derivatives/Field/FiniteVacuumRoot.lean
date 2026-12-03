import New.Derivatives.Field.WeilData
import Lib.General.NumberTheory.SUnitsAndClassNumber

/-!
# A class-number bound for the original vacuum-root field

The finite Weil multiplier reads only the valuations of an idele.
The class-number power has the valuations of a principal idele, whose
multiplier is the explicit norm to the quadratic CM field.
-/

noncomputable section

namespace New.Parameters

open NumberField Polynomial RingOfIntegers IntermediateField

variable (P : Parameters) (s : ℕ)

/-- The class-number power of the actual multiplier `chiFin (α P s)`
is the norm of an element of the source cyclotomic CM field. -/
theorem chiFin_alpha_pow_classNumber_eq_norm :
    ∃ γ : (P.E s)ˣ, chiFin (P.α s) ^ classNumber (P.E s) =
      Algebra.norm P.K (starRingEnd (P.E s) γ) := by
  obtain ⟨_, ⟨γ, rfl⟩, u, hu, heq⟩ :=
    Subgroup.mem_sup.mp (pow_classNumber_mem_principal_sup (P.α s))
  have hVal (w : FinPlace (P.E s)) :
      Valued.v (((P.α s) ^ classNumber (P.E s)).val w) =
        Valued.v ((principalIdele γ).val w) := by
    rw [← heq, Units.val_mul]
    simp [mem_idelesUnitOff.1 hu w id]
  refine ⟨γ, ?_⟩
  calc
    _ = chiFin ((P.α s) ^ classNumber (P.E s)) := (map_pow chiFin _ _).symm
    _ = chiFin (principalIdele γ) := chiFin_congr hVal
    _ = ∏ τ : P.E s →+* ℂ, τ γ ^ (-(WeilData.chiFinAlgebraic (E := P.E s)).val.snd.toAdd τ) := by
      rw [← WeilData.chiFinAlgebraic_apply]
      exact WeilData.chiFinAlgebraic.property.2 γ
    _ = ∏ v : InfinitePlace (P.E s), Φ v (starRingEnd (P.E s) γ) := by
      rw [Variety.prod_embeddings_eq_prod_pairs]
      refine Finset.prod_congr rfl fun v _ => ?_
      simp [WeilData.chiFinAlgebraic_exponent v, starRingEnd_apply (R := P.E s), map_star_complex]
    _ = _ := prod_phi_eq_norm (P := P) (s := s)

/-- The source principal complex root has an explicit power in the
same quadratic field, with no unspecified finite-idele subgroup index. -/
theorem vacuumRoot_pow_classNumber_mem :
    P.vacuumRoot s ^ (Core.numInfPlaces (P.E s) * classNumber (P.E s)) ∈ P.K := by
  obtain ⟨γ, hγ⟩ := P.chiFin_alpha_pow_classNumber_eq_norm s
  rw [pow_mul, P.vacuumRoot_pow_numInfPlaces, inv_pow, hγ]
  exact P.K.inv_mem (by simp)

/-- The minimal polynomial of the actual vacuum root over the marked
quadratic field has a degree bounded by the explicit class-number power. -/
theorem natDegree_minpoly_vacuumRoot_le :
    (minpoly P.K (P.vacuumRoot s)).natDegree ≤ Core.numInfPlaces (P.E s) * classNumber (P.E s) := by
  let n := Core.numInfPlaces (P.E s) * classNumber (P.E s)
  let a : P.K := ⟨P.vacuumRoot s ^ n, P.vacuumRoot_pow_classNumber_mem s⟩
  have hn : n ≠ 0 := (Nat.mul_pos Fintype.card_pos (classNumber_pos _)).ne'
  let f : P.K[X] := X ^ n - C a
  have hMonic : f.Monic := monic_X_pow_sub_C a hn
  have hEval : aeval (P.vacuumRoot s) f = 0 := by simp [f, a]
  exact (Polynomial.natDegree_le_of_dvd (minpoly.dvd P.K _ hEval) hMonic.ne_zero).trans_eq
    natDegree_X_pow_sub_C

/-- A bound expressed entirely in the tower level and the known source
conductor, using the discriminant and class-number bounds of the source. -/
theorem natDegree_minpoly_vacuumRoot_le_conductor :
    let f := towerDeg s * P.q₀.totient
    (minpoly P.K (P.vacuumRoot s)).natDegree ≤
      f * ((2 ^ (2 * f) * (P.q₁ s * P.d) ^ (2 * f)) ^ (2 * f + 1)) := by
  let f := towerDeg s * P.q₀.totient
  have hCard : Core.numInfPlaces (P.E s) = f := P.numInfPlaces_E s
  have hRank : Module.finrank ℚ (P.E s) = 2 * f := by
    rw [finrank_eq_two_mul_card_infinitePlace]
    exact congrArg (2 * ·) hCard
  have hDisc : (discr (P.E s)).natAbs ≤ (P.q₁ s * P.d) ^ (2 * f) := by
    have hDvd : (discr (P.E s)).natAbs ∣ (P.q₁ s * P.d) ^ Module.finrank ℚ (P.E s) := by
      rw [← absNorm_differentIdeal (P.E s) (𝓞 (P.E s)), ← RingOfIntegers.rank,
        ← Ideal.absNorm_span_natCast]
      exact Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).2
        (conductor_mem_differentIdeal (P := P) (s := s)))
    rw [hRank] at hDvd
    exact Nat.le_of_dvd (Nat.pow_pos (Nat.mul_pos (NeZero.pos _) P.d_prime.pos)) hDvd
  refine (P.natDegree_minpoly_vacuumRoot_le s).trans ?_
  rw [hCard]
  refine Nat.mul_le_mul_left f ((classNumber_le (P.E s)).trans ?_)
  rw [hRank]
  exact Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hDisc) _

end New.Parameters

end
