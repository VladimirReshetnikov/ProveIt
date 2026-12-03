import New.UpperBound.Divisibility.MarkedHeckeTransferFiniteChain
import New.UpperBound.Divisibility.LocalDivisibility

/-!
# The full-mark valuation with the finite transfer rows

The original low-column and divisibility estimates pay for the
old transfer budget. The amount saved by the literal finite rows
then gives an explicit extra gain on the same restricted chain.
-/

noncomputable section

namespace New.Data

open NumberField Finset Real Submodule

variable {P : Parameters} {D : Data P} {p : ℕ} [Fact p.Prime] [PadicPlace p]
  {Λ : Finset (FinPlace D.E)} {ϑ : D.Twist} {Ψ : D.Translations →₀ ℂ}

/-- The total saving in the finite transfer rows fits within one
original loss budget. The existing low-column comparison supplies
the numerical estimate for the marked transfer exponent. -/
theorem IsMarked.sum_liveTransferCredit_le_loss (hΛ : D.IsMarked Λ) :
    (∑ j ∈ range D.m, (↑(#Λ *
      (D.transferExponent p - (j + 1) * (D.f * D.ceilLogLifts p * D.t))) : ℝ)) ≤ D.loss p := by
  have hSize : D.HasLogUpper p D.logX₁ :=
    D.hasLogUpper_of_le_of_nonneg hΛ.isSmallNonsplit.1.le p.cast_nonneg
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hm_pos : (0 : ℝ) < D.m := HasLogBound.pos D
  have hBound : (D.f ^ 2 * D.ceilLogLifts p * (D.n D.m + D.ceilLogLifts p) * p +
      #(placesInducing Λ) * D.a / D.m : ℝ) ≤ D.f * D.a * D.logB ^ 2 / D.m :=
    D.le_of_hasLogBound
  have hRaw : (D.f ^ 2 * D.ceilLogLifts p * (D.n D.m + D.ceilLogLifts p) * p : ℝ) ≤
      D.f * D.a * D.logB ^ 2 / D.m :=
    (le_add_of_nonneg_right (by positivity)).trans hBound
  have hTransfer : (#Λ : ℝ) * D.transferExponent p ≤ D.loss p / D.m := by
    calc
      _ ≤ (D.f : ℝ) * D.transferExponent p :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hΛ.card_le) (Nat.cast_nonneg _)
      _ = (D.f ^ 2 * D.ceilLogLifts p * (D.n D.m + D.ceilLogLifts p) * p : ℝ) / p := by
        push_cast [transferExponent]
        field_simp [hp_pos.ne']
      _ ≤ (D.f * D.a * D.logB ^ 2 / D.m) / p := div_le_div_of_nonneg_right hRaw hp_pos.le
      _ = D.f * D.logB ^ 2 * (D.a / p) / D.m := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (D.le_loss p) hm_pos.le
  calc
    _ ≤ ∑ _j ∈ range D.m, D.loss p / D.m := by
      refine sum_le_sum fun j _ ↦ ?_
      rw [Nat.cast_mul]
      have hSub : (↑(D.transferExponent p - (j + 1) * (D.f * D.ceilLogLifts p * D.t)) : ℝ) ≤
          D.transferExponent p := by
        exact_mod_cast (Nat.sub_le (D.transferExponent p) ((j + 1) * (D.f * D.ceilLogLifts p * D.t)))
      exact (mul_le_mul_of_nonneg_left hSub (Nat.cast_nonneg #Λ)).trans hTransfer
    _ = D.loss p := by rw [sum_const, card_range, nsmul_eq_mul, mul_div_cancel₀ _ hm_pos.ne']

/-- In the full-mark valuation of the original restricted chain, the
finite transfer rows recover the unused part of each stage budget. -/
theorem IsWeakChainDatum.gaugeLe_restrictedChain_of_isFullMark_finite_transfer
    (H : IsWeakChainDatum ϑ Ψ) (hQ : p.Coprime ϑ.normQ)
    {v : D.SourceForm} (hv : v ∈ D.integralSourceForms) (hΛ : D.IsFullMark Λ) :
    let u (j : ℕ) := (j + 1) * (D.f * D.ceilLogLifts p * D.t)
    let gain : ℝ := ∑ j ∈ range D.m, ↑(#Λ * (D.transferExponent p - u j))
    GaugeLe 1 ((p : ℝ) ^ (2 * D.loss p - D.gain p - gain))
      (restrictedChain ϑ Ψ (((Λ.attach.toList.map hΛ.scaledHeckeOperator).prod ^ D.m) v)) := by
  let u (j : ℕ) := (j + 1) * (D.f * D.ceilLogLifts p * D.t)
  let gain : ℝ := ∑ j ∈ range D.m, ↑(#Λ * (D.transferExponent p - u j))
  have hm_pos : (0 : ℝ) < D.m := HasLogBound.pos D
  have hOld (j : ℕ) (hj : j ∈ range D.m) :
      #Λ * D.transferExponent p + liftLoss Λ j ≤ (2 * D.loss p - D.gain p) / D.m := by
    have hDivisibility : D.gain p / D.m + #(D.aPlaces ∩ placesInducing Λ) * (D.a / D.x₁) -
        D.f * D.logB ^ 2 * (D.a / p) / D.m ≤ D.divisibilityBound p j (placesInducing Λ) := by
      have h_ne : p ≠ P.d := ne_of_chiK_ne_zero (by simp [hΛ.isExceptional.chiK_eq_neg_one])
      simpa [hΛ.collisionSum_placesInducing_eq_zero, piPrimeValuation_of_ne h_ne] using
        le_divisibilityBound (mem_range.1 hj) hΛ.isSmallNonsplit (placesInducing Λ)
    have hLow : #Λ * D.transferExponent p + D.ceilLogLifts p * ∑ σ ∈ placesInducing Λ,
          D.lowColumns j σ ≤
        D.loss p / D.m + #(D.aPlaces ∩ placesInducing Λ) * (D.a / D.x₁) :=
      hΛ.card_mul_transferExponent_add_sum_lowColumns_le (mem_range.1 hj)
    have hLoss : D.f * D.logB ^ 2 * (D.a / p) / D.m ≤ D.loss p / D.m :=
      div_le_div_of_nonneg_right (D.le_loss p) hm_pos.le
    rw [liftLoss, sub_div, mul_div_assoc]
    linarith
  have hSum : (∑ j ∈ range D.m, (#Λ * D.transferExponent p + liftLoss Λ j)) ≤
      2 * D.loss p - D.gain p := by
    calc
      _ ≤ ∑ _j ∈ range D.m, (2 * D.loss p - D.gain p) / D.m := sum_le_sum hOld
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul, mul_div_cancel₀ _ hm_pos.ne']
  change GaugeLe 1 ((p : ℝ) ^ (2 * D.loss p - D.gain p - gain)) _
  refine (H.gaugeLe_scaledHeckeOperator_pow_finite_transfer hQ hΛ.toIsMarked hv).rpow_mono ?_
  calc
    (∑ j ∈ range D.m, (#Λ * (u j : ℝ) + liftLoss Λ j)) =
        (∑ j ∈ range D.m, (#Λ * D.transferExponent p + liftLoss Λ j)) - gain := by
      dsimp only [gain]
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun j hj ↦ ?_
      have hu : u j ≤ D.transferExponent p :=
        mul_le_transferExponent (D := D) (p := p) (Nat.succ_le_of_lt (mem_range.1 hj))
      simp only [Nat.cast_mul, Nat.cast_sub hu]
      ring
    _ ≤ _ := sub_le_sub_right hSum _

open scoped Pointwise in
/-- The collision-exponent multiple satisfies the improved bound
on the original sum of integral source submodules. -/
theorem IsChainDatum.gaugeLe_compositeLift_of_isFullMark_finite_transfer
    (H : IsChainDatum ϑ Ψ) (hQ : p.Coprime ϑ.normQ) (hΛ : D.IsFullMark Λ) {φ : D.SourceForm}
    (hφ : φ ∈ D.integralSourceForms.map ((Λ.attach.toList.map hΛ.scaledHeckeOperator).prod ^ D.m) ⊔
      (p : embValRing) ^ D.collisionExponent p • D.integralSourceForms) :
    let u (j : ℕ) := (j + 1) * (D.f * D.ceilLogLifts p * D.t)
    let gain : ℝ := ∑ j ∈ range D.m, ↑(#Λ * (D.transferExponent p - u j))
    GaugeLe 1 ((p : ℝ) ^ (2 * D.loss p - D.gain p - gain))
      (compositeLift ϑ Ψ φ) := by
  obtain ⟨Ψ', hWeak, hEq⟩ := H.exists_isWeakChainDatum_compositeLift_eq
  obtain ⟨u, hu, v, hv, rfl⟩ : ∃ u ∈ D.integralSourceForms, ∃ v ∈ D.integralSourceForms,
      ((Λ.attach.toList.map hΛ.scaledHeckeOperator).prod ^ D.m) u +
        (p : ℂ) ^ D.collisionExponent p • v = φ := by
    obtain ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, hSum⟩ := mem_sup.1 hφ
    exact ⟨u, hu, v, hv, hSum⟩
  dsimp only
  rw [hEq, map_add]
  exact (hWeak.gaugeLe_restrictedChain_of_isFullMark_finite_transfer hQ hu hΛ).add
    ((hWeak.gaugeLe_pow_collisionExponent_smul hQ hv hΛ.isSmallNonsplit).rpow_mono (by
      have hGain := hΛ.toIsMarked.sum_liveTransferCredit_le_loss
      linarith))

end New.Data
