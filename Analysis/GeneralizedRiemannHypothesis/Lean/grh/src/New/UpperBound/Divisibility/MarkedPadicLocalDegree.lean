import New.UpperBound.Divisibility.MarkedPadicPowerBasisInput
import New.UpperBound.Divisibility.PadicDenseResidue
import New.Derivatives.Field.PrimeDecomposition

/-!
# The exact marked local degree

Reduction of the original localized valuation ring surjects onto
the residue field of its generated p-adic integral closure. The
original marked Frobenius order is therefore the local field degree.
-/

noncomputable section

namespace New.Data

open Module Padic NumberField IsLocalRing IntermediateField NormedField

set_option autoImplicit false
set_option maxHeartbeats 730000

variable {P : Parameters} {D : Data P} {p : ℕ} [Fact p.Prime] [PadicPlace p]
  {Λ : Finset (FinPlace D.E)} {l : FinPlace D.E}

/-- The local degree used by the original marked integral ring is the
order of the actual marked cyclotomic Frobenius. -/
theorem IsMarked.finrank_generated_padic_field (mark : D.IsMarked Λ) (hl : l ∈ Λ)
    (σ : D.E →+* PadicAlgCl p) (hσ : placeOfEmb σ = l) :
    finrank ℚ_[p] (adjoin ℚ_[p] (Set.range σ)) = orderOf (D.placeOfInt (-p)) := by
  let L := adjoin ℚ_[p] (Set.range σ)
  let O := l.valuationSubringAtPrime D.E
  have vEq : (NormedField.valuation.comap σ).IsEquiv (l.valuation D.E) := hσ ▸ isEquiv_placeOfEmb σ
  have inO (x : D.E) : x ∈ O ↔ ‖σ x‖ ≤ 1 := by
    rw [show O = (l.valuation D.E).valuationSubring from l.valuationSubringAtPrime_eq_valuationSubring,
      Valuation.mem_valuationSubring_iff]
    have compare := vEq x 1
    change ‖σ x‖₊ ≤ ‖σ 1‖₊ ↔ l.valuation D.E x ≤ l.valuation D.E 1 at compare
    rw [map_one, nnnorm_one, map_one] at compare
    exact compare.symm.trans NNReal.coe_le_coe.symm
  have dense : L ≤ Subfield.toIntermediateField _ (padic_mem_topologicalClosure σ.fieldRange) := by
    rw [adjoin_le_iff]
    exact subset_closure
  have localCard := card_residueField_of_dense_padic σ O inO
    (fun _ hx ↦ dense hx) (mark.prime_dvd_iff_nonunit_generated_padic_field hl σ hσ)
  have globalCard : Nat.card (ResidueField O) = p ^ orderOf (D.placeOfInt (-p)) := by
    have evenOrder : 2 ∣ orderOf (D.placeOfInt (-p)) :=
      D.m_even.two_dvd.trans mark.isExceptional.m_dvd_orderOf
    calc
      Nat.card (ResidueField O) = l.q :=
        (Nat.card_congr (IsLocalization.AtPrime.equivQuotMaximalIdeal l.asIdeal O).toEquiv).symm
      _ = p ^ (orderOf (D.placeOfInt (-p))).lcm 2 :=
        Parameters.q_eq_pow_lcm_of_inert (mark.natCast_mem_asIdeal hl) mark.isExceptional.chiK_eq_neg_one
      _ = _ := by rw [Nat.lcm_eq_left evenOrder]
  apply Nat.pow_right_injective (Fact.out : p.Prime).one_lt
  exact localCard.symm.trans globalCard

/-- The exact local degree is the order of the negative marked
prime in the unit group modulo the original conductor. -/
theorem IsMarked.localDegree_eq_conductorOrder (mark : D.IsMarked Λ) (hl : l ∈ Λ)
    (σ : D.E →+* PadicAlgCl p) (hσ : placeOfEmb σ = l) :
    1 < D.q₁ ∧ ∃ u : (ZMod D.q₁)ˣ, (u : ZMod D.q₁) = -(p : ZMod D.q₁) ∧
      finrank ℚ_[p] (adjoin ℚ_[p] (Set.range σ)) = orderOf u := by
  let u := P.placeMulEquiv D.towerExp (D.placeOfInt (-p))
  have huge : 18480 ≤ D.q₁ := Nat.le_of_dvd (NeZero.pos _) (P.dvd_q₀.mul_right _)
  refine ⟨by omega, u, ?_, ?_⟩
  · have hp : ¬p ∣ D.q₁ := fun h ↦
      Parameters.not_dvd_q₁_mul_d_of_inert (s := D.towerExp) mark.isExceptional.chiK_eq_neg_one
        (dvd_mul_of_dvd_left h _)
    simpa only [u, Int.cast_neg, Int.cast_natCast] using
      Parameters.placeMulEquiv_placeOfInt (s := D.towerExp)
        (Parameters.isCoprime_q₀_of_not_dvd hp).neg_left
  · rw [mark.finrank_generated_padic_field hl σ hσ]
    exact ((P.placeMulEquiv D.towerExp).orderOf_eq _).symm

end New.Data

end
