import New.UpperBound.Divisibility.EdgeColengthQuotientReadback

/-!
# The native quotient unit fits the exact basis width

The unit row has one entry for each vector of the chosen integral
basis. Its exact bound therefore uses the actual degree of the local
field, the bound used by the finite unit search.
-/

noncomputable section

namespace New

open Module Padic

set_option autoImplicit false

variable {p : ℕ} [Fact p.Prime]
  (L : IntermediateField ℚ_[p] (PadicAlgCl p)) [Module.Finite ℚ_[p] L]

/-- The genuine quotient unit has a code at the actual basis width
and reads as the same unit in the actual residue quotient. -/
theorem exists_bounded_padic_residue_unit_word (h : ℕ) (hh : 0 < h) :
    ∃ U < (p^h)^finrank ℚ_[p] L, readPadicResidueWordRow L h U 0 = 1 := by
  let unit (_ : Fin 1) : integralClosure ℤ_[p] L := 1
  refine ⟨vacuumSampleResidueWord L h unit, ?_, ?_⟩
  · simpa only [one_mul] using vacuumSampleResidueWord_lt L h _ hh le_rfl unit
  · rw [← (Ideal.Quotient.mk (padicResidueIdeal L h)).map_one]
    exact readPadicResidueWordRow_eq L h _ _ _ (by
      simpa only [Fin.val_zero, Nat.mul_zero, Nat.add_zero] using vacuumSampleResidueWord_digit L h unit 0)

end New

end
