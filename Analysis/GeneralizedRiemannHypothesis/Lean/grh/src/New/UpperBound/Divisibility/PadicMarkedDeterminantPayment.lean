import New.UpperBound.Divisibility.PadicResidueMonicWords

/-! Pack the actual original selected determinant's budget multiplier
in the same marked local power basis at the original precision. -/

noncomputable section

namespace New

open Padic IntermediateField Matrix Polynomial

set_option autoImplicit false
set_option maxHeartbeats 640000

variable {p : ℕ} [Fact p.Prime] [PadicPlace p]
  (L : IntermediateField ℚ_[p] (PadicAlgCl p))

/-- An original selected source determinant divisor remains a divisor
of the same power after lifting the actual matrix entries into the
marked local integral algebra. -/
theorem marked_lift_det_dvd_source_budget {m : ℕ}
    (A : Matrix (Fin m) (Fin m) embValRing)
    (B : Matrix (Fin m) (Fin m) (integralClosure ℤ_[p] L))
    (read : ∀ i j, padicIntegralClosureMap L (B i j) = ιₚ (A i j : ℂ))
    (e : ℕ) (detBound : A.det ∣ (p : embValRing)^e) :
    B.det ∣ (p : integralClosure ℤ_[p] L)^e := by
  let v := ιₚ.comp embValRing.subtype
  have mapped : B.map (padicIntegralClosureMap L) = A.map v := by
    ext i j
    exact read i j
  have sameDet : padicIntegralClosureMap L B.det = v A.det := by
    rw [RingHom.map_det, RingHom.map_det, show (padicIntegralClosureMap L).mapMatrix B = B.map _ from rfl,
      show v.mapMatrix A = A.map v from rfl, mapped]
  let integralOrder := (Valuation.integer.integers ((NormedField.valuation (K := ℂ_[p])).comap ιₚ))
  apply (padicIntegralClosure_dvd_iff L _ _).2
  have h := integralOrder.dvd_iff_le.1 detBound
  change ‖v ((p : embValRing)^e)‖₊ ≤ ‖v A.det‖₊ at h
  have compare : ‖v ((p : embValRing)^e)‖ ≤ ‖v A.det‖ := by exact_mod_cast h
  simpa only [sameDet, map_pow, map_natCast] using compare

/-- The literal budget multiplier fits in one packed vector word at
precision `p^(e+1)`. Its quotient product with the original selected
determinant is the actual scalar `p^e`. -/
theorem padic_monic_paid_word_of_source_det {m : ℕ} {F : ℤ_[p][X]}
    (presentation : IsAdjoinRootMonic (integralClosure ℤ_[p] L) F)
    (A : Matrix (Fin m) (Fin m) embValRing)
    (B : Matrix (Fin m) (Fin m) (integralClosure ℤ_[p] L))
    (read : ∀ i j, padicIntegralClosureMap L (B i j) = ιₚ (A i j : ℂ))
    (e : ℕ) (detBound : A.det ∣ (p : embValRing)^e) :
    let h := e+1
    let Q := Ideal.Quotient.mk (padicResidueIdeal L h)
    ∃ W < (p^h)^F.natDegree,
      (B.map Q).det * readPadicMonicWordRow L presentation h W 0 = (p : PadicResidueQuotient L h)^e := by
  intro h Q
  obtain ⟨w, hw⟩ := marked_lift_det_dvd_source_budget L A B read e detBound
  let word := padicMonicRawWord L presentation h (fun _ : Fin 1 ↦ w)
  refine ⟨word, ?_, ?_⟩
  · simpa only [one_mul] using
      padic_monic_raw_word_lt L presentation h (show 0 < h from Nat.succ_pos e) (fun _ : Fin 1 ↦ w)
  · have hread : readPadicMonicWordRow L presentation h word 0 = Q w := by
      simpa only [Fin.val_zero, mul_zero] using
        read_padic_monic_raw_word_row L presentation h (fun _ : Fin 1 ↦ w) (0 : Fin 1)
    have hdet : Q B.det = (B.map Q).det := by
      change Q B.det = (Q.mapMatrix B).det
      exact RingHom.map_det (R := integralClosure ℤ_[p] L) (S := PadicResidueQuotient L h) Q B
    rw [← hdet, hread, ← map_mul, ← hw, map_pow, map_natCast]

end New

end
