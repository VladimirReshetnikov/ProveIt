import New.Reduction.Lattices.ColengthSmithQuotientCarry
import New.UpperBound.Divisibility.PadicResidueMonicWords
import New.Derivatives.FormalGroup.FiniteJetValuationComparison

/-! Pack the actual Smith projection of the coordinate basis in the original monic quotient. -/

noncomputable section

namespace New

open Matrix Padic Polynomial

set_option autoImplicit false
set_option maxHeartbeats 520000

open scoped BigOperators Polynomial

variable {p : ℕ} [Fact p.Prime] (L : IntermediateField ℚ_[p] (PadicAlgCl p))
  {F : ℤ_[p][X]} {m : ℕ}

private abbrev Integers := integralClosure ℤ_[p] L

private def smithBasisEntry (g : (Matrix (Fin m) (Fin m) (Integers L))ˣ)
    (z : Fin (m*m)) : Integers L :=
  let ij : Fin m × Fin m := finProdFinEquiv.symm z
  g⁻¹.val ij.2 ij.1

/-- Pack the literal inverse Smith matrix on the original coordinate
basis with the source column index varying before the row index. -/
def padicSmithBasisWord (presentation : IsAdjoinRootMonic (Integers L) F)
    (h : ℕ) (g : (Matrix (Fin m) (Fin m) (Integers L))ˣ) : ℕ :=
  padicMonicRawWord L presentation h (smithBasisEntry L g)

theorem padic_smith_basis_word_lt (presentation : IsAdjoinRootMonic (Integers L) F)
    (h : ℕ) (hh : 0 < h) (g : (Matrix (Fin m) (Fin m) (Integers L))ˣ) :
    padicSmithBasisWord L presentation h g < (p^h)^((m*m)*F.natDegree) :=
  padic_monic_raw_word_lt L presentation h hh (smithBasisEntry L g)

/-- The address of row `i`, source coordinate `j` reads exactly
the projection of the original `i`-th coordinate basis vector. -/
theorem padic_smith_basis_word_at (presentation : IsAdjoinRootMonic (Integers L) F)
    (h : ℕ) (g : (Matrix (Fin m) (Fin m) (Integers L))ˣ) (i j : Fin m) :
    readPadicMonicWordRow L presentation h (padicSmithBasisWord L presentation h g)
      (F.natDegree*(j.val+m*i.val)) =
      Ideal.Quotient.mk (padicResidueIdeal L h) ((g⁻¹.val *ᵥ Pi.single i 1) j) := by
  let z : Fin (m*m) := finProdFinEquiv (i,j)
  have read := read_padic_monic_raw_word_row L presentation h (smithBasisEntry L g) z
  have coordinate : (g⁻¹.val *ᵥ Pi.single i 1) j = g⁻¹.val j i := by
    simp [mulVec, dotProduct, Pi.single_apply, mul_ite]
  rw [coordinate]
  simpa [padicSmithBasisWord, smithBasisEntry, z] using read

/-- The exact packed input and computed quotient carrier certify the
original local selected image via the original coordinate basis. -/
theorem colengthDvd_of_padic_smith_basis_word (presentation : IsAdjoinRootMonic (Integers L) F)
    (e : ℕ) (B : Matrix (Fin m) (Fin m) (Integers L))
    (g : (Matrix (Fin m) (Fin m) (Integers L))ˣ) (E : Fin m → ℕ) (budget : (∑ j, E j) ≤ e)
    (projection : ∀ x : Fin m → Integers L, x ∈ B.mulVecLin.range ↔
      ∀ j, (p : Integers L)^(E j) ∣ (g⁻¹.val *ᵥ x) j)
    (U : Matrix (Fin m) (Fin m) (PadicResidueQuotient L (e+1))) :
    let Q := Ideal.Quotient.mk (padicResidueIdeal L (e+1))
    let W : Matrix (Fin m) (Fin m) (PadicResidueQuotient L (e+1)) := fun i j =>
      readPadicMonicWordRow L presentation (e+1) (padicSmithBasisWord L presentation (e+1) g)
        (F.natDegree*(j.val + m*i.val))
    U.det ∣ Q ((p : Integers L)^e) →
    (∀ i j, Q ((p : Integers L)^(E j)) ∣ (U * W) i j) →
    ColengthDvd (⊤ : Submodule (Integers L) (Fin m → Integers L)) B.mulVecLin.range ((p : Integers L)^e) := by
  intro Q W hDet hCarry
  let : ValuationRing (Integers L) := ValuationRing.iff_dvd_total.2 ⟨fun x y => by
    rw [padicIntegralClosure_dvd_iff, padicIntegralClosure_dvd_iff]
    exact le_total _ _⟩
  have hp : ¬IsUnit (p : Integers L) := by
    rw [isUnit_iff_dvd_one, padicIntegralClosure_dvd_iff, map_one, map_natCast, norm_one]
    exact not_le_of_gt norm_p_lt_one
  let Y : Matrix (Fin m) (Fin m) (Integers L) := fun i j => (g⁻¹.val *ᵥ Pi.single i 1) j
  have matrixRead : W = Y.map Q := by
    ext i j
    exact padic_smith_basis_word_at L presentation (e+1) g i j
  exact colengthDvd_of_smith_quotient_basis hp e B g E budget projection U hDet (matrixRead ▸ hCarry)

end New

end
