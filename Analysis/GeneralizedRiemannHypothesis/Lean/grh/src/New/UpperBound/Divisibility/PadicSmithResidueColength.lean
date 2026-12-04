import New.Reduction.Lattices.ColengthSmithResidueFactorization
import New.Reduction.Lattices.ColengthSmithQuotientCarry
import New.Derivatives.FormalGroup.FiniteJetValuationComparison

/-! Reach the original colength predicate from the finite Smith and
coordinate-basis carry on the same marked local matrix. -/

noncomputable section

namespace New

open Matrix Padic

set_option autoImplicit false

variable {p : ℕ} [Fact p.Prime] (L : IntermediateField ℚ_[p] (PadicAlgCl p))
  {m : ℕ}

private abbrev Integers := integralClosure ℤ_[p] L

/-- The finite factorization and its coordinate-basis carry certify the
original integral selected image at the paid determinant precision.
The carry acts on the transpose of the emitted left projection. -/
theorem colengthDvd_of_padic_smith_residue_factorization
    (e : ℕ) (B G N : Matrix (Fin m) (Fin m) (Integers L)) (σ : Equiv.Perm (Fin m)) (E : Fin m → ℕ)
    (uniformizer : ∀ x : Integers L, ¬IsUnit x → (p : Integers L) ∣ x)
    (budget : (∑ j, E j) ≤ e)
    (U : Matrix (Fin m) (Fin m) (PadicResidueQuotient L (e+1))) :
    let Q := Ideal.Quotient.mk (padicResidueIdeal L (e+1))
    IsUnit (Q.mapMatrix G).det →
    IsUnit (Q.mapMatrix N).det →
    Q.mapMatrix (G * B.submatrix id σ) = Q.mapMatrix (diagonal (fun i => (p : Integers L)^(E i)) * N) →
    U.det ∣ Q ((p : Integers L)^e) →
    (∀ i j, Q ((p : Integers L)^(E j)) ∣ (U * Q.mapMatrix G.transpose) i j) →
    ColengthDvd (⊤ : Submodule (Integers L) (Fin m → Integers L)) B.mulVecLin.range ((p : Integers L)^e) := by
  intro Q unitG unitN factor carryDet carry
  let : ValuationRing (Integers L) := ValuationRing.iff_dvd_total.2 ⟨fun x y => by
    rw [padicIntegralClosure_dvd_iff, padicIntegralClosure_dvd_iff]
    exact le_total _ _⟩
  have hp : ¬IsUnit (p : Integers L) := by
    rw [isUnit_iff_dvd_one, padicIntegralClosure_dvd_iff, map_one, map_natCast, norm_one]
    exact not_le_of_gt norm_p_lt_one
  have bounds (i : Fin m) : E i ≤ e :=
    (Finset.single_le_sum (f := E) (fun j _ => Nat.zero_le (E j)) (Finset.mem_univ i)).trans budget
  obtain ⟨g, projected, exactImage⟩ :=
    smith_projection_of_paid_residue_factorization (p : Integers L) e B G N σ E hp uniformizer bounds unitG unitN factor
  let Y : Matrix (Fin m) (Fin m) (Integers L) := fun i j => (g⁻¹.val *ᵥ Pi.single i 1) j
  have transpose : Y = G.transpose := by
    ext i j
    simp [Y, projected, mulVec, dotProduct, Pi.single_apply, mul_ite]
  have carry' (i j : Fin m) : Q ((p : Integers L)^(E j)) ∣ (U * Y.map Q) i j := by
    rw [transpose]
    exact carry i j
  exact colengthDvd_of_smith_quotient_basis hp e B g E budget exactImage U carryDet carry'

/-- The same computed projection can supply the original determinant
witness directly. Its diagonal image uses only the paid exponent
word and already lies in the original selected submodule. -/
theorem colengthDvd_of_padic_smith_residue_diagonal
    (e : ℕ) (B G N : Matrix (Fin m) (Fin m) (Integers L)) (σ : Equiv.Perm (Fin m)) (E : Fin m → ℕ)
    (uniformizer : ∀ x : Integers L, ¬IsUnit x → (p : Integers L) ∣ x)
    (budget : (∑ j, E j) ≤ e) :
    let Q := Ideal.Quotient.mk (padicResidueIdeal L (e+1))
    IsUnit (Q.mapMatrix G).det →
    IsUnit (Q.mapMatrix N).det →
    Q.mapMatrix (G * B.submatrix id σ) = Q.mapMatrix (diagonal (fun i => (p : Integers L)^(E i)) * N) →
    ColengthDvd (⊤ : Submodule (Integers L) (Fin m → Integers L)) B.mulVecLin.range ((p : Integers L)^e) := by
  intro Q unitG unitN factor
  let : ValuationRing (Integers L) := ValuationRing.iff_dvd_total.2 ⟨fun x y => by
    rw [padicIntegralClosure_dvd_iff, padicIntegralClosure_dvd_iff]
    exact le_total _ _⟩
  have hp : ¬IsUnit (p : Integers L) := by
    rw [isUnit_iff_dvd_one, padicIntegralClosure_dvd_iff, map_one, map_natCast, norm_one]
    exact not_le_of_gt norm_p_lt_one
  have bounds (i : Fin m) : E i ≤ e :=
    (Finset.single_le_sum (f := E) (fun j _ => Nat.zero_le (E j)) (Finset.mem_univ i)).trans budget
  obtain ⟨g, _, exactImage⟩ :=
    smith_projection_of_paid_residue_factorization (p : Integers L) e B G N σ E hp uniformizer bounds unitG unitN factor
  let D := diagonal (fun i => (p : Integers L)^(E i))
  let M := g.val * D
  have unitDet := (Matrix.isUnit_iff_isUnit_det g.val).mp g.isUnit
  have paid : M.det ∣ (p : Integers L)^e := by
    rw [show M = g.val * D from rfl, det_mul, unitDet.mul_left_dvd]
    change (diagonal (fun i => (p : Integers L)^(E i))).det ∣ (p : Integers L)^e
    rw [det_diagonal, Finset.prod_pow_eq_pow_sum]
    exact pow_dvd_pow _ budget
  refine ColengthDvd.of_det_dvd (A := M) paid ?_
  rintro _ ⟨w, rfl⟩
  refine (exactImage _).2 fun j => ?_
  change (p : Integers L)^(E j) ∣ (g⁻¹.val *ᵥ ((g.val * D) *ᵥ w)) j
  have cancel : g⁻¹.val * g.val = 1 := congrArg Units.val (inv_mul_cancel g)
  rw [mulVec_mulVec, ← Matrix.mul_assoc, cancel, one_mul]
  simpa only [D, mulVec_diagonal] using dvd_mul_right ((p : Integers L)^(E j)) (w j)

/-- Use the finite Smith matrices directly in the original local
quotient. Lifting their entries gives the integral witness
without an extra source matrix or compatibility hypothesis. -/
theorem colengthDvd_of_padic_smith_quotient_diagonal
    (e : ℕ) (B : Matrix (Fin m) (Fin m) (Integers L))
    (G N : Matrix (Fin m) (Fin m) (PadicResidueQuotient L (e+1))) (σ : Equiv.Perm (Fin m)) (E : Fin m → ℕ)
    (uniformizer : ∀ x : Integers L, ¬IsUnit x → (p : Integers L) ∣ x)
    (budget : (∑ j, E j) ≤ e) :
    let Q := Ideal.Quotient.mk (padicResidueIdeal L (e+1))
    IsUnit G.det →
    IsUnit N.det →
    (G * Q.mapMatrix B).submatrix id σ = diagonal (fun i => Q ((p : Integers L)^(E i))) * N →
    ColengthDvd (⊤ : Submodule (Integers L) (Fin m → Integers L)) B.mulVecLin.range ((p : Integers L)^e) := by
  intro Q unitG unitN factor
  let D := diagonal (fun i : Fin m => (p : Integers L)^(E i))
  let G₀ : Matrix (Fin m) (Fin m) (Integers L) := Matrix.of fun i j => Quotient.out (G i j)
  let N₀ : Matrix (Fin m) (Fin m) (Integers L) := Matrix.of fun i j => Quotient.out (N i j)
  have readG : Q.mapMatrix G₀ = G := by
    ext i j
    exact Ideal.Quotient.mk_out (G i j)
  have readN : Q.mapMatrix N₀ = N := by
    ext i j
    exact Ideal.Quotient.mk_out (N i j)
  have left : Q.mapMatrix (G₀ * B.submatrix id σ) = (G * Q.mapMatrix B).submatrix id σ := by
    rw [map_mul, readG]
    ext i j
    simp only [Matrix.mul_apply, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.submatrix_apply, id_eq]
  have right : Q.mapMatrix (D * N₀) = diagonal (fun i => Q ((p : Integers L)^(E i))) * N := by
    rw [map_mul, readN]
    congr 1
    ext i j
    change Q (if i = j then (p : Integers L)^(E i) else 0) =
      if i = j then Q ((p : Integers L)^(E i)) else 0
    by_cases same : i = j
    · simp only [if_pos same]
    · simpa only [if_neg same] using Q.map_zero
  apply colengthDvd_of_padic_smith_residue_diagonal L e B G₀ N₀ σ E uniformizer budget
  · rwa [readG]
  · rwa [readN]
  · exact left.trans (factor.trans right.symm)

end New

end
