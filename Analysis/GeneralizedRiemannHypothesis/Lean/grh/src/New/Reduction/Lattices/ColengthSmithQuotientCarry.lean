import New.Reduction.Lattices.ColengthMinorQuotientTest

/-! Read a computed quotient carrier on the original Smith projection as a colength witness. -/

noncomputable section

namespace New

open Matrix Finset

set_option autoImplicit false
set_option maxHeartbeats 520000

variable {O I : Type*} [CommRing O] [IsLocalRing O] [Fintype I] [DecidableEq I]

omit [IsLocalRing O] in
/-- A restriction below the supplied precision survives lifting a
representative from the prime-power quotient. -/
theorem primePow_dvd_of_quotient_dvd {p x : O} {j h : ℕ} (hj : j ≤ h) :
    let Q := Ideal.Quotient.mk (Ideal.span ({p^h} : Set O))
    Q (p^j) ∣ Q x → p^j ∣ x := by
  intro Q hx
  obtain ⟨u, hu⟩ := hx
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective u
  have same : Q x = Q (p^j * y) := by simpa only [map_mul] using hu
  have diff : p^h ∣ x - p^j*y := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 same)
  simpa only [sub_add_cancel] using
    dvd_add ((pow_dvd_pow p hj).trans diff) (dvd_mul_right (p^j) y)

/-- The literal quotient carrier lifts to a native carrying matrix
on the same source family, with the same determinant cost. -/
theorem exists_carry_of_smith_quotient {p : O} (hp : ¬IsUnit p) (e : ℕ)
    (A : Matrix I I O) (g : (Matrix I I O)ˣ) (E : I → ℕ) (budget : (∑ j, E j) ≤ e)
    (projection : ∀ x : I → O, x ∈ A.mulVecLin.range ↔
      ∀ j, p^(E j) ∣ (g⁻¹.val *ᵥ x) j)
    {J : Type*} [Fintype J] [DecidableEq J] (x : J → I → O) :
    let Q := Ideal.Quotient.mk (Ideal.span ({p^(e+1)} : Set O))
    let Y : Matrix J I O := fun i j ↦ (g⁻¹.val *ᵥ x i) j
    ∀ (U : Matrix J J _),
      U.det ∣ Q (p^e) →
      (∀ i j, Q (p^(E j)) ∣ (U * Y.map Q) i j) →
      ∃ K : Matrix J J O, K.map Q = U ∧ K.det ∣ p^e ∧
        ∀ i, (∑ k, K i k • x k) ∈ A.mulVecLin.range := by
  intro Q Y U detBound carries
  choose lift read using fun i k ↦ Ideal.Quotient.mk_surjective (U i k)
  let K : Matrix J J O := lift
  have matrixRead : K.map Q = U := by
    ext i k
    exact read i k
  have detRead : Q K.det = U.det := by
    rw [RingHom.map_det, show Q.mapMatrix K = K.map Q from rfl, matrixRead]
  have hDet : K.det ∣ p^e :=
    (dvd_primePow_iff_quotient_dvd hp K.det e).2 (detRead.symm ▸ detBound)
  refine ⟨K, matrixRead, hDet, fun i ↦ (projection _).2 fun j ↦ ?_⟩
  have mapped : (K * Y).map Q = U * Y.map Q := by
    rw [Matrix.map_mul, matrixRead]
  have readCell : Q ((K * Y) i j) = (U * Y.map Q) i j :=
    congrArg (fun M : Matrix J I _ ↦ M i j) mapped
  have divDigit : p^(E j) ∣ (K * Y) i j := by
    apply primePow_dvd_of_quotient_dvd ((single_le_sum (f := E) (fun k _ ↦ Nat.zero_le (E k))
      (mem_univ j)).trans (budget.trans (Nat.le_succ e)))
    rw [readCell]
    exact carries i j
  have projected : (g⁻¹.val *ᵥ (∑ k, K i k • x k)) j = (K * Y) i j := by
    change (g⁻¹.val.mulVecLin (∑ k, K i k • x k)) j = (K * Y) i j
    rw [map_sum]
    simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mul_apply]
    rfl
  rw [projected]
  exact divDigit

/-- A verified quotient carrier for each given projected family
supplies the original colength predicate with the same exponent. -/
theorem colengthDvd_of_smith_quotient_carries {p : O} (hp : ¬IsUnit p) (e : ℕ)
    (A : Matrix I I O) (g : (Matrix I I O)ˣ) (E : I → ℕ) (budget : (∑ j, E j) ≤ e)
    (projection : ∀ x : I → O, x ∈ A.mulVecLin.range ↔
      ∀ j, p^(E j) ∣ (g⁻¹.val *ᵥ x) j) :
    let Q := Ideal.Quotient.mk (Ideal.span ({p^(e+1)} : Set O))
    (∀ (n : ℕ) (x : Fin n → I → O),
      let Y : Matrix (Fin n) I O := fun i j ↦ (g⁻¹.val *ᵥ x i) j
      ∃ U : Matrix (Fin n) (Fin n) _, U.det ∣ Q (p^e) ∧
        ∀ i j, Q (p^(E j)) ∣ (U * Y.map Q) i j) →
    ColengthDvd (⊤ : Submodule O (I → O)) A.mulVecLin.range (p^e) := by
  intro Q cert n x _
  obtain ⟨U, hDet, hCarry⟩ := cert n x
  obtain ⟨K, _, hK, read⟩ := exists_carry_of_smith_quotient hp e A g E budget projection x U hDet hCarry
  exact ⟨K, hK, read⟩

omit [IsLocalRing O] in
/-- The finite quotient carrier for the original coordinate basis
suffices for the full colength predicate. Its lifted rows generate
a submodule of the original selected image. -/
theorem colengthDvd_of_smith_quotient_basis [IsDomain O] [ValuationRing O]
    {p : O} (hp : ¬IsUnit p) (e : ℕ) (A : Matrix I I O) (g : (Matrix I I O)ˣ)
    (E : I → ℕ) (budget : (∑ j, E j) ≤ e)
    (projection : ∀ x : I → O, x ∈ A.mulVecLin.range ↔
      ∀ j, p^(E j) ∣ (g⁻¹.val *ᵥ x) j) :
    let Q := Ideal.Quotient.mk (Ideal.span ({p^(e+1)} : Set O))
    let x (i : I) := Pi.single i (1 : O)
    let Y : Matrix I I O := fun i j ↦ (g⁻¹.val *ᵥ x i) j
    ∀ U : Matrix I I _, U.det ∣ Q (p^e) →
      (∀ i j, Q (p^(E j)) ∣ (U * Y.map Q) i j) →
      ColengthDvd (⊤ : Submodule O (I → O)) A.mulVecLin.range (p^e) := by
  intro Q x Y U hDet hCarry
  obtain ⟨K, _, hK, rows⟩ := exists_carry_of_smith_quotient hp e A g E budget projection x U hDet hCarry
  refine ColengthDvd.of_det_dvd (A := K.transpose) (by simpa only [Matrix.det_transpose] using hK) ?_
  rw [Matrix.range_mulVecLin]
  refine Submodule.span_le.2 ?_
  rintro _ ⟨i, rfl⟩
  have row : (∑ j, K i j • x j) = K.transpose.col i := by
    ext j
    simp [x, Matrix.col, Finset.sum_apply, Pi.single_apply, Pi.smul_apply, smul_eq_mul, mul_ite]
  exact row ▸ rows i

end New

end
