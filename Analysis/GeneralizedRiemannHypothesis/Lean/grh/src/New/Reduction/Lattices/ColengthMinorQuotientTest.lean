import New.Reduction.Lattices.ColengthMinorResidueTest

/-!
# Quotient-ring validation of the selected colength determinant

At cost `e` the finite test asks whether the determinant can be
multiplied to `p^e` modulo `p^(e+1)`. A lifted solution changes the
target by a unit factor of the form `1 - p*c`.
-/

namespace New

open Matrix Submodule
open scoped Pointwise

variable {O : Type*} [CommRing O] [IsLocalRing O]

/-- The divisibility test can be carried out entirely in the residue
ring at one prime power past the tested cost. -/
theorem dvd_primePow_iff_quotient_dvd {p : O} (hp : ¬IsUnit p) (x : O) (e : ℕ) :
    let K := Ideal.span ({p^(e+1)} : Set O)
    x ∣ p^e ↔ Ideal.Quotient.mk K x ∣ Ideal.Quotient.mk K (p^e) := by
  let K := Ideal.span ({p^(e+1)} : Set O)
  let q := Ideal.Quotient.mk K
  change x ∣ p^e ↔ q x ∣ q (p^e)
  refine ⟨map_dvd q, ?_⟩
  rintro ⟨y, hy⟩
  obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective y
  have hEq : q (p^e) = q (x*w) := by simpa only [map_mul] using hy
  have hDiff : p^(e+1) ∣ p^e - x*w :=
    Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 hEq)
  obtain ⟨c, hc⟩ := hDiff
  have hP : p ∈ IsLocalRing.maximalIdeal O := hp
  obtain ⟨u, hu⟩ := IsLocalRing.isUnit_one_sub_self_of_mem_nonunits (p*c)
    ((IsLocalRing.maximalIdeal O).mul_mem_right c hP)
  have hRel : x*w = p^e * (1 - p*c) := by
    calc
      _ = p^e - (p^e - x*w) := by rw [sub_sub_cancel]
      _ = p^e - p^(e+1)*c := by rw [hc]
      _ = _ := by rw [pow_succ]; ring
  refine ⟨w * (↑u⁻¹ : O), ?_⟩
  calc
    _ = (p^e * (1 - p*c)) * (↑u⁻¹ : O) := by rw [← hu]; simp [mul_assoc]
    _ = _ := by rw [← hRel, mul_assoc]

variable {I : Type*} [Fintype I] [DecidableEq I] [IsDomain O] [ValuationRing O]

omit [IsLocalRing O] in
/-- The exact certificate is a selection and a quotient witness in the
same finite residue matrix at precision `p^(e+1)`. -/
theorem colengthDvd_modulo_primePow_iff_quotient_selected_minor {p : O} (hp : ¬IsUnit p)
    (j e : ℕ) (A : Matrix I I O) :
    let K := Ideal.span ({p^(e+1)} : Set O)
    let q := Ideal.Quotient.mk K
    ColengthDvd (⊤ : Submodule O (I → O)) (A.mulVecLin.range ⊔ p^j • ⊤) (p^e) ↔
      ∃ s : I → I ⊕ I,
        ((colengthAugmentedMatrix A (p^j)).submatrix id s |>.map q).det ∣ q (p^e) := by
  dsimp only
  rw [colengthDvd_modulo_iff_exists_selected_minor]
  refine exists_congr fun s ↦ ?_
  let B := (colengthAugmentedMatrix A (p^j)).submatrix id s
  have h := dvd_primePow_iff_quotient_dvd hp B.det e
  dsimp only at h
  rw [RingHom.map_det] at h
  exact h

end New
