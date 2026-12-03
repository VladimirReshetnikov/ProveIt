import New.UpperBound.Divisibility.HeckeTransferFiniteLocalTable

/-!
# Prime-power divisibility in the marked Hecke transfer row

The finite residue coordinates detect actual prime-power divisibility
of a coefficient in the source integral ring.
-/

noncomputable section

open NumberField Padic Module

namespace New

variable {p : ℕ} [Fact p.Prime]
variable (L : IntermediateField ℚ_[p] (PadicAlgCl p)) [Module.Finite ℚ_[p] L]

/-- Equal coordinates modulo the prime power give an actual multiple
of the same prime power in the integral basis. -/
theorem exists_sub_eq_primePow_smul_of_padicResidueCoordinates_eq (h : ℕ)
    {x y : integralClosure ℤ_[p] L}
    (heq : padicResidueCoordinates L h x = padicResidueCoordinates L h y) :
    ∃ z : integralClosure ℤ_[p] L, x - y = ((p : ℤ_[p])^h) • z := by
  let b := padicResidueBasis L
  have hd (i : Fin (finrank ℚ_[p] L)) : (p : ℤ_[p])^h ∣ b.repr (x - y) i := by
    rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker]
    simp only [map_sub, Finsupp.sub_apply]
    exact sub_eq_zero.mpr (congrFun heq i)
  choose z hz using hd
  let c : Fin (finrank ℚ_[p] L) →₀ ℤ_[p] := Finsupp.equivFunOnFinite.symm z
  refine ⟨b.repr.symm c, b.repr.injective ?_⟩
  apply Finsupp.ext
  intro i
  rw [LinearEquiv.map_smul, LinearEquiv.apply_symm_apply, Finsupp.smul_apply]
  exact hz i

namespace Data

omit [Module.Finite ℚ_[p] L] in
private theorem norm_heckeTransferIntegralEmbedding_le_one
    (x : integralClosure ℤ_[p] L) : ‖heckeTransferIntegralEmbedding L x‖ ≤ 1 := by
  let v := NormedField.valuation (K := PadicAlgCl p)
  let R : Subalgebra ℤ_[p] (PadicAlgCl p) :=
    ⟨v.integer.toSubsemiring, fun r ↦
      (norm_algebraMap' (PadicAlgCl p) (r : ℚ_[p])).trans_le r.2⟩
  have hx : IsIntegral ℤ_[p] ((x : L) : PadicAlgCl p) :=
    x.prop.map (L.val.restrictScalars ℤ_[p])
  have hxR : IsIntegral R ((x : L) : PadicAlgCl p) := hx.tower_top
  change ‖(((x : L) : PadicAlgCl p) : ℂ_[p])‖ ≤ 1
  rw [PadicComplex.norm_extends]
  exact (Valuation.integer.integers v).mem_of_integral hxR

/-- The prime-precision of the finite coordinates controls the
difference of the exact p-adic images. -/
theorem norm_heckeTransferIntegralEmbedding_sub_le_of_residues_eq (h : ℕ)
    {x y : integralClosure ℤ_[p] L}
    (heq : padicResidueCoordinates L h x = padicResidueCoordinates L h y) :
    ‖heckeTransferIntegralEmbedding L x - heckeTransferIntegralEmbedding L y‖ ≤ ((p : ℝ)⁻¹)^h := by
  obtain ⟨z, hz⟩ := exists_sub_eq_primePow_smul_of_padicResidueCoordinates_eq L h heq
  have hz' : x - y = (p : integralClosure ℤ_[p] L)^h * z := by
    simpa only [Algebra.smul_def, map_pow, map_natCast] using hz
  rw [← map_sub, hz', map_mul, map_pow, map_natCast, norm_mul, norm_pow, norm_p_eq_inv]
  exact mul_le_of_le_one_right (by positivity) (norm_heckeTransferIntegralEmbedding_le_one L z)

variable {P : Parameters} {D : Data P} [PadicPlace p] {Λ : Finset (FinPlace D.E)}

/-- Reading a zero vector in the actual local transfer row bounds the
norm of the exact source complex coefficient at the same precision. -/
theorem IsMarked.norm_heckeTransferCoefficientPrefix_le_of_zero_residue
    (hΛ : D.IsMarked Λ) {l : FinPlace D.E} (hl : l ∈ Λ) (ϑ : D.TameChar) (halfDeg j h i : ℕ)
    (a : Fin (Fintype.card (Λ × Fin D.m)) → integralClosure ℤ_[p] L)
    (hRead :
      (D.heckeTransferPrefixOver l p halfDeg (markedHeckeTransferAtStage a hl) j).map
          (heckeTransferIntegralEmbedding L) =
        (hΛ.heckeTransferCoefficientPrefix hl ϑ halfDeg j).map (fun (c : embValRing) ↦ ιₚ (c : ℂ)))
    (hZero : padicResidueCoordinates L h
      ((D.heckeTransferPrefixOver l p halfDeg (markedHeckeTransferAtStage a hl) j).getD i 0) =
      padicResidueCoordinates L h 0) :
    ‖ιₚ (((hΛ.heckeTransferCoefficientPrefix hl ϑ halfDeg j).getD i 0 : embValRing) : ℂ)‖ ≤
      ((p : ℝ)⁻¹)^h := by
  let f := heckeTransferIntegralEmbedding L
  let c := D.heckeTransferPrefixOver l p halfDeg (markedHeckeTransferAtStage a hl) j
  let d := hΛ.heckeTransferCoefficientPrefix hl ϑ halfDeg j
  let g : embValRing →+* ℂ_[p] := ιₚ.comp (algebraMap embValRing ℂ)
  have hGet : f (c.getD i 0) = g (d.getD i 0) := by
    calc
      _ = (c.map f).getD i 0 := by
        simpa only [map_zero] using (List.getD_map (l := c) (d := 0) (n := i) f).symm
      _ = (d.map g).getD i 0 := congrArg (fun row : List ℂ_[p] ↦ row.getD i 0) hRead
      _ = _ := by simpa only [map_zero] using (List.getD_map (l := d) (d := 0) (n := i) g)
  change ‖g (d.getD i 0)‖ ≤ _
  rw [← hGet]
  simpa only [map_zero, sub_zero] using
    norm_heckeTransferIntegralEmbedding_sub_le_of_residues_eq L h hZero

end Data
end New
