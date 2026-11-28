import Lib.CM.GoodReduction

/-!
# Uniform bounds for translated CM theta sections

A degree-one isogeny between lattices in the same ideal class identifies their normalized theta
sections. Twisted translation commutes with pullback, so one representative per ideal class
suffices to bound the translated values. Each representative has compact range.

## Relation to the literature

CM lattices up to homothety correspond to ideal classes. See Silverman, *Advanced Topics in the
Arithmetic of Elliptic Curves*, Chapter II.
-/

open NumberField PeriodPair ComplexConjugate nonZeroDivisors

namespace New.CMLattice

variable {d : ℕ} [PrimeSevenModEight d] {C D : CMLattice d}

private lemma exists_degreeOne_between {k : ClassGroup (𝓞 (QuadField d))}
    (hC : C.IsInClass k) (hD : D.IsInClass k) :
    ∃ c : ℂˣ, C.IsIsogeny D.periodPair c 1 := by
  obtain ⟨c, hc⟩ : ∃ c : ℂˣ,
      D.latticeModule = QuadField.scaledIdeal d (c, 1) * C.latticeModule :=
    hC.exists_eq_scaledIdeal_mul (by simpa using hD)
  obtain ⟨⟨v, I⟩, hv⟩ := C.exists_latticeModule_eq_scaledIdeal
  have hd : D.latticeModule = QuadField.scaledIdeal d (c * v, I) := by
    rw [hc, hv, ← map_mul, Prod.mk_mul_mk, one_mul]
  refine ⟨c, fun x hx ↦ ?_, ?_⟩
  · change x ∈ C.latticeModule at hx
    change (c : ℂ) * x ∈ D.latticeModule
    rw [hv, QuadField.mem_scaledIdeal] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    rw [hd, QuadField.mem_scaledIdeal]
    exact ⟨y, hy, by simp [mul_assoc]⟩
  · rw [Complex.mul_conj', Nat.cast_one, one_mul, ← Complex.ofReal_pow, ← Complex.ofReal_mul]
    congr 1
    rw [QuadField.area_eq_of_eq_scaledIdeal hv, QuadField.area_eq_of_eq_scaledIdeal hd]
    simp only [Units.val_mul, norm_mul]
    ring

private lemma translate_pullback_at_zero {c : ℂ} (h : C.IsIsogeny D.periodPair c 1) (u : ℂ) :
    D.twistedTranslate 1 (c * u) D.θ 0 = C.twistedTranslate 1 u C.θ 0 := by
  have hcomp : (fun z : ℂ ↦ D.θ (c * z)) ∈ C.sections 1 := by
    simpa using C.comp_mul_mem_sections h D.theta_mem
  have hne : C.θ ≠ 0 := Function.ne_iff.2 ⟨0, by simp⟩
  have hr : Module.finrank ℂ (C.sections 1) = 1 := IsAppellHumbert.finrank_thetaSpace_nsmul
  obtain ⟨a, ha⟩ : ∃ a : ℂ, a • C.θ = fun z ↦ D.θ (c * z) :=
    Submodule.mem_span_singleton.1
      ((eq_span_singleton_of_mem_of_finrank_eq_one hr C.theta_mem hne).le hcomp)
  have hone : a = 1 := by simpa using congrFun ha 0
  have hθ : C.θ = fun z ↦ D.θ (c * z) := by simpa [hone] using ha
  simpa only [Nat.one_mul, mul_zero, ← hθ] using
    (congrFun (C.twistedTranslate_comp_isogeny h 1 D.θ u) 0).symm

/-- A uniform upper bound on all values of the translated, normalized theta section. -/
lemma exists_norm_twistedTranslate_theta_le (d : ℕ) [PrimeSevenModEight d] :
    ∃ M : ℝ, ∀ (C : CMLattice d) (u : ℂ), ‖C.twistedTranslate 1 u C.θ 0‖ ≤ M := by
  classical
  obtain ⟨C₀, -⟩ := QuadField.exists_cmLattice_latticeModule_eq_scaledIdeal (d := d) 1
  obtain ⟨B, hB, -⟩ := C₀.exists_forall_isInClass
  let v (C : CMLattice d) (u : ℂ) := ‖C.twistedTranslate 1 u C.θ 0‖
  obtain ⟨M, hM⟩ : BddAbove (⋃ i, Set.range (v (B i))) :=
    (isCompact_iUnion fun i ↦ IsAppellHumbert.isCompact_range_norm_thetaShift (B i).theta_mem).bddAbove
  refine ⟨M, fun C u ↦ ?_⟩
  obtain ⟨⟨a, I⟩, ha⟩ := C.exists_latticeModule_eq_scaledIdeal
  let i := ClassGroup.mk (QuadField d) I
  obtain ⟨c, h⟩ := exists_degreeOne_between (C := C) (k := i) ⟨a, I, rfl, ha⟩ (hB i)
  exact hM (Set.mem_iUnion.2 ⟨i, c * u, congrArg norm (translate_pullback_at_zero h u)⟩)

end New.CMLattice
