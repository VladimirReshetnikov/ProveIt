import Lib.ClassField.Places.DecompositionCompletion
import Lib.General.NumberTheory.PadicLimitsValuation
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings

/-!
# Integral complex samples from marked local bounds

An algebraic complex number whose images are in the local unit ball
at all p-adic places is integral over the integers. The proof uses the
valuation rings of the fixed rational algebraic closure and the actual
marking of each of its nontrivial places by a p-adic embedding.
-/

noncomputable section

namespace New

open NumberField Polynomial Padic Module IntermediateField

variable {z : ℂ}

/-- The original all-place integral condition implies arithmetic
integrality over `ℤ` for the marked complex value. -/
theorem isIntegral_int_of_forall_padicPlace_norm_le_one
    (h : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], ‖ιₚ z‖ ≤ 1) : IsIntegral ℤ z := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hz : IsIntegral ℚ z := (isAlgebraic_of_norm_complexToCp_le (ℓ := 2) (c := 1) fun ι => by
    let : PadicPlace 2 := ⟨complexToCp ι⟩
    exact h 2).isIntegral
  let t : Ω →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let F := minpoly ℚ z
  let G := F.map (algebraMap ℚ Ω)
  have hG : G.Monic := (minpoly.monic hz).map _
  have hRoot : (G.map t.toRingHom).IsRoot z := by
    rw [Polynomial.IsRoot.def, show G.map t.toRingHom = F.map (algebraMap ℚ ℂ) by
      rw [Polynomial.map_map]
      exact congrArg (Polynomial.map · F) (Subsingleton.elim _ _), eval_map_algebraMap]
    exact minpoly.aeval ℚ z
  obtain ⟨w, hw⟩ := (IsAlgClosed.splits G).mem_range_of_isRoot hG.ne_zero hRoot
  have hUniv : {w : Ω | IsAlgebraic ℚ w} = Set.univ :=
    Set.eq_univ_of_forall fun w => Algebra.IsAlgebraic.isAlgebraic w
  have : Countable Ω := Set.countable_univ_iff.mp (hUniv ▸ Algebraic.countable ℚ Ω)
  have hMem (A : ClosurePlace) : w ∈ A := by
    by_contra hA
    have hval : 1 < A.valuation w := lt_of_not_ge (fun hle => hA ((A.valuation_le_one_iff w).mp hle))
    have hw0 : w ≠ 0 := fun heq => hA (heq ▸ zero_mem A)
    obtain ⟨v, hv⟩ := exists_isPlaceOver_of_val_ne_one ℚ hw0 hval.ne'
    obtain ⟨p, -, -, hp_mem : (p : 𝓞 ℚ) ∈ v.asIdeal, hp, -⟩ := v.asIdeal.exists_prime_and_absNorm_eq_pow
    let : Fact p.Prime := ⟨hp⟩
    obtain ⟨e, he⟩ := exists_comap_intQpBar_eq (hv.valuation_natCast_lt_one_iff.mpr hp_mem)
    obtain ⟨ι, hι⟩ := exists_ringEquiv_extend mk_complex_eq_mk_padicAlgCl t.toRingHom e t.injective e.injective
    let : PadicPlace p := ⟨complexToCp ι⟩
    have hNorm : ‖e w‖ ≤ 1 := by
      rw [← hι w, hw, ← PadicComplex.norm_extends]
      exact h p
    apply hA
    rw [← he]
    change e w ∈ intQpBar p
    apply (intQpBar p).mem_of_valuation_le_one _
    have hLe := (Selmer.valuation_intQpBar_le_iff (e w) 1).mpr (by simpa using hNorm)
    simpa using hLe
  have hInt : IsIntegral ℤ w :=
    (integralClosure ℤ Ω).toSubring.eq_iInf_of_isIntegrallyClosedIn.ge (by simp [hMem])
  exact hw ▸ hInt.map (t.restrictScalars ℤ)

/-- A nonzero scalar that is a contraction at every marked finite
place and at every complex automorphism is a root of unity. -/
theorem isOfFinOrder_of_all_place_contraction {u : ℂ} (hu : u ≠ 0)
    (hLocal : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], ‖ιₚ u‖ ≤ 1)
    (hArch : ∀ σ : ℂ ≃+* ℂ, ‖σ u‖ ≤ 1) : IsOfFinOrder u := by
  let K := ℚ⟮u⟯
  have hInt := isIntegral_int_of_forall_padicPlace_norm_le_one hLocal
  have : NumberField K := { to_finiteDimensional := IntermediateField.adjoin.finiteDimensional hInt.tower_top }
  have : Countable K := (Module.finBasis ℚ K).equivFun.injective.countable
  let a : K := IntermediateField.AdjoinSimple.gen ℚ u
  have hau : K.val a = u := rfl
  have hA0 : a ≠ 0 := fun hzero => hu (hau.symm.trans ((congrArg K.val hzero).trans (map_zero K.val)))
  have hAI : IsIntegral ℤ a :=
    (isIntegral_algHom_iff (K.val.restrictScalars ℤ) K.val.injective).mp hInt
  have hA (φ : K →+* ℂ) : ‖φ a‖ ≤ 1 := by
    obtain ⟨σ, hσ⟩ := exists_ringEquiv_extend rfl K.val.toRingHom φ K.val.injective φ.injective
    rw [← hσ a]
    exact hArch σ
  obtain ⟨n, hn, heq⟩ := NumberField.Embeddings.pow_eq_one_of_norm_le_one K ℂ hA0 hAI hA
  have hpow := congrArg K.val heq
  rw [map_pow, map_one, hau] at hpow
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, hpow⟩

end New

end
