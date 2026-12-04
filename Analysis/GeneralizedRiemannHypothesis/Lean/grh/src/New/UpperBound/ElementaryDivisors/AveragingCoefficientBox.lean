import New.UpperBound.ElementaryDivisors.AveragingMap

/-! The original partial average contracts a bounded rectangular box
of literal coefficient addresses and single-copy moment values. -/

noncomputable section

namespace New.FrobeniusCycle

open MvPolynomial Function Module Finset
open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 540000

variable {N k : ℕ} {W O : Type} [NeZero N] [CommRing W] [IsLocalRing W] [CommRing O]

/-- An exponent word with one bounded coordinate per original variable. -/
def exponentOfBox {ι : Type*} [Finite ι] {M : ℕ} (α : ι → Fin (M+1)) : ι →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (α i).val

theorem exponentOfBox_apply {ι : Type*} [Finite ι] {M : ℕ}
    (α : ι → Fin (M+1)) (i : ι) : exponentOfBox α i = (α i).val := by
  simp [exponentOfBox]

private theorem exponentOfBox_injective {ι : Type*} [Finite ι] {M : ℕ} :
    Injective (exponentOfBox (ι := ι) (M := M)) := by
  intro α β h
  funext i
  apply Fin.ext
  simpa only [exponentOfBox_apply] using congrArg (fun ν : ι →₀ ℕ => ν i) h

/-- The literal Frobenius contraction is a finite rectangular sum.
Each entry uses the same visible bound on every monomial coordinate. -/
theorem frobContraction_apply_bounded (T : FrobeniusCycle N W O) (n r ℓ : ℕ)
    (l : ZMod N → Dual O (MvPolynomial (Fin k × Fin k) O)) (β γ : Exponents N k n) :
    let M := N * n * k * (ℓ + 2) * T.P ^ ℓ
    let ψ := T.substitutionOperator r ℓ n T.frobGenericMatrix β γ
    T.frobContraction n r ℓ l β γ =
      ∑ α : (ZMod N × Fin k × Fin k) → Fin (M+1),
        ψ.coeff (exponentOfBox α) * ∏ j : ZMod N, l j (monomial ((exponentOfBox α).curry j) 1) := by
  classical
  intro M ψ
  change tensorDual l ψ = _
  rw [tensorDual_eq_sum]
  let f := exponentOfBox (ι := ZMod N × Fin k × Fin k) (M := M)
  have covers : ψ.support ⊆ Finset.univ.image f := by
    intro ν h
    have nonzero : ψ.coeff ν ≠ 0 := mem_support_iff.mp h
    have bound (i : ZMod N × Fin k × Fin k) : ν i ≤ M := by
      have deg := T.degree_le_of_coeff_substitutionOperator nonzero i.1
      have lo : ν i ≤ (ν.curry i.1).degree := by
        rw [Finsupp.degree_eq_sum]
        exact Finset.single_le_sum (f := fun j => ν.curry i.1 j)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i.2)
      have enlarge {δ : ℕ} (hδ : δ ≤ 2) :
          N * n * k * (ℓ + δ) * T.P ^ ℓ ≤ M :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.add_le_add_left hδ ℓ))
      exact lo.trans (deg.trans (enlarge (by decide)))
    refine Finset.mem_image.mpr ⟨fun i => ⟨ν i, Nat.lt_succ_of_le (bound i)⟩, Finset.mem_univ _, ?_⟩
    ext i
    simp only [f, exponentOfBox_apply]
  let summand := fun ν : ZMod N × Fin k × Fin k →₀ ℕ =>
    ψ.coeff ν * ∏ j : ZMod N, l j (monomial (ν.curry j) 1)
  calc
    _ = ∑ ν ∈ Finset.univ.image f, summand ν := by
      refine Finset.sum_subset covers fun ν _ outside => ?_
      simp only [notMem_support_iff.mp outside, zero_mul]
    _ = _ := Finset.sum_image (f := summand) exponentOfBox_injective.injOn

/-- The same coordinate box computes the actual partial average. The
mask chooses a prescribed single-copy moment or scaled evaluation at
the identity, in the source's original letter order. -/
theorem partialAverage_apply_bounded (T : FrobeniusCycle N W O) (n r ℓ : ℕ)
    (I : ZMod N → Dual O (MvPolynomial (Fin k × Fin k) O)) (J : Finset (ZMod N))
    (β γ : Exponents N k n) :
    let M := N * n * k * (ℓ + 2) * T.P ^ ℓ
    let ψ := T.substitutionOperator r ℓ n T.frobGenericMatrix β γ
    T.partialAverage n r ℓ I J β γ =
      ∑ α : (ZMod N × Fin k × Fin k) → Fin (M+1),
        ψ.coeff (exponentOfBox α) *
          ∏ j : ZMod N, if j ∈ J then I j (monomial ((exponentOfBox α).curry j) 1)
          else Average.evalAtOne ((T.p : O) ^ T.multinomialExponent k)
            (monomial ((exponentOfBox α).curry j) 1) := by
  rw [partialAverage, frobContraction_apply_bounded]
  refine Finset.sum_congr rfl fun α _ => congrArg _ ?_
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases hj : j ∈ J <;> simp [Finset.piecewise, hj]

end New.FrobeniusCycle

end
