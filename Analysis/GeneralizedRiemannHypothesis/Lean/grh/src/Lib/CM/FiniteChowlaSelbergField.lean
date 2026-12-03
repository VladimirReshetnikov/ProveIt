import Lib.CM.FiniteCurveJetOrbit

/-!
# A bounded field for a witness to the original Chowla–Selberg formula

The twelfth-power isogeny factors have simultaneous orbit labels given
by the class of the base lattice and the normalized curve parameters of
all comparison lattices. One more explicitly bounded root recovers a
witness to the local unit and archimedean area formulas.
-/

noncomputable section

namespace New.CMLattice

open NumberField Polynomial IntermediateField Module

open scoped BigOperators

variable {d : ℕ} [PrimeSevenModEight d] (C : CMLattice d)

set_option maxHeartbeats 800000 in
/-- The original formula has a witness in a field whose degree is
bounded explicitly in the CM class number. -/
theorem exists_bounded_chowlaSelbergUnit :
    ∃ L : IntermediateField (QuadField d) ℂ, Module.Finite (QuadField d) L ∧
      finrank (QuadField d) L ≤ (classNumber (QuadField d)) *
        (12 * classNumber (QuadField d)) ^ (classNumber (QuadField d) + 2) ∧
      ∃ u : ℂ, u ∈ L ∧
        (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], ‖ιₚ u‖ = 1) ∧
        ∀ σ : Gal(ℂ/QuadField d),
          (C.galConjugate σ).area * ‖σ u‖ ^ 2 =
            Real.pi * Real.exp (chowlaSelbergConst d) * (2 * Real.pi / Real.sqrt d) := by
  classical
  let K := QuadField d
  let J := ClassGroup (𝓞 K)
  let h := classNumber K
  let n := 12 * h
  have hn : n ≠ 0 := Nat.mul_ne_zero (by decide) (classNumber_ne_zero K)
  have : Countable K := (Module.finBasis ℚ K).equivFun.injective.countable
  obtain ⟨I, D, μ, u, _, _, hIso, hPow, hLocal, hArea⟩ := C.chowla_selberg_with_witness
  let A : Option J → CMLattice d := fun i => i.elim C D
  choose F hMonic hDeg hRoot using fun i => (A i).exists_curveParameter_orbit_polynomial
  let R (i : Option J) := ↥(F i).roots.toFinset
  let T := J × (∀ i : Option J, R i)
  have hClass (σ : Gal(ℂ/K)) : ∃ j : J, (C.galConjugate σ).IsInClass j := by
    obtain ⟨⟨v, 𝔠⟩, hL⟩ := (C.galConjugate σ).exists_latticeModule_eq_scaledIdeal
    exact ⟨ClassGroup.mk K 𝔠, v, 𝔠, rfl, hL⟩
  choose cl hcl using hClass
  let label (σ : Gal(ℂ/K)) : T :=
    (cl σ, fun i => ⟨σ (A i).a₁,
      Multiset.mem_toFinset.mpr ((mem_roots (hMonic i).ne_zero).2 (hRoot i σ))⟩)
  have hCount : Fintype.card T ≤ h * n ^ (h + 1) := by
    rw [Fintype.card_prod, Fintype.card_pi]
    change h * (∏ i, Fintype.card (R i)) ≤ _
    refine Nat.mul_le_mul_left h ?_
    calc
      _ ≤ ∏ _i : Option J, n := Finset.prod_le_prod fun i _ => by
        calc
          Fintype.card (R i) = (F i).roots.toFinset.card := Fintype.card_coe _
          _ ≤ (F i).natDegree := (Multiset.toFinset_card_le _).trans (card_roots' _)
          _ = n := hDeg i
      _ = _ := by simp [J, h, classNumber]
  have hLabel {σ τ : Gal(ℂ/K)} (e : label σ = label τ) : σ (u ^ n) = τ (u ^ n) := by
    have eClass : cl σ = cl τ := congrArg Prod.fst e
    have eParameter (i : Option J) : σ (A i).a₁ = τ (A i).a₁ :=
      congrArg (fun (l : T) => (l.2 i : ℂ)) e
    change σ (u ^ (12 * classNumber K)) = τ (u ^ (12 * classNumber K))
    rw [hPow, map_prod, map_prod]
    apply Finset.prod_congr rfl
    intro i _
    have hτ : (C.galConjugate τ).IsInClass (cl σ) := eClass.symm ▸ hcl τ
    have hμ := map_scaledIdeal_twelfth_eq (μ i) (hIso i) σ τ (hcl σ) hτ
      (eParameter none) (eParameter (some i))
    simp only [map_pow] at hμ
    simp only [map_mul, map_sub, map_pow, map_ofNat, hμ,
      show σ (D i).a₁ = τ (D i).a₁ from eParameter (some i)]
  let y (t : T) : ℂ := if ht : ∃ σ, label σ = t then ht.choose (u ^ n) else 0
  have hRep (σ : Gal(ℂ/K)) : ∃ t, σ (u ^ n) = y t := by
    refine ⟨label σ, ?_⟩
    have ht : ∃ τ, label τ = label σ := ⟨σ, rfl⟩
    simp only [y, dite_eq_left ht]
    exact hLabel ht.choose_spec.symm
  let W (t : T) : ℂ[X] := X ^ n - Polynomial.C (y t)
  have hW (t : T) : (W t).Monic := monic_X_pow_sub_C (y t) hn
  let U := Σ t : T, ↥(W t).roots.toFinset
  have hCard : Fintype.card U ≤ h * n ^ (h + 2) := by
    rw [Fintype.card_sigma]
    calc
      _ ≤ ∑ _t : T, n := Finset.sum_le_sum fun t _ => by
        rw [Fintype.card_coe]
        exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans_eq natDegree_X_pow_sub_C)
      _ = Fintype.card T * n := by simp [Nat.mul_comm]
      _ ≤ h * n ^ (h + 1) * n := Nat.mul_le_mul_right n hCount
      _ = _ := by rw [Nat.mul_assoc, ← pow_succ]
  let x : Unit → ℂ := fun _ => u
  let r (t : U) (_ : Unit) : ℂ := t.2.val
  have cover (σ : Gal(ℂ/K)) : ∃ t, ∀ i, σ (x i) = r t i := by
    obtain ⟨t, ht⟩ := hRep σ
    have hEval : (W t).eval (σ u) = 0 := by
      simp only [W, eval_sub, eval_pow, eval_X, eval_C, ← map_pow, ht, sub_self]
    exact ⟨⟨t, ⟨σ u, Multiset.mem_toFinset.mpr ((mem_roots (hW t).ne_zero).2 hEval)⟩⟩, fun _ => rfl⟩
  obtain ⟨L, hFinite, hDim, hu⟩ := exists_coefficientField_of_covered_finite_orbit (K := K) x r cover
  exact ⟨L, hFinite, hDim.trans hCard, u, hu (), hLocal, hArea⟩

end New.CMLattice

end
