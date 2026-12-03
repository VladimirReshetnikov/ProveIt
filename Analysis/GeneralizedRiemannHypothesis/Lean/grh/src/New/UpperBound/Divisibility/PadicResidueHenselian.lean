import New.Derivatives.FormalGroup.FiniteJetValuationComparison
import Mathlib.RingTheory.Henselian
import Mathlib.Algebra.Module.Submodule.Pointwise

/-!
# The marked local integral closure is Henselian

Adic completeness of the base integers passes coordinatewise to
the finite integral basis. When the base prime generates the local
maximal ideal, Hensel's lemma applies to that precise ideal.
-/

noncomputable section

namespace New

open Padic Module IsLocalRing
open scoped Pointwise

set_option autoImplicit false
set_option maxHeartbeats 480000

private theorem isAdicComplete_of_principal_of_basis
    {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Fintype ι]
    (π : R) (b : Basis ι R M) [IsAdicComplete (Ideal.span {π}) R] :
    IsAdicComplete (Ideal.span {π}) M := by
  let I : Ideal R := Ideal.span {π}
  let κ := b.equivFun
  have hMem (n : ℕ) (x : M) :
      x ∈ (I^n • ⊤ : Submodule R M) ↔ ∀ i, κ x i ∈ (I^n • ⊤ : Submodule R R) := by
    simp only [I, Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
      Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_top, true_and]
    constructor
    · rintro ⟨y, rfl⟩ i
      exact ⟨κ y i, by simp [κ, Pi.smul_apply]⟩
    · intro h
      choose y hy using h
      refine ⟨κ.symm y, κ.injective ?_⟩
      funext i
      rw [LinearEquiv.map_smul, LinearEquiv.apply_symm_apply, Pi.smul_apply, hy]
  have hCong (n : ℕ) (x y : M) :
      x ≡ y [SMOD (I^n • ⊤ : Submodule R M)] ↔
        ∀ i, κ x i ≡ κ y i [SMOD (I^n • ⊤ : Submodule R R)] := by
    simp only [SModEq.sub_mem, hMem, map_sub, Pi.sub_apply]
  refine { toIsHausdorff := ⟨?_⟩, toIsPrecomplete := ⟨?_⟩ }
  · intro x hx
    apply κ.injective
    funext i
    rw [map_zero, Pi.zero_apply]
    exact IsHausdorff.haus' (I := I) _ fun n ↦ by
      simpa only [map_zero, Pi.zero_apply] using (hCong n _ _).mp (hx n) i
  · intro f hf
    have each (i : ι) :
        ∃ x : R, ∀ n, κ (f n) i ≡ x [SMOD (I^n • ⊤ : Submodule R R)] :=
      IsPrecomplete.prec' (I := I) (fun n ↦ κ (f n) i)
        (fun {m _} hmn ↦ (hCong m _ _).1 (hf hmn) i)
    choose values read using each
    refine ⟨κ.symm values, fun n ↦ (hCong n _ _).2 ?_⟩
    simpa only [LinearEquiv.apply_symm_apply] using fun i ↦ read i n

variable {p : ℕ} [Fact p.Prime]
  (L : IntermediateField ℚ_[p] (PadicAlgCl p)) [Module.Finite ℚ_[p] L]

/-- For the same integral closure used by the source residue words,
the local prime-generator condition gives the Henselian property. -/
theorem padicIntegralClosure_henselian_of_uniformizer
    (uniformizer : ∀ x : integralClosure ℤ_[p] L,
      ¬IsUnit x ↔ (p : integralClosure ℤ_[p] L) ∣ x) :
    HenselianLocalRing (integralClosure ℤ_[p] L) := by
  let S := integralClosure ℤ_[p] L
  let : ValuationRing S := ValuationRing.iff_dvd_total.2 ⟨fun u v ↦ by
    rw [padicIntegralClosure_dvd_iff, padicIntegralClosure_dvd_iff]
    exact le_total _ _⟩
  have hMax : maximalIdeal S = Ideal.span {(p : S)} := by
    ext a
    rw [mem_maximalIdeal, mem_nonunits_iff, Ideal.mem_span_singleton]
    exact uniformizer a
  let I : Ideal ℤ_[p] := Ideal.span {(p : ℤ_[p])}
  let : IsAdicComplete I ℤ_[p] := by
    change IsAdicComplete (Ideal.span {(p : ℤ_[p])}) ℤ_[p]
    rw [← PadicInt.maximalIdeal_eq_span_p]
    infer_instance
  have hBase : IsAdicComplete I S :=
    isAdicComplete_of_principal_of_basis (p : ℤ_[p]) (padicResidueBasis L)
  have hMap : I.map (algebraMap ℤ_[p] S) = maximalIdeal S := by
    change (Ideal.span {(p : ℤ_[p])}).map _ = _
    rw [Ideal.map_span, Set.image_singleton, map_natCast, hMax]
  let : IsAdicComplete (maximalIdeal S) S :=
    hMap ▸ (IsAdicComplete.map_algebraMap_iff (I := I) (M := S)).2 hBase
  let complete : HenselianRing S (maximalIdeal S) := inferInstance
  refine ⟨?_⟩
  intro f hf x hx hd
  exact complete.is_henselian f hf x hx (hd.map (Ideal.Quotient.mk _))

end New

end
