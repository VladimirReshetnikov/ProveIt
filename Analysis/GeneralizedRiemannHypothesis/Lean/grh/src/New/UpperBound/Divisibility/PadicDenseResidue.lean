import New.UpperBound.Divisibility.PadicResidueHenselian

/-!
# Residue cardinality of a densely embedded local field

Reduction of the original valuation subring surjects onto the
residue field of the integral closure whenever the base prime
generates its maximal ideal.
-/

noncomputable section

namespace New

open Module Padic IsLocalRing IntermediateField NormedField

set_option autoImplicit false
set_option maxHeartbeats 700000

variable {E : Type*} [Field E] {p : ℕ} [Fact p.Prime]

/-- A dense integral embedding into a finite unramified p-adic
field induces the correct original residue cardinality. -/
theorem card_residueField_of_dense_padic
    (σ : E →+* PadicAlgCl p) (O : ValuationSubring E)
    [Module.Finite ℚ_[p] (adjoin ℚ_[p] (Set.range σ))]
    (inO : ∀ x : E, x ∈ O ↔ ‖σ x‖ ≤ 1)
    (dense : ∀ x ∈ adjoin ℚ_[p] (Set.range σ), x ∈ closure (Set.range σ))
    (uniformizer : ∀ x : integralClosure ℤ_[p] (adjoin ℚ_[p] (Set.range σ)),
      ¬IsUnit x ↔ (p : integralClosure ℤ_[p] (adjoin ℚ_[p] (Set.range σ))) ∣ x) :
    Nat.card (ResidueField O) = p ^ finrank ℚ_[p] (adjoin ℚ_[p] (Set.range σ)) := by
  let L := adjoin ℚ_[p] (Set.range σ)
  let S := integralClosure ℤ_[p] L
  let : HenselianLocalRing S := padicIntegralClosure_henselian_of_uniformizer L uniformizer
  have hMax : maximalIdeal S = Ideal.span {(p : S)} := by
    ext a
    rw [mem_maximalIdeal, mem_nonunits_iff, Ideal.mem_span_singleton]
    exact uniformizer a
  let φ : E →+* L := σ.codRestrict L fun x ↦ subset_adjoin _ _ ⟨x, rfl⟩
  let ν : O →+* S := (φ.comp O.subtype).codRestrict S fun x ↦
    (padicResidueRepresentative L (φ x) (by
      rw [mem_valRingCp]
      change ‖((σ x : PadicAlgCl p) : ℂ_[p])‖ ≤ 1
      rw [PadicComplex.norm_extends]
      exact (inO x).1 x.prop)).prop
  let ψ : O →+* ResidueField S := (residue S).comp ν
  have hP0 : 0 < ‖(p : PadicAlgCl p)‖ := norm_pos_iff.mpr
    (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  have hP1 : ‖(p : PadicAlgCl p)‖ < 1 := norm_p_lt_one
  have surj : Function.Surjective ψ := by
    intro t
    obtain ⟨x, rfl⟩ := residue_surjective (R := S) t
    have hx : ((x : L) : PadicAlgCl p) ∈ closure (Set.range σ) := dense _ (x : L).prop
    obtain ⟨_, ⟨y, rfl⟩, close⟩ := Metric.mem_closure_iff.mp hx _ hP0
    have distance : ‖σ y - ((x : L) : PadicAlgCl p)‖ < ‖(p : PadicAlgCl p)‖ := by
      rwa [norm_sub_rev, ← dist_eq_norm]
    have xUnit : ‖((x : L) : PadicAlgCl p)‖ ≤ 1 := by
      rw [← PadicComplex.norm_extends]
      simpa only [padicIntegralClosureMap_apply, map_one, norm_one] using
        (padicIntegralClosure_dvd_iff L 1 x).1 (one_dvd x)
    have yUnit : ‖σ y‖ ≤ 1 := calc
      ‖σ y‖ = ‖(σ y - ((x : L) : PadicAlgCl p)) + ((x : L) : PadicAlgCl p)‖ := by rw [sub_add_cancel]
      _ ≤ _ := IsUltrametricDist.norm_add_le_max _ _
      _ ≤ 1 := max_le (distance.trans hP1).le xUnit
    let a : O := ⟨y, (inO y).2 yUnit⟩
    refine ⟨a, ?_⟩
    change Ideal.Quotient.mk (maximalIdeal S) (ν a) = Ideal.Quotient.mk (maximalIdeal S) x
    rw [Ideal.Quotient.eq, hMax, Ideal.mem_span_singleton, padicIntegralClosure_dvd_iff]
    rw [map_sub, padicIntegralClosureMap_apply, padicIntegralClosureMap_apply, map_natCast]
    let qMap : PadicAlgCl p →+* ℂ_[p] := algebraMap (PadicAlgCl p) ℂ_[p]
    change ‖qMap (σ y) - qMap ((x : L) : PadicAlgCl p)‖ ≤ ‖(p : ℂ_[p])‖
    calc
      _ = ‖σ y - ((x : L) : PadicAlgCl p)‖ := by
        rw [← qMap.map_sub]
        exact PadicComplex.norm_extends p _
      _ ≤ ‖(p : PadicAlgCl p)‖ := distance.le
      _ = _ := by
        rw [← map_natCast qMap p]
        exact (PadicComplex.norm_extends p _).symm
  have e : ResidueField O ≃+* ResidueField S :=
    (Ideal.quotEquivOfEq (ker_eq_maximalIdeal ψ surj).symm).trans
      (RingHom.quotientKerEquivOfSurjective surj)
  have card : Nat.card (ResidueField S) = p ^ finrank ℚ_[p] L := by
    have hIdeal : maximalIdeal S = padicResidueIdeal L 1 := by
      simpa only [padicResidueIdeal, pow_one] using hMax
    let eQ : ResidueField S ≃+* PadicResidueQuotient L 1 := Ideal.quotEquivOfEq hIdeal
    rw [Nat.card_congr eQ.toEquiv, ← Nat.card_congr (Equiv.ofBijective _ (padicResidueQuotient_bijective L 1)),
      Nat.card_fun, Nat.card_zmod, Nat.card_fin, pow_one]
  exact (Nat.card_congr e.toEquiv).trans card

end New

end
