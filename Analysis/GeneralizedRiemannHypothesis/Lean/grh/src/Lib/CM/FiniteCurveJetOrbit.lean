import Lib.CM.ChowlaSelberg
import Mathlib.Algebra.Polynomial.BigOperators
import Lib.General.NumberTheory.PadicLimitsValuation
import Lib.CM.Integrality.TorsionValues
import Lib.General.Geometry.FiniteComplexOrbitField

/-!
# A finite Galois orbit for the base CM jet factors

Homothetic lattices have the same invariant ratio. The normalization
`℘''(t) = 2` makes the curve parameter satisfy a monic equation of degree
twelve for that ratio. The class group therefore bounds the possible
curve parameters, and the source conjugation law makes the whole
univariate theta and curve parameter prefixes share this orbit bound.
-/

noncomputable section

namespace New.CMLattice

open NumberField PeriodPair Polynomial ComplexConjugate nonZeroDivisors
open scoped BigOperators

variable {d : ℕ} [PrimeSevenModEight d] (C : CMLattice d)

private theorem g₃_eq_of_homothety {L L' : PeriodPair} {c : ℂ} (hc : c ≠ 0)
    (h : ∀ z : ℂ, c * z ∈ L'.lattice ↔ z ∈ L.lattice) :
    L'.g₃ = L.g₃ * (c ^ 6)⁻¹ := by
  let e : L.lattice ≃ L'.lattice := (Equiv.mulLeft₀ c hc).subtypeEquiv fun z => (h z).symm
  have he (z : L.lattice) : (e z : ℂ) = c * z := rfl
  rw [g₃, g₃, PeriodPair.G, PeriodPair.G, ← e.tsum_eq, mul_assoc, ← tsum_mul_right]
  simp [he, mul_pow, mul_comm]

private def curveRatio : ℂ := C.g₂ ^ 3 / (C.g₂ ^ 3 - 27 * C.g₃ ^ 2)

private theorem curveRatio_eq_of_same_class {D : CMLattice d}
    {k : ClassGroup (𝓞 (QuadField d))} (hC : C.IsInClass k) (hD : D.IsInClass k) :
    D.curveRatio = C.curveRatio := by
  obtain ⟨c, hc⟩ : ∃ c : ℂˣ,
      D.latticeModule = QuadField.scaledIdeal d (c, 1) * C.latticeModule :=
    hC.exists_eq_scaledIdeal_mul (by simpa using hD)
  obtain ⟨⟨v, I⟩, hv⟩ := C.exists_latticeModule_eq_scaledIdeal
  have hd : D.latticeModule = QuadField.scaledIdeal d (c * v, I) := by
    rw [hc, hv, ← map_mul, Prod.mk_mul_mk, one_mul]
  have h (z : ℂ) : (c : ℂ) * z ∈ D.lattice ↔ z ∈ C.lattice := by
    change (c : ℂ) * z ∈ D.latticeModule ↔ z ∈ C.latticeModule
    rw [hd, hv, QuadField.mem_scaledIdeal, QuadField.mem_scaledIdeal]
    simp [Units.val_mul, mul_assoc, mul_right_inj' c.ne_zero]
  unfold curveRatio
  rw [g₂_eq_of_mul_mem_iff c.ne_zero h, g₃_eq_of_homothety c.ne_zero h]
  field_simp [c.ne_zero, weierstrass_disc_ne_zero C.periodPair]

/-- The normalized curve parameter satisfies a degree-twelve equation
with the ratio of the curve invariants as sole parameter. -/
private def curveParameterPolynomial (r : ℂ) : ℂ[X] :=
  (X^4 - Polynomial.C 48)^3 - Polynomial.C (12^3*r) * (X^4 - Polynomial.C 64)

private theorem curveParameterPolynomial_degree_monic (r : ℂ) :
    (curveParameterPolynomial r).natDegree = 12 ∧ (curveParameterPolynomial r).Monic := by
  have h₁ : (((X : ℂ[X])^4 - Polynomial.C 48)^3).natDegree = 12 := by
    rw [natDegree_pow, natDegree_X_pow_sub_C]
  have h₂ : (Polynomial.C (12^3*r) * ((X : ℂ[X])^4 - Polynomial.C 64)).natDegree ≤ 4 := by
    exact (natDegree_C_mul_le ..).trans_eq natDegree_X_pow_sub_C
  have hlt : (Polynomial.C (12^3*r) * ((X : ℂ[X])^4 - Polynomial.C 64)).natDegree <
      (((X : ℂ[X])^4 - Polynomial.C 48)^3).natDegree := by omega
  exact ⟨(natDegree_sub_eq_left_of_natDegree_lt hlt).trans h₁,
    ((monic_X_pow_sub_C (48 : ℂ) (by decide : (4 : ℕ) ≠ 0)).pow 3).sub_of_left
      (degree_lt_degree hlt)⟩

omit [PrimeSevenModEight d] in
private theorem curveParameterPolynomial_root :
    (curveParameterPolynomial C.curveRatio).eval C.a₁ = 0 := by
  have h₂ : C.a₁ ^ 4 - 48 = 12 * C.g₂ := by
    have hA := congrArg (fun x : ℂ => x^2) C.a₁_sq
    rw [C.g₂_eq]
    linear_combination hA
  have hR : C.curveRatio * (C.a₁ ^ 4 - 64) = C.g₂ ^ 3 := by
    rw [← C.disc_eq, curveRatio, div_mul_cancel₀ _ (weierstrass_disc_ne_zero C.periodPair)]
  simp only [curveParameterPolynomial, eval_sub, eval_mul, eval_pow, eval_X, eval_C, h₂]
  linear_combination -(12^3 : ℂ) * hR

/-- All conjugates of the actual normalized CM parameter are roots of a
common complex polynomial with degree bounded by the CM class number. -/
theorem exists_curveParameter_orbit_polynomial :
    ∃ F : ℂ[X], F.Monic ∧ F.natDegree = 12 * Fintype.card (ClassGroup (𝓞 (QuadField d))) ∧
      ∀ σ : Gal(ℂ/QuadField d), F.eval (σ C.a₁) = 0 := by
  classical
  obtain ⟨D, hD, _, _⟩ := C.exists_forall_isInClass
  let g := fun k : ClassGroup (𝓞 (QuadField d)) => curveParameterPolynomial (D k).curveRatio
  have hg (k) : (g k).natDegree = 12 ∧ (g k).Monic := curveParameterPolynomial_degree_monic _
  refine ⟨∏ k, g k, monic_prod_of_monic _ _ (fun k _ => (hg k).2), ?_, fun σ => ?_⟩
  · rw [natDegree_prod_of_monic _ _ (fun k _ => (hg k).2)]
    simp [fun k => (hg k).1, Nat.mul_comm]
  · let E := C.galConjugate σ
    obtain ⟨⟨v,I⟩, hE⟩ := E.exists_latticeModule_eq_scaledIdeal
    let k := ClassGroup.mk (QuadField d) I
    have hClass : E.IsInClass k := ⟨v, I, rfl, hE⟩
    have hRatio := (D k).curveRatio_eq_of_same_class (hD k) hClass
    rw [Polynomial.eval_prod]
    refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
    rw [← C.galConjugate_a₁ σ]
    exact by simpa only [g, ← hRatio] using E.curveParameterPolynomial_root

/-- An automorphism fixing the normalized CM parameter fixes the actual
whole base theta and curve-coordinate series. -/
theorem map_curveJetFactors_of_fix_parameter (σ : Gal(ℂ/QuadField d)) (h : σ C.a₁ = C.a₁) :
    (taylorAtZero C.θ).map σ = taylorAtZero C.θ ∧
      (taylorAtZero C.translatedX).map σ = taylorAtZero C.translatedX ∧
      (taylorAtZero C.translatedY).map σ = taylorAtZero C.translatedY :=
  ⟨(taylorAtZero_theta_eq_taylorVia σ h.symm).symm,
    map_taylorAtZero_translatedX_and_translatedY σ.toRingEquiv h.symm⟩

/-- Use the source local unit bound to get algebraicity of the actual
normalized curve parameter over the quadratic CM base. -/
theorem isIntegral_curveParameter : IsIntegral (QuadField d) C.a₁ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h : IsAlgebraic ℚ C.a₁ := isAlgebraic_of_norm_complexToCp_le (ℓ := 2) (c := 1) fun ι => by
    let _ : PadicPlace 2 := ⟨complexToCp ι⟩
    exact C.norm_a₁_le_one
  exact h.isIntegral.tower_top

open IntermediateField Module

/-- The field of the actual curve parameter over the quadratic CM field
has degree bounded explicitly by twelve times the class number. -/
theorem natDegree_minpoly_curveParameter_le :
    (minpoly (QuadField d) C.a₁).natDegree ≤ 12 * Fintype.card (ClassGroup (𝓞 (QuadField d))) := by
  classical
  let K := QuadField d
  have : Countable K := (Module.finBasis ℚ K).equivFun.injective.countable
  let G := minpoly K C.a₁
  let g := G.map (algebraMap K ℂ)
  obtain ⟨F, hF, hDeg, hEval⟩ := C.exists_curveParameter_orbit_polynomial
  have subset : g.roots.toFinset ⊆ F.roots.toFinset := by
    intro x hx
    obtain ⟨σ, rfl⟩ := exists_complex_galois_of_minpoly_root C.isIntegral_curveParameter (Multiset.mem_toFinset.mp hx)
    exact Multiset.mem_toFinset.mpr ((mem_roots hF.ne_zero).2 (hEval σ))
  have hd : g.natDegree = G.natDegree :=
    (minpoly.monic C.isIntegral_curveParameter).natDegree_map _
  have nodup : g.roots.Nodup := Polynomial.nodup_roots ((minpoly.irreducible C.isIntegral_curveParameter).separable.map (f := algebraMap K ℂ))
  calc
    _ = g.natDegree := hd.symm
    _ = g.roots.card := (IsAlgClosed.splits g).natDegree_eq_card_roots
    _ = g.roots.toFinset.card := (Multiset.toFinset_card_of_nodup nodup).symm
    _ ≤ F.roots.toFinset.card := Finset.card_le_card subset
    _ ≤ F.natDegree := (Multiset.toFinset_card_le _).trans (card_roots' _)
    _ = _ := hDeg

private theorem mem_range_of_fixed_over_countable_field {K : Type}
    [Field K] [CharZero K] [Algebra K ℂ] [Countable K] (x : ℂ)
    (fixed : ∀ σ : Gal(ℂ/K), σ x = x) : x ∈ (algebraMap K ℂ).range := by
  classical
  by_cases h : IsAlgebraic K x
  · let F := minpoly K x
    let f := F.map (algebraMap K ℂ)
    have monic := minpoly.monic h.isIntegral
    have card : f.roots.toFinset.card = F.natDegree := by
      have nodup : f.roots.Nodup := Polynomial.nodup_roots ((minpoly.irreducible h.isIntegral).separable.map (f := algebraMap K ℂ))
      rw [Multiset.toFinset_card_of_nodup nodup, ← (IsAlgClosed.splits f).natDegree_eq_card_roots]
      exact monic.natDegree_map _
    have hs : f.roots.toFinset ⊆ {x} := by
      intro y hy
      obtain ⟨σ, eq⟩ := exists_complex_galois_of_minpoly_root h.isIntegral (Multiset.mem_toFinset.mp hy)
      exact Finset.mem_singleton.mpr (eq.symm.trans (fixed σ))
    have le := Finset.card_le_card hs
    rw [card, Finset.card_singleton] at le
    exact minpoly.natDegree_eq_one_iff.mp (le_antisymm le (minpoly.natDegree_pos h.isIntegral))
  · have h' : ¬IsAlgebraic K (x+1) := by
      intro h'
      exact h (by simpa only [add_sub_cancel_right] using (h'.isIntegral.sub isIntegral_one).isAlgebraic)
    have : Countable K[X] := (Polynomial.basisMonomials K).repr.injective.countable
    rw [isAlgebraic_iff_not_injective, not_not] at h h'
    obtain ⟨σ, hσ⟩ := New.exists_ringEquiv_extend rfl
      (Polynomial.aeval x : K[X] →ₐ[K] ℂ).toRingHom
      (Polynomial.aeval (x+1) : K[X] →ₐ[K] ℂ).toRingHom h h'
    have hCommutes (a : K) : σ (algebraMap K ℂ a) = algebraMap K ℂ a := by
      simpa using hσ (Polynomial.C a)
    let g : Gal(ℂ/K) := {σ with commutes' := hCommutes}
    have he : g x = x+1 := by
      change σ x = x+1
      simpa using hσ X
    exfalso
    exact one_ne_zero (add_left_cancel ((he.symm.trans (fixed g)).trans (add_zero x).symm))

/-- A single field of explicit bounded degree over the quadratic CM
base contains every coefficient of all three original jet factors. -/
theorem exists_curveJetCoefficientField :
    ∃ L : IntermediateField (QuadField d) ℂ, Module.Finite (QuadField d) L ∧
      Module.finrank (QuadField d) L ≤ 12 * Fintype.card (ClassGroup (𝓞 (QuadField d))) ∧
      ∀ i : ℕ, (PowerSeries.coeff i (taylorAtZero C.θ)) ∈ L ∧
        (PowerSeries.coeff i (taylorAtZero C.translatedX)) ∈ L ∧
        (PowerSeries.coeff i (taylorAtZero C.translatedY)) ∈ L := by
  let K := QuadField d
  let L := K⟮C.a₁⟯
  have finite : Module.Finite K L := IntermediateField.adjoin.finiteDimensional C.isIntegral_curveParameter
  have : Countable K := (Module.finBasis ℚ K).equivFun.injective.countable
  have : Countable L := (Module.finBasis K L).equivFun.injective.countable
  refine ⟨L, finite, ?_, fun i => ?_⟩
  · rw [IntermediateField.adjoin.finrank C.isIntegral_curveParameter]
    exact C.natDegree_minpoly_curveParameter_le
  · have fixed (σ : Gal(ℂ/L)) :
        (taylorAtZero C.θ).map (σ.restrictScalars K) = taylorAtZero C.θ ∧
        (taylorAtZero C.translatedX).map (σ.restrictScalars K) = taylorAtZero C.translatedX ∧
        (taylorAtZero C.translatedY).map (σ.restrictScalars K) = taylorAtZero C.translatedY :=
      C.map_curveJetFactors_of_fix_parameter (σ.restrictScalars K)
        (σ.commutes (AdjoinSimple.gen K C.a₁))
    have mem (F : PowerSeries ℂ)
        (hf : ∀ σ : Gal(ℂ/L), F.map (σ.restrictScalars K) = F) :
        PowerSeries.coeff i F ∈ L := by
      obtain ⟨v, hv⟩ := mem_range_of_fixed_over_countable_field (K := L) (PowerSeries.coeff i F)
        (fun σ => by
          have h := congrArg (PowerSeries.coeff i) (hf σ)
          rw [PowerSeries.coeff_map] at h
          exact h)
      exact hv ▸ v.property
    exact ⟨mem _ (fun σ => (fixed σ).1), mem _ (fun σ => (fixed σ).2.1),
      mem _ (fun σ => (fixed σ).2.2)⟩

/-- A homothety between two lattices with the same normalized curve
parameter has twelfth power one, by discriminant scaling. -/
private theorem twelfth_of_same_parameter {C D : CMLattice d} (a : ℂˣ)
    (hL : D.latticeModule = QuadField.scaledIdeal d (a, 1) * C.latticeModule)
    (ha : D.a₁ = C.a₁) : (a : ℂ) ^ 12 = 1 := by
  obtain ⟨⟨v, I⟩, hv⟩ := C.exists_latticeModule_eq_scaledIdeal
  have hd : D.latticeModule = QuadField.scaledIdeal d (a * v, I) := by
    rw [hL, hv, ← map_mul, Prod.mk_mul_mk, one_mul]
  have h (z : ℂ) : (a : ℂ) * z ∈ D.lattice ↔ z ∈ C.lattice := by
    change (a : ℂ) * z ∈ D.latticeModule ↔ z ∈ C.latticeModule
    rw [hd, hv, QuadField.mem_scaledIdeal, QuadField.mem_scaledIdeal]
    simp [Units.val_mul, mul_assoc, mul_right_inj' a.ne_zero]
  let Δ : ℂ := C.g₂ ^ 3 - 27 * C.g₃ ^ 2
  have hDisc : Δ ≠ 0 := weierstrass_disc_ne_zero C.periodPair
  have hScale : D.g₂ ^ 3 - 27 * D.g₃ ^ 2 = Δ / (a : ℂ) ^ 12 := by
    rw [g₂_eq_of_mul_mem_iff a.ne_zero h, g₃_eq_of_homothety a.ne_zero h]
    dsimp [Δ]
    field_simp [a.ne_zero]
  rw [D.disc_eq, ha, ← C.disc_eq] at hScale
  exact mul_left_cancel₀ hDisc (((eq_div_iff (pow_ne_zero _ a.ne_zero)).1 hScale).trans (mul_one _).symm)

/-- For the fixed ideal in the Chowla–Selberg construction, the twelfth
power of its comparison scale is determined by the two normalized
curve parameters and the class of the conjugated base lattice. -/
theorem map_scaledIdeal_twelfth_eq {C D : CMLattice d}
    {I : (FractionalIdeal (𝓞 (QuadField d))⁰ (QuadField d))ˣ} (μ : ℂˣ)
    (hL : D.latticeModule = QuadField.scaledIdeal d (μ, I) * C.latticeModule)
    (σ τ : Gal(ℂ/QuadField d)) {k : ClassGroup (𝓞 (QuadField d))}
    (hσ : (C.galConjugate σ).IsInClass k) (hτ : (C.galConjugate τ).IsInClass k)
    (hC : σ C.a₁ = τ C.a₁) (hD : σ D.a₁ = τ D.a₁) :
    σ ((μ : ℂ) ^ 12) = τ ((μ : ℂ) ^ 12) := by
  obtain ⟨v, hv⟩ := hτ.exists_eq_scaledIdeal_mul (𝔟 := 1) (by simpa using hσ)
  have hv12 := twelfth_of_same_parameter v hv (by simpa only [galConjugate_a₁] using hC)
  let a := μ.map σ * v / μ.map τ
  have hPair : (μ.map σ, I) * (v, 1) = (a, 1) * (μ.map τ, I) := by
    apply Prod.ext
    · change μ.map σ * v = a * μ.map τ
      simp [a]
    · simp
  have ha : (D.galConjugate σ).latticeModule =
      QuadField.scaledIdeal d (a, 1) * (D.galConjugate τ).latticeModule := by
    rw [latticeModule_galConjugate_eq_mul σ hL, latticeModule_galConjugate_eq_mul τ hL, hv,
      ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, hPair]
  have ha12 := twelfth_of_same_parameter a ha (by simpa only [galConjugate_a₁] using hD)
  simp only [a, Units.val_div_eq_div_val, Units.val_mul, Units.coe_map] at ha12
  change ((σ (μ : ℂ) * (v : ℂ)) / τ (μ : ℂ)) ^ 12 = 1 at ha12
  rw [div_pow, mul_pow, hv12, mul_one] at ha12
  rw [map_pow, map_pow]
  exact (div_eq_one_iff_eq (pow_ne_zero _ ((map_ne_zero τ).2 μ.ne_zero))).mp ha12


end New.CMLattice

end
