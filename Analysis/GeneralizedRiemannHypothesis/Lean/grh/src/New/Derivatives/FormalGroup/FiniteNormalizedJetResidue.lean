import New.Derivatives.FormalGroup.FiniteNormalizedJet

/-!
# Finite extension residues of the normalized source coefficients

A finite tuple of integral coefficients in the completed algebraic closure
has representatives at any specified prime-power precision in one finite
extension of the local base field. This applies to the exact derivative
coordinates of a finite normalized source jet.
-/

noncomputable section

namespace New

open Padic

variable {p : ℕ} [Fact p.Prime]

/-- A finite integral tuple has simultaneous representatives modulo `p^h`
in the valuation ring of one finite extension of `ℚ_[p]`. -/
theorem exists_integral_prime_power_representatives {I : Type*} [Finite I]
    (x : I → valRingCp p) (h : ℕ) :
    ∃ (L : IntermediateField ℚ_[p] (PadicAlgCl p)) (_ : Module.Finite ℚ_[p] L)
      (a : I → L) (ha : ∀ i, ((a i : PadicAlgCl p) : ℂ_[p]) ∈ valRingCp p),
      ∀ i, (p : valRingCp p)^h ∣ x i - ⟨_, ha i⟩ := by
  classical
  have hp : (p : ℂ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hr : 0 < ‖(p : ℂ_[p])^h‖ := norm_pos_iff.mpr (pow_ne_zero h hp)
  have hr_le : ‖(p : ℂ_[p])^h‖ ≤ 1 := by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) norm_p_lt_one.le
  have dense : DenseRange (fun a : PadicAlgCl p => (a : ℂ_[p])) :=
    UniformSpace.Completion.denseRange_coe
  choose a hdist using fun i : I =>
    Metric.denseRange_iff.mp dense (x i : ℂ_[p]) ‖(p : ℂ_[p])^h‖ hr
  have diff (i : I) : ‖(x i : ℂ_[p]) - (a i : ℂ_[p])‖ < ‖(p : ℂ_[p])^h‖ := by
    simpa only [dist_eq_norm] using hdist i
  have integral (i : I) : (a i : ℂ_[p]) ∈ valRingCp p := by
    change ‖(a i : ℂ_[p])‖ ≤ 1
    have eq : (a i : ℂ_[p]) = (x i : ℂ_[p]) + -((x i : ℂ_[p]) - (a i : ℂ_[p])) := by ring
    rw [eq]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (x i).property ?_)
    rw [norm_neg]
    exact (diff i).le.trans hr_le
  let L := IntermediateField.adjoin ℚ_[p] (Set.range a)
  have finiteRange : Finite (Set.range a) := Set.finite_range a
  have finiteExtension : Module.Finite ℚ_[p] L := by
    unfold L
    infer_instance
  let y : I → L := fun i => ⟨a i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩
  refine ⟨L, finiteExtension, y, integral, fun i => ?_⟩
  apply (valRingCp.dvd_iff_norm_le _ _).2
  exact (diff i).le

namespace Parameters

open NumberField ComplexConjugate FiniteJetCoefficientCut

variable {P : Parameters} {s : ℕ} {n : Type} [Fintype n] [DecidableEq n]
    {ε : n → ℤˣ} {V : Space (E P s) n ε} [V.IsStd] [PadicPlace p]

/-- The finite polynomial obtained from the source jet has integral
derivative coordinates in the order of its actual exponent indices. -/
def normalizedSourceJetCoordinate {δ : 𝓞 P.K} (hδ : δ ≠ 0)
    {f : 𝒮 V} (hf : f ∈ standardData V δ) {B : ℕ}
    (Q : MvPolynomial (InfinitePlace (P.E s) × n) ℂ_[p])
    (read : AgreesBelow B ((V.jetSeries (star (δ : ℂ) * P.d * P.jetScale s) f).map ιₚ) Q)
    (e : {e : (InfinitePlace (P.E s) × n) →₀ ℕ // e.degree < B}) : valRingCp p :=
  ⟨(e.val.prod fun _ n ↦ (n.factorial : ℂ_[p])) * Q.coeff e.val,
    norm_divided_coefficient_normalizedSourceJet_le_one hδ hf B Q read e.val e.property⟩

/-- One finite p-adic extension supplies the residues of the exact finite
normalized jet coordinates used by the source. -/
theorem exists_normalizedSourceJet_prime_power_representatives {δ : 𝓞 P.K} (hδ : δ ≠ 0)
    {f : 𝒮 V} (hf : f ∈ standardData V δ) {B : ℕ}
    (Q : MvPolynomial (InfinitePlace (P.E s) × n) ℂ_[p])
    (read : AgreesBelow B ((V.jetSeries (star (δ : ℂ) * P.d * P.jetScale s) f).map ιₚ) Q)
    (h : ℕ) :
    let I := {e : (InfinitePlace (P.E s) × n) →₀ ℕ // e.degree < B}
    ∃ (L : IntermediateField ℚ_[p] (PadicAlgCl p)) (_ : Module.Finite ℚ_[p] L)
      (a : I → L) (ha : ∀ i, ((a i : PadicAlgCl p) : ℂ_[p]) ∈ valRingCp p),
      ∀ i, (p : valRingCp p)^h ∣ normalizedSourceJetCoordinate hδ hf Q read i - ⟨_, ha i⟩ := by
  exact @exists_integral_prime_power_representatives p _ _
    (degreeCutFinite (σ := InfinitePlace (P.E s) × n) B)
    (normalizedSourceJetCoordinate hδ hf Q read) h

end Parameters

end New

end
