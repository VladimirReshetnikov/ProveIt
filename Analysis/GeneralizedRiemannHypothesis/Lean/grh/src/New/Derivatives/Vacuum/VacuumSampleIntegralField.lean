import New.Derivatives.Vacuum.RankOneVacuumFourierField
import New.Derivatives.FormalGroup.FiniteJetResidueBasis
import Lib.CM.FiniteCurveJetLocalField

/-!
# Exact integral representatives of bounded finite vacuum samples

A marked finite rational field in the completed p-adic complex numbers
lifts to the algebraic closure. The exact normalized values of the
finite adelic sample table then have integral basis representatives in
one local extension with a bound on its degree.
-/

noncomputable section

namespace New

open NumberField Padic Polynomial Module Space

/-- A map from a finite rational field to the completed algebraic
closure factors through the ordinary p-adic algebraic closure. -/
theorem exists_padicAlgCl_lift_of_finite_rational_field {p : ℕ} [Fact p.Prime]
    {K : Type} [Field K] [Algebra ℚ K] [Module.Finite ℚ K] (f : K →+* ℂ_[p]) :
    ∃ g : K →+* PadicAlgCl p, ∀ x : K, (g x : ℂ_[p]) = f x := by
  let ι := algebraMap (PadicAlgCl p) ℂ_[p]
  have hRange (x : K) : f x ∈ ι.range := by
    let F := minpoly ℚ x
    let G := F.map (algebraMap ℚ (PadicAlgCl p))
    have hF : F.Monic := minpoly.monic (IsIntegral.of_finite ℚ x)
    have he : aeval (f x) F = 0 := by
      change aeval (f.toRatAlgHom x) F = 0
      rw [aeval_algHom_apply, minpoly.aeval, map_zero]
    have hRoot : (G.map ι).IsRoot (f x) := by
      rw [Polynomial.IsRoot.def, show G.map ι = F.map (algebraMap ℚ ℂ_[p]) by
        rw [Polynomial.map_map]
        exact congrArg (Polynomial.map · F) (Subsingleton.elim _ _), eval_map_algebraMap]
      exact he
    exact (IsAlgClosed.splits G).mem_range_of_isRoot (hF.map _).ne_zero hRoot
  let g : K →+* ι.fieldRange := f.codRestrict ι.fieldRange hRange
  refine ⟨ι.rangeRestrictFieldEquiv.symm.toRingHom.comp g, fun x => ?_⟩
  change ι (ι.rangeRestrictFieldEquiv.symm (g x)) = f x
  exact congrArg Subtype.val (ι.rangeRestrictFieldEquiv.apply_symm_apply (g x))

/-- In a single marked local field, every exact integral value read
from a finite rational field has an integral-basis representative. -/
theorem exists_integral_local_field_repr {p : ℕ} [Fact p.Prime]
    {K I : Type} [Field K] [Algebra ℚ K] [Module.Finite ℚ K]
    (f : K →+* ℂ_[p]) (x : I → K) (h : ∀ i, ‖f (x i)‖ ≤ 1) :
    ∃ (L : IntermediateField ℚ_[p] (PadicAlgCl p)) (_ : Module.Finite ℚ_[p] L),
      finrank ℚ_[p] L ≤ finrank ℚ K ∧ ∃ a : I → integralClosure ℤ_[p] L,
        ∀ i, (((a i : L) : PadicAlgCl p) : ℂ_[p]) = f (x i) := by
  obtain ⟨g, hg⟩ := exists_padicAlgCl_lift_of_finite_rational_field (p := p) f
  obtain ⟨L, hFinL, hDimL, hMem⟩ := exists_local_field_of_finite_rational_field (p := p) g
  let a (i : I) : L := ⟨g (x i), hMem (x i)⟩
  have ha (i : I) : ((a i : PadicAlgCl p) : ℂ_[p]) = f (x i) := hg (x i)
  have haInt (i : I) : ((a i : PadicAlgCl p) : ℂ_[p]) ∈ valRingCp p := by
    change ‖((a i : PadicAlgCl p) : ℂ_[p])‖ ≤ 1
    rw [ha i]
    exact h i
  exact ⟨L, hFinL, hDimL, (fun i => padicResidueRepresentative L (a i) (haInt i)), ha⟩

namespace Parameters

open stdLattice

variable {P : Parameters} {s p : ℕ} [Fact p.Prime] [PadicPlace p]
    {Γ : Type} [Fintype Γ] {c : ℂ}

/-- The exact rank product at each sample is still in the local unit
ball for the same marked place as its rank-one Fourier witness. -/
theorem RankOneVacuumFourierWitness.norm_iota_rankVacuumSample_le_one
    (W : P.RankOneVacuumFourierWitness s Γ c) {n : Type} [Fintype n] [DecidableEq n]
    {ε : n → ℤˣ} (V : Space (P.E s) n ε) [V.IsStd] (x : n → 𝔸f (P.E s)) :
    ‖ιₚ ((c ^ Fintype.card n • V.vacElem) (finVec x))‖ ≤ 1 := by
  have hProd : (c ^ Fintype.card n • V.vacElem) (finVec x) =
      ∏ i : n, c * (stdSpace (P.E s) Unit).vacElem (finVec fun _ : Unit => x i) := by
    simp [vacElem_apply_eq_prod_lineTheta, IsStd.signs_eq_one V, IsStd.point_eq_one,
      finVec, signedSpace, vecAtPoint, Finset.prod_mul_distrib]
  rw [hProd, map_prod, norm_prod]
  exact Finset.prod_le_one₀ (fun i _ => norm_nonneg _) fun i _ => W.norm_le_one p (fun _ : Unit => x i)

/-- One bounded local extension has integral representatives equal to
the literal finite adelic values under the original p-adic place. -/
theorem RankOneVacuumFourierWitness.exists_integral_field_for_rankVacuumSamples
    (W : P.RankOneVacuumFourierWitness s Γ c) {J n : Type} [Fintype J]
    [Fintype n] [DecidableEq n] {ε : n → ℤˣ} (V : Space (P.E s) n ε) [V.IsStd]
    (x : J → n → 𝔸f (P.E s)) (M : ℕ) (hM : 0 < M)
    (hx : ∀ j i, (M : 𝔸f (P.E s)) * x j i ∈ Ô (P.E s)) :
    ∃ (L : IntermediateField ℚ_[p] (PadicAlgCl p)) (_ : Module.Finite ℚ_[p] L),
      finrank ℚ_[p] L ≤
        2 * (((12 * Fintype.card (ClassGroup (𝓞 P.K))) *
          (2 * ((M * P.q₁ s) * P.q₁ s ^ 3)^2)^2) * (2 * ((M * P.q₁ s) * P.q₁ s)^2)) ∧
      ∃ a : J → integralClosure ℤ_[p] L,
        ∀ j, (((a j : L) : PadicAlgCl p) : ℂ_[p]) =
          ιₚ ((c ^ Fintype.card n • V.vacElem) (finVec (x j))) := by
  obtain ⟨K, hFinite, hDim, hValues, _⟩ := W.exists_field_for_rankVacuumSamples V x M hM hx
  have hFiniteQ : Module.Finite ℚ K := Module.Finite.trans P.K K
  let f := ιₚ.comp (algebraMap K ℂ)
  let b (j : J) : K := ⟨(c ^ Fintype.card n • V.vacElem) (finVec (x j)), hValues j⟩
  obtain ⟨L, hFinL, hDimL, a, ha⟩ := exists_integral_local_field_repr f b
    (fun j => W.norm_iota_rankVacuumSample_le_one V (x j))
  refine ⟨L, hFinL, ?_, a, ha⟩
  refine hDimL.trans ?_
  rw [← Module.finrank_mul_finrank ℚ P.K K, QuadField.finrank_eq_two]
  exact Nat.mul_le_mul_left 2 hDim

end Parameters

end New

end
