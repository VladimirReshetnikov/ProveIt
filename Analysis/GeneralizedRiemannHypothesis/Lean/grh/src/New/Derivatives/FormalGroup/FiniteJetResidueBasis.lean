import New.Derivatives.FormalGroup.FiniteNormalizedJetResidue
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.DedekindDomain.IntegralClosure

/-!
# Integral basis coordinates of p-adic jet residues

The valuation-ring representatives of the finite normalized jet can be
read in the integral closure of the p-adic integers in their finite
extension. An integral basis gives a fixed finite number of scalar
residues modulo the prescribed power of p for each coefficient.
-/

noncomputable section

namespace New

open Padic Polynomial Module
open scoped BigOperators

variable {p : ℕ} [Fact p.Prime]

/-- An element of the algebraic closure in the p-adic unit ball satisfies
a monic polynomial over the p-adic integers. -/
theorem isIntegral_padicAlgCl_of_norm_le_one {x : PadicAlgCl p} (hx : ‖x‖ ≤ 1) :
    IsIntegral ℤ_[p] x := by
  let F := minpoly ℚ_[p] x
  have hF : F.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral x)
  have hcut : spectralValue F ≤ 1 := by
    change spectralNorm ℚ_[p] (PadicAlgCl p) x ≤ 1
    rw [PadicAlgCl.spectralNorm_eq]
    exact hx
  have hCoeff (i : ℕ) : ‖F.coeff i‖ ≤ 1 := by
    by_cases hi : i < F.natDegree
    · have hterm := (le_ciSup (spectralValueTerms_bddAbove F) i).trans hcut
      rw [spectralValueTerms_of_lt_natDegree _ hi] at hterm
      have hexp : 0 < (1 / (F.natDegree - i : ℝ)) := by
        apply one_div_pos.mpr
        exact sub_pos.mpr (by exact_mod_cast hi)
      exact (Real.rpow_le_rpow_iff (norm_nonneg _) zero_le_one hexp).mp (by simpa using hterm)
    · rcases (Nat.le_of_not_gt hi).eq_or_lt with eq | lt
      · rw [← eq, hF.coeff_natDegree, norm_one]
      · rw [coeff_eq_zero_of_natDegree_lt lt, norm_zero]
        exact zero_le_one
  have hl : F ∈ lifts (algebraMap ℤ_[p] ℚ_[p]) :=
    (lifts_iff_coeff_lifts F).2 (fun i => ⟨⟨F.coeff i, hCoeff i⟩, rfl⟩)
  obtain ⟨G, hG⟩ := (mem_lifts F).mp hl
  have hMonic : G.Monic := monic_of_injective (FaithfulSMul.algebraMap_injective ℤ_[p] ℚ_[p])
    (hG.symm ▸ hF)
  refine ⟨G, hMonic, ?_⟩
  have hroot : aeval x F = 0 := minpoly.aeval _ _
  rwa [← hG, aeval_def, eval₂_map, ← IsScalarTower.algebraMap_eq] at hroot

variable (L : IntermediateField ℚ_[p] (PadicAlgCl p)) [Module.Finite ℚ_[p] L]

/-- The integral representatives of finite extension elements have the
expected number of coordinates, namely the degree of the extension. -/
noncomputable def padicResidueBasis :
    Basis (Fin (Module.finrank ℚ_[p] L)) ℤ_[p] (integralClosure ℤ_[p] L) := by
  haveI : Module.IsTorsionFree ℤ_[p] L :=
    Module.IsTorsionFree.trans_faithfulSMul ℤ_[p] ℚ_[p] L
  haveI : Module.Finite ℤ_[p] (integralClosure ℤ_[p] L) :=
    IsIntegralClosure.finite ℤ_[p] ℚ_[p] L _
  haveI : Module.Free ℤ_[p] (integralClosure ℤ_[p] L) :=
    IsIntegralClosure.module_free ℤ_[p] ℚ_[p] L _
  exact (Module.finBasis ℤ_[p] (integralClosure ℤ_[p] L)).reindex
    (finCongr (IsIntegralClosure.rank ℤ_[p] ℚ_[p] L _))

/-- An integral valued element of the chosen finite subfield lifts to the
integral closure used by the finite residue basis. -/
def padicResidueRepresentative (x : L) (hx : ((x : PadicAlgCl p) : ℂ_[p]) ∈ valRingCp p) :
    integralClosure ℤ_[p] L := by
  have hx' : ‖(x : PadicAlgCl p)‖ ≤ 1 := by
    rw [← PadicComplex.norm_extends]
    exact hx
  have h := isIntegral_padicAlgCl_of_norm_le_one hx'
  refine ⟨x, ?_⟩
  exact (isIntegral_algHom_iff (L.val.restrictScalars ℤ_[p]) L.val.injective).1 h

/-- Read the finite vector of base-ring residues at the requested precision. -/
def padicResidueCoordinates (h : ℕ) (x : integralClosure ℤ_[p] L) :
    Fin (Module.finrank ℚ_[p] L) → ZMod (p^h) :=
  fun i => PadicInt.toZModPow h ((padicResidueBasis L).repr x i)

/-- The product table is that of the same integral basis and modulus
as the input residue coordinates. -/
def padicResidueProducts (h : ℕ) (i j : Fin (Module.finrank ℚ_[p] L)) :
    Fin (Module.finrank ℚ_[p] L) → ZMod (p^h) :=
  padicResidueCoordinates L h (padicResidueBasis L i * padicResidueBasis L j)

/-- Multiplication of representatives is the finite table convolution of
their base-ring residue coordinates. -/
theorem padicResidueCoordinates_mul (h : ℕ) (x y : integralClosure ℤ_[p] L)
    (k : Fin (Module.finrank ℚ_[p] L)) :
    padicResidueCoordinates L h (x*y) k =
      ∑ i, ∑ j, padicResidueCoordinates L h x i * padicResidueCoordinates L h y j *
        padicResidueProducts L h i j k := by
  let b := padicResidueBasis L
  have expansion : x*y = ∑ i, ∑ j, (b.repr x i * b.repr y j) • (b i * b j) := by
    calc
      _ = (∑ i, b.repr x i • b i) * (∑ j, b.repr y j • b j) := by rw [b.sum_repr, b.sum_repr]
      _ = _ := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [smul_mul_assoc, mul_smul_comm, smul_smul]
  unfold padicResidueCoordinates padicResidueProducts
  change PadicInt.toZModPow h (b.repr (x*y) k) =
    ∑ i, ∑ j, PadicInt.toZModPow h (b.repr x i) * PadicInt.toZModPow h (b.repr y j) *
      PadicInt.toZModPow h (b.repr (b i * b j) k)
  conv_lhs => rw [expansion]
  simp only [map_sum, Finsupp.finsetSum_apply, LinearEquiv.map_smul, Finsupp.smul_apply, smul_eq_mul, map_mul]

/-- Changing a representative by a multiple of the base prime power
preserves all its residue coordinates in the chosen integral basis. -/
theorem padicResidueCoordinates_congr (h : ℕ) {x y z : integralClosure ℤ_[p] L}
    (hz : x-y = ((p : ℤ_[p])^h) • z) (i : Fin (Module.finrank ℚ_[p] L)) :
    padicResidueCoordinates L h x i = padicResidueCoordinates L h y i := by
  have zero : PadicInt.toZModPow h ((p : ℤ_[p])^h) = 0 := by
    rw [← RingHom.mem_ker, PadicInt.ker_toZModPow]
    exact Ideal.subset_span (by simp)
  have eq := congrArg (fun a => padicResidueCoordinates L h a i) hz
  simp only [padicResidueCoordinates, map_sub, Finsupp.sub_apply,
    LinearEquiv.map_smul, Finsupp.smul_apply, smul_eq_mul, map_mul, zero, zero_mul] at eq
  exact sub_eq_zero.mp eq

namespace Parameters

open NumberField ComplexConjugate FiniteJetCoefficientCut

variable {P : Parameters} {s : ℕ} {n : Type} [Fintype n] [DecidableEq n]
    {ε : n → ℤˣ} {V : Space (E P s) n ε} [V.IsStd] [PadicPlace p]

/-- Use the finite extension integral basis for the exact normalized jet
coefficient residues, dropping the completion from their representative type. -/
theorem exists_normalizedSourceJet_integral_representatives {δ : 𝓞 P.K} (hδ : δ ≠ 0)
    {f : 𝒮 V} (hf : f ∈ standardData V δ) {B : ℕ}
    (Q : MvPolynomial (InfinitePlace (P.E s) × n) ℂ_[p])
    (read : AgreesBelow B ((V.jetSeries (star (δ : ℂ) * P.d * P.jetScale s) f).map ιₚ) Q)
    (h : ℕ) :
    let I := {e : (InfinitePlace (P.E s) × n) →₀ ℕ // e.degree < B}
    ∃ (L : IntermediateField ℚ_[p] (PadicAlgCl p)) (_ : Module.Finite ℚ_[p] L)
      (a : I → integralClosure ℤ_[p] L)
      (ha : ∀ i, (((a i : L) : PadicAlgCl p) : ℂ_[p]) ∈ valRingCp p),
      ∀ i, (p : valRingCp p)^h ∣ normalizedSourceJetCoordinate hδ hf Q read i - ⟨_, ha i⟩ := by
  obtain ⟨L, finite, a, ha, congruent⟩ :=
    exists_normalizedSourceJet_prime_power_representatives hδ hf Q read h
  exact ⟨L, finite, (fun i => padicResidueRepresentative L (a i) (ha i)), ha, congruent⟩

end Parameters

end New

end
