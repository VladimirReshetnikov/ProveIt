import New.Derivatives.FormalGroup.FiniteJetValuationComparison
import Mathlib.RingTheory.LocalRing.Etale

/-!
# A monic presentation of the unramified local integral ring

If the base prime generates the maximal ideal, the integral closure
has a single integral generator. Its power basis gives the actual
residue products modulo every precision by monic reduction.
-/

noncomputable section

namespace New

open Module Padic Polynomial IsLocalRing
open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 520000

variable {p : ℕ} [Fact p.Prime]
  (L : IntermediateField ℚ_[p] (PadicAlgCl p))

private abbrev Integers := integralClosure ℤ_[p] L

/-- The unramified prime condition on the actual local integral
closure gives a monic presentation of degree equal to the local
field degree. -/
theorem exists_padicResidueMonicPresentation [Module.Finite ℚ_[p] L]
    (uniformizer : ∀ x : Integers L, ¬IsUnit x ↔ (p : Integers L) ∣ x) :
    ∃ F : ℤ_[p][X], F.natDegree = finrank ℚ_[p] L ∧
      Nonempty (IsAdjoinRootMonic (Integers L) F) := by
  let S := Integers L
  let b := padicResidueBasis L
  let : Module.Free ℤ_[p] S := Module.Free.of_basis b
  let : Module.Finite ℤ_[p] S := Module.Finite.of_basis b
  let : ValuationRing S := ValuationRing.iff_dvd_total.2 ⟨fun u v ↦ by
    rw [padicIntegralClosure_dvd_iff, padicIntegralClosure_dvd_iff]
    exact le_total _ _⟩
  have injective : Function.Injective (algebraMap ℤ_[p] S) := by
    intro a b h
    have h' := congrArg (fun x : S ↦ (x : L)) h
    exact PadicInt.coe_inj.mp ((algebraMap ℚ_[p] L).injective h')
  let : FaithfulSMul ℤ_[p] S := (faithfulSMul_iff_algebraMap_injective _ _).2 injective
  let : IsLocalHom (algebraMap ℤ_[p] S) := (show (algebraMap ℤ_[p] S).IsIntegral from
    fun x ↦ Algebra.IsIntegral.isIntegral x).isLocalHom injective
  have hMax : maximalIdeal S = Ideal.span {(p : S)} := by
    ext a
    rw [mem_maximalIdeal, mem_nonunits_iff, Ideal.mem_span_singleton]
    exact uniformizer a
  let : Finite (ResidueField ℤ_[p]) := Finite.of_injective PadicInt.residueField
    PadicInt.residueField.injective
  let : Finite (PadicResidueQuotient L 1) :=
    Finite.of_surjective _ (padicResidueQuotient_bijective L 1).surjective
  let : Finite (ResidueField S) := by
    have eq : maximalIdeal S = padicResidueIdeal L 1 := by simpa only [padicResidueIdeal, pow_one] using hMax
    exact Finite.of_injective (Ideal.quotEquivOfEq eq) (Ideal.quotEquivOfEq eq).injective
  let : FiniteDimensional (ResidueField ℤ_[p]) (ResidueField S) :=
    Module.Finite.of_finite
  let : Algebra.FormallyUnramified ℤ_[p] S :=
    Algebra.FormallyUnramified.of_map_maximalIdeal (by
      rw [PadicInt.maximalIdeal_eq_span_p, Ideal.map_span, Set.image_singleton, map_natCast, hMax])
  obtain ⟨a, hGen⟩ := IsLocalRing.exists_adjoin_eq_top (R := ℤ_[p]) (S := S)
  let r := IsAdjoinRootMonic.mkOfAdjoinEqTop' hGen
  have dim : finrank ℤ_[p] S = finrank ℚ_[p] L := by
    simpa only [Fintype.card_fin] using Module.finrank_eq_card_basis b
  exact ⟨minpoly ℤ_[p] a, r.finrank.symm.trans dim, ⟨r⟩⟩

/-- Every integral source coefficient is reconstructed from its
coordinates in the same power basis after reduction at the chosen
precision. -/
theorem padicMonicRepresentative_expansion {F : ℤ_[p][X]}
    (r : IsAdjoinRootMonic (Integers L) F) (h : ℕ) (x : Integers L) :
    let Q := Ideal.Quotient.mk (padicResidueIdeal L h)
    Q x = ∑ l : Fin F.natDegree,
      padicResidueQuotientScalar L h (PadicInt.toZModPow h (r.basis.repr x l)) * Q r.root ^ l.val := by
  dsimp only
  let Q : Integers L →+* PadicResidueQuotient L h := Ideal.Quotient.mk (padicResidueIdeal L h)
  let b := r.basis
  have mapFinite (s : Finset (Fin F.natDegree)) :
      Q (∑ l ∈ s, b.repr x l • b l) = ∑ l ∈ s, Q (b.repr x l • b l) := by
    classical
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using Q.map_zero
    | @insert l s notMem ih => simp only [Finset.sum_insert notMem, Q.map_add, ih]
  calc
    Q x = Q (∑ l, b.repr x l • b l) := congrArg Q (b.sum_repr x).symm
    _ = ∑ l, Q (b.repr x l • b l) := mapFinite Finset.univ
    _ = _ := by
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Algebra.smul_def, Q.map_mul, ← padicResidueQuotientScalar_toZModPow,
        show b l = r.root^l.val from r.basis_apply l, Q.map_pow]

/-- The generator of the actual local presentation satisfies the
coefficientwise reduction of its monic relation in the same quotient. -/
theorem padicMonicRoot_eval {F : ℤ_[p][X]} (r : IsAdjoinRootMonic (Integers L) F) (h : ℕ) :
    let Q := Ideal.Quotient.mk (padicResidueIdeal L h)
    (F.map (PadicInt.toZModPow h)).eval₂ (padicResidueQuotientScalar L h) (Q r.root) = 0 := by
  dsimp only
  let Q : Integers L →+* PadicResidueQuotient L h := Ideal.Quotient.mk (padicResidueIdeal L h)
  have scalar : (padicResidueQuotientScalar L h).comp (PadicInt.toZModPow h) =
      Q.comp (algebraMap ℤ_[p] (Integers L)) :=
    RingHom.ext (padicResidueQuotientScalar_toZModPow L h)
  rw [Polynomial.eval₂_map, scalar, ← Polynomial.hom_eval₂]
  change Q (aeval r.root F) = 0
  rw [r.aeval_root_self, Q.map_zero]

/-- The residue of a power-basis product is the evaluation of the
monic remainder at the identical local generator. The coefficient
calculation can reduce to the base residues before dividing. -/
theorem padicMonicProduct_expansion {F : ℤ_[p][X]} (r : IsAdjoinRootMonic (Integers L) F)
    (h i j : ℕ) :
    let Q := Ideal.Quotient.mk (padicResidueIdeal L h)
    let f := F.map (PadicInt.toZModPow h)
    Q r.root ^ i * Q r.root ^ j =
      ∑ l : Fin F.natDegree, padicResidueQuotientScalar L h ((X^(i+j) %ₘ f).coeff l.val) *
        Q r.root ^ l.val := by
  dsimp only
  let Q : Integers L →+* PadicResidueQuotient L h := Ideal.Quotient.mk (padicResidueIdeal L h)
  let a := r.root^(i+j)
  have residue (l : Fin F.natDegree) :
      PadicInt.toZModPow h (r.basis.repr a l) =
        (X^(i+j) %ₘ F.map (PadicInt.toZModPow h)).coeff l.val := by
    rw [r.basis_repr]
    change PadicInt.toZModPow h ((r.modByMonicHom (r.root^(i+j))).coeff l.val) = _
    rw [← r.map_X, ← map_pow, r.modByMonicHom_map,
      ← coeff_map, map_modByMonic _ r.monic, Polynomial.map_pow, Polynomial.map_X]
  calc
    Q r.root ^ i * Q r.root ^ j = Q a := by rw [← pow_add, Q.map_pow]
    _ = ∑ l : Fin F.natDegree,
        padicResidueQuotientScalar L h (PadicInt.toZModPow h (r.basis.repr a l)) * Q r.root ^ l.val :=
      padicMonicRepresentative_expansion L r h a
    _ = _ := Finset.sum_congr rfl fun l _ ↦ by rw [residue l]

end New

end
