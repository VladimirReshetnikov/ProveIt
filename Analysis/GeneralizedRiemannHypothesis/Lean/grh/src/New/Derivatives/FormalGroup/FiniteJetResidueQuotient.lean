import New.Derivatives.FormalGroup.FiniteJetResidueBasis

/-!
# The finite quotient read by the p-adic residue basis

The chosen integral basis gives all coefficients in the quotient by
the ordinary prime power in the local ring. The same basis reads the
unit and multiplication table used by the finite determinant.
-/

noncomputable section

namespace New

open Padic Module
open scoped BigOperators

variable {p : ℕ} [Fact p.Prime]
  (L : IntermediateField ℚ_[p] (PadicAlgCl p))

/-- The tested prime-power ideal in the chosen local integral ring. -/
abbrev padicResidueIdeal (h : ℕ) : Ideal (integralClosure ℤ_[p] L) :=
  Ideal.span { (p : integralClosure ℤ_[p] L)^h }

abbrev PadicResidueQuotient (h : ℕ) := integralClosure ℤ_[p] L ⧸ padicResidueIdeal L h

private def quotientBaseMap (h : ℕ) : ℤ_[p] →+* PadicResidueQuotient L h :=
  (Ideal.Quotient.mk (padicResidueIdeal L h)).comp
    (algebraMap ℤ_[p] (integralClosure ℤ_[p] L))

private theorem quotientBaseMap_ker (h : ℕ) :
    RingHom.ker (PadicInt.toZModPow h : ℤ_[p] →+* ZMod (p^h)) ≤
      RingHom.ker (quotientBaseMap L h) := by
  rw [PadicInt.ker_toZModPow]
  intro x hx
  obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.mp hx
  refine RingHom.mem_ker.2 (Ideal.Quotient.eq_zero_iff_mem.2 ?_)
  exact Ideal.mem_span_singleton.2 ⟨algebraMap ℤ_[p] (integralClosure ℤ_[p] L) y, by simp⟩

/-- Realize the base residues as scalars in the actual quotient ring. -/
def padicResidueQuotientScalar (h : ℕ) : ZMod (p^h) →+* PadicResidueQuotient L h :=
  (PadicInt.toZModPow h).liftOfSurjective (ZMod.ringHom_surjective _)
    ⟨quotientBaseMap L h, quotientBaseMap_ker L h⟩

theorem padicResidueQuotientScalar_toZModPow (h : ℕ) (a : ℤ_[p]) :
    padicResidueQuotientScalar L h (PadicInt.toZModPow h a) =
      Ideal.Quotient.mk (padicResidueIdeal L h) (algebraMap ℤ_[p] (integralClosure ℤ_[p] L) a) :=
  RingHom.liftOfSurjective_comp_apply _ _ _ _

variable [Module.Finite ℚ_[p] L]

/-- The unit, products, and original entries all obey this same
quotient reconstruction formula. -/
theorem padicResidueQuotient_expansion (h : ℕ) (x : integralClosure ℤ_[p] L) :
    Ideal.Quotient.mk (padicResidueIdeal L h) x =
      ∑ i, padicResidueQuotientScalar L h (padicResidueCoordinates L h x i) *
        Ideal.Quotient.mk (padicResidueIdeal L h) (padicResidueBasis L i) := by
  let Q := Ideal.Quotient.mk (padicResidueIdeal L h)
  let b := padicResidueBasis L
  calc
    Q x = Q (∑ i, b.repr x i • b i) := congrArg Q (b.sum_repr x).symm
    _ = ∑ i, Q (b.repr x i • b i) := map_sum Q _ _
    _ = _ := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.smul_def, map_mul Q, padicResidueCoordinates, padicResidueQuotientScalar_toZModPow]

private theorem padicResidueCoordinates_natLift (h : ℕ)
    (a : Fin (finrank ℚ_[p] L) → ZMod (p^h)) (i : Fin (finrank ℚ_[p] L)) :
    padicResidueCoordinates L h (∑ j, ((a j).val : ℤ_[p]) • padicResidueBasis L j) i = a i := by
  have : NeZero (p^h) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  rw [padicResidueCoordinates, (padicResidueBasis L).repr_sum_self, map_natCast, ZMod.natCast_zmod_val]

/-- Every element of the actual prime-power quotient has exactly one
vector of base residues in this basis. -/
theorem padicResidueQuotient_bijective (h : ℕ) :
    Function.Bijective (fun a : Fin (finrank ℚ_[p] L) → ZMod (p^h) =>
      ∑ i, padicResidueQuotientScalar L h (a i) *
        Ideal.Quotient.mk (padicResidueIdeal L h) (padicResidueBasis L i)) := by
  constructor
  · intro a b hEq
    let x : integralClosure ℤ_[p] L := ∑ i, ((a i).val : ℤ_[p]) • padicResidueBasis L i
    let y : integralClosure ℤ_[p] L := ∑ i, ((b i).val : ℤ_[p]) • padicResidueBasis L i
    have readX (i) : padicResidueCoordinates L h x i = a i := padicResidueCoordinates_natLift L h a i
    have readY (i) : padicResidueCoordinates L h y i = b i := padicResidueCoordinates_natLift L h b i
    have hQuot : Ideal.Quotient.mk (padicResidueIdeal L h) x =
        Ideal.Quotient.mk (padicResidueIdeal L h) y := by
      simp_rw [padicResidueQuotient_expansion L h x, padicResidueQuotient_expansion L h y, readX, readY]
      exact hEq
    obtain ⟨t, ht⟩ := (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hQuot))
    have hRel : x-y = ((p : ℤ_[p])^h) • t := by
      simpa only [Algebra.smul_def, map_pow, map_natCast] using ht
    funext i
    rw [← readX i, ← readY i]
    exact padicResidueCoordinates_congr L h hRel i
  · intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨padicResidueCoordinates L h x, (padicResidueQuotient_expansion L h x).symm⟩

end New

end
