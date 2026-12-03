import New.Derivatives.FormalGroup.FiniteJetValuationComparison
import Lib.General.NumberTheory.CoefficientRings
import Lib.General.Algebra.FittingIdealsAndLengths

/-!
# The auxiliary Selmer coefficient ring as a local integral closure

Use the finite extension that defines the original Selmer coefficient
ring. The integral coordinates and prime-power quotients are for that
same auxiliary prime, including in the ramified case.
-/

noncomputable section

namespace New

open Padic Module

set_option autoImplicit false
set_option maxHeartbeats 510000

variable {ℓ : ℕ} [ThePrime ℓ]

/-- Identify the original Selmer coefficient ring, element by
element, with the integral closure in its defining finite field. -/
def selmerCoefficientIntegralEquiv (O : CoeffRing ℓ)
    (K : FiniteGaloisIntermediateField ℚ_[ℓ] (PadicAlgCl ℓ))
    (hK : ∀ x : PadicAlgCl ℓ, x ∈ O.val ↔ ‖x‖ ≤ 1 ∧ x ∈ K.toIntermediateField) :
    (↑O) ≃+* integralClosure ℤ_[ℓ] K.toIntermediateField := by
  let L := K.toIntermediateField
  let S := integralClosure ℤ_[ℓ] L
  let toField : (↑O) →+* L := O.val.val.toRingHom.codRestrict L fun x ↦ ((hK _).1 x.prop).2
  let toInts : (↑O) →+* S := toField.codRestrict S fun x ↦
    (padicResidueRepresentative L (toField x) (by
      rw [mem_valRingCp, PadicComplex.norm_extends]
      exact ((hK _).1 x.prop).1)).prop
  apply RingEquiv.ofBijective toInts
  constructor
  · intro x y h
    exact Subtype.ext (congrArg (fun z : S ↦ ((z : L) : PadicAlgCl ℓ)) h)
  · intro y
    have unit : ‖((y : L) : PadicAlgCl ℓ)‖ ≤ 1 := by
      rw [← PadicComplex.norm_extends]
      simpa only [padicIntegralClosureMap_apply, map_one, norm_one] using
        (padicIntegralClosure_dvd_iff L 1 y).1 (one_dvd y)
    let x : ↑O := ⟨((y : L) : PadicAlgCl ℓ), (hK _).2 ⟨unit, (y : L).prop⟩⟩
    exact ⟨x, Subtype.ext (Subtype.ext rfl)⟩

theorem selmerCoefficientIntegralEquiv_coe (O : CoeffRing ℓ)
    (K : FiniteGaloisIntermediateField ℚ_[ℓ] (PadicAlgCl ℓ))
    (hK : ∀ x : PadicAlgCl ℓ, x ∈ O.val ↔ ‖x‖ ≤ 1 ∧ x ∈ K.toIntermediateField)
    (x : ↑O) :
    (((selmerCoefficientIntegralEquiv O K hK x : K.toIntermediateField) : PadicAlgCl ℓ)) = x.val :=
  rfl

/-- The actual quotient used by the Selmer equations is the
prime-power quotient of that same integral closure. -/
def selmerCoefficientQuotientEquiv (O : CoeffRing ℓ)
    (K : FiniteGaloisIntermediateField ℚ_[ℓ] (PadicAlgCl ℓ))
    (hK : ∀ x : PadicAlgCl ℓ, x ∈ O.val ↔ ‖x‖ ≤ 1 ∧ x ∈ K.toIntermediateField) (h : ℕ) :
    QuotSpan (ℓ ^ h : ↑O) ≃+* PadicResidueQuotient K.toIntermediateField h := by
  let e := selmerCoefficientIntegralEquiv O K hK
  apply Ideal.quotientEquiv (Ideal.span {(ℓ ^ h : ↑O)}) (padicResidueIdeal K.toIntermediateField h) e
  rw [padicResidueIdeal, Ideal.map_span, Set.image_singleton]
  change Ideal.span {(ℓ : integralClosure ℤ_[ℓ] K.toIntermediateField)^h} = Ideal.span {e (ℓ ^ h)}
  rw [map_pow, map_natCast]

theorem selmerCoefficientQuotientEquiv_mk (O : CoeffRing ℓ)
    (K : FiniteGaloisIntermediateField ℚ_[ℓ] (PadicAlgCl ℓ))
    (hK : ∀ x : PadicAlgCl ℓ, x ∈ O.val ↔ ‖x‖ ≤ 1 ∧ x ∈ K.toIntermediateField) (h : ℕ)
    (x : ↑O) :
    selmerCoefficientQuotientEquiv O K hK h (Ideal.Quotient.mk (Ideal.span {(ℓ ^ h : ↑O)}) x) =
      Ideal.Quotient.mk (padicResidueIdeal K.toIntermediateField h) (selmerCoefficientIntegralEquiv O K hK x) :=
  rfl

end New

end
