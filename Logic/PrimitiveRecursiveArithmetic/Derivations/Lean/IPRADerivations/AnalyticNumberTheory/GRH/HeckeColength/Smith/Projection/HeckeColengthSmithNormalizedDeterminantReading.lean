import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Projection.HeckeColengthSmithNormalizedDeterminant

/-! The checked normalized determinant certificate supplies a unit in
any realization of the literal marked monic tensor. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithNormalizedDeterminantReading

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open RiemannIPRA (termValue naturalTerms naturalTerms_sound)
open PacketLanguage (primeCode)
open HeckeColengthIrreducibleSearch (firstMonicIrreducibleWord)
open HeckeColengthMonicTensor (monicProductWord)
open HeckeColengthMonicWordLift (prescribedMonicWord)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable)
open HeckeColengthPivotMatrix (unitVector)
open HeckeColengthResidueAlgebra (readResidueVector read_residue_vector_of_value_eq product_vector_reads_mul)
open HeckeColengthResidueDeterminant (residueDeterminant residueMatrix residue_determinant_reads_det)
open HeckeColengthResidueDiagonalInverse (residueDiagonalInverse)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor)
open HeckeColengthSmithCanonicalBit (smithCanonicalBit)
open HeckeColengthSmithElimination (smithState)
open HeckeColengthSmithEliminationDeterminant (smithDeterminantPaid smithStateDeterminant)
open HeckeColengthSmithNormalizedDeterminant (monic_smith_paid_normalized_determinant_inverse)
open HeckeColengthSmithNormalizedProjection (smithNormalizedProjection)
open TerminalFiniteAlgebraEmbedding (basisProductEntry)

open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 380000

variable {k : ℕ} {Γ : List (Fm PTm k)} {K : Type*} [CommRing K]

/-- Read the literal inverse witness of the actual normalized projection
in the quotient supplied by the source scalar map and multiplication table. -/
theorem read_smith_paid_normalized_determinant_unit (p D S A n U H W : PTm k) (ν : Fin k → ℕ)
    (hpc : Γ ⊢[PRAAx] le one (ap1 primeCode p)) (hD : Γ ⊢[PRAAx] le one D)
    (found : Γ ⊢[PRAAx] lt (firstMonicIrreducibleWord p D) (pw p D))
    (trueΓ : ∀ f ∈ Γ, naturalTerms.Holds f ν) :
    let q := pw p (succ H)
    let C := monicProductWord q D (prescribedMonicWord p (succ H) D)
    let P := rawPacketFromTensor q D C S
    let Q := modulus P
    let d := width P
    let T := productTable P C
    let N := smithNormalizedProjection P C p (succ H) A n U
    (Γ ⊢[PRAAx] smithCanonicalBit Q d A n ≐ one) →
    (Γ ⊢[PRAAx] smithDeterminantPaid P C p H (smithStateDeterminant P C U (smithState A n zero U)) W) →
    ∀ (φ : ZMod (termValue Q ν) →+* K) (basis : Fin (termValue d ν) → K),
      0 < termValue Q ν →
      (∀ i j, basis i * basis j = ∑ l, φ (termValue (basisProductEntry T (num i.val) (num j.val) (num l.val)) ν) * basis l) →
      readResidueVector φ (unitVector P) d basis = 1 →
      IsUnit (residueMatrix φ N n d basis).det := by
  intro q C P Q d T N canon paid φ basis positive multiplication one
  let V := residueDeterminant Q T d (unitVector P) N n
  let Z := residueDiagonalInverse P C N n n
  have cert := monic_smith_paid_normalized_determinant_inverse p D S A n U H W hpc hD found canon paid
  have value : termValue (HeckeColengthResidueAlgebra.productVector Q T d V Z) ν = termValue (unitVector P) ν :=
    naturalTerms_sound cert ν trueΓ
  have decoded := read_residue_vector_of_value_eq φ d basis value
  rw [product_vector_reads_mul φ T d V Z positive basis multiplication,
    residue_determinant_reads_det φ T d (unitVector P) N n positive basis multiplication one, one] at decoded
  exact isUnit_iff_dvd_one.mpr ⟨readResidueVector φ Z d basis, decoded.symm⟩

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithNormalizedDeterminantReading
