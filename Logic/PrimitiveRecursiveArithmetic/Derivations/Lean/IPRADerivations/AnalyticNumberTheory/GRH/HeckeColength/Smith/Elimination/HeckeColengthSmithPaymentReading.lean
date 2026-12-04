import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Elimination.HeckeColengthSmithInitialPayment
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Elimination.HeckeColengthPackedSmithInput

/-! The compiled determinant and packed payment word read as the
original marked quotient determinant and multiplier in the same basis. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithPaymentReading

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open RiemannIPRA (termValue naturalTerms_sound)
open StandardArithmetic (holds_lt eval_rem eval_mul)
open StandardGaussianFiniteFolds (eval_numeral)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable)
open HeckeColengthPackedSmithInput (packedSmithInput read_packed_smith_input)
open HeckeColengthPivotMatrix (unitVector)
open HeckeColengthRawResidueInput (rawInputVector read_raw_input_vector)
open HeckeColengthRawWordEdge (readRawRow)
open HeckeColengthRectangularQuotientReading (readRectangularResidueMatrix)
open HeckeColengthResidueAlgebra (readResidueVector productVector product_vector_reads_mul)
open HeckeColengthResidueDeterminant (residueMatrix residueDeterminant residue_determinant_reads_det)
open HeckeColengthResidueSums (scalarVector scalar_vector_at)
open TerminalFiniteAlgebraEmbedding (basisProductEntry)

set_option autoImplicit false
set_option maxHeartbeats 650000

open scoped BigOperators

variable {k : ℕ} {e : Fin k → ℕ} {K : Type*} [CommRing K]

private theorem read_scalar_vector {Q : PTm k}
    (φ : ZMod (termValue Q e) →+* K) (d b V : PTm k)
    (positive : 0 < termValue Q e) (basis : Fin (termValue d e) → K) :
    readResidueVector φ (scalarVector Q d b V) d basis =
      φ (termValue b e) * readResidueVector φ V d basis := by
  unfold readResidueVector
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  let i : PTm k := num l.val
  let Δ := [lt i d]
  have live := (holds_lt i d e).2 (by simpa only [i, eval_numeral] using l.isLt)
  have raw := naturalTerms_sound (scalar_vector_at (Γ := Δ) Q d b V i Prf.hyp0) e (by simp [Δ, live])
  change termValue (entry (scalarVector Q d b V) i) e = termValue (rem (b * entry V i) Q) e at raw
  change φ (termValue (entry (scalarVector Q d b V) i) e) * basis l =
    φ (termValue b e) * (φ (termValue (entry V i) e) * basis l)
  rw [raw, eval_rem _ _ e positive, eval_mul, ZMod.natCast_mod, Nat.cast_mul, map_mul, _root_.mul_assoc]

/-- Given the original quotient readbacks for the matrix word and the
multiplier word, interpreted payment for the literal calculation is
exactly payment of that original matrix's determinant. -/
theorem packed_smith_payment_reads {P : PTm k}
    (φ : ZMod (termValue (modulus P) e) →+* K) (C A W n b : PTm k)
    (positive : 0 < termValue (modulus P) e) (basis : Fin (termValue (width P) e) → K)
    (table : ∀ i j, basis i * basis j = ∑ l : Fin (termValue (width P) e),
      φ (termValue (basisProductEntry (productTable P C) (num i.val) (num j.val) (num l.val)) e) * basis l)
    (unit : readResidueVector φ (unitVector P) (width P) basis = 1)
    (source : Matrix (Fin (termValue n e)) (Fin (termValue n e)) K) (multiplier : K)
    (entries : ∀ i j, readRawRow φ A (num j.val + n*num i.val) basis = source i j)
    (payment : readRawRow φ W zero basis = multiplier) :
    let Q := modulus P
    let d := width P
    let T := productTable P C
    let U := unitVector P
    let M := packedSmithInput P A n n
    (readResidueVector φ (productVector Q T d (residueDeterminant Q T d U M n) (rawInputVector P W zero)) d basis =
      readResidueVector φ (scalarVector Q d b U) d basis) ↔
    source.det * multiplier = φ (termValue b e) := by
  intro Q d T U M
  have matrixRead : residueMatrix φ M n d basis = source := by
    change readRectangularResidueMatrix φ (packedSmithInput P A n n) n n (width P) basis = source
    rw [read_packed_smith_input φ A n n positive basis]
    ext i j
    exact entries i j
  have wordRead : readResidueVector φ (rawInputVector P W zero) d basis = multiplier := by
    rw [← payment]
    unfold readResidueVector readRawRow
    simp_rw [read_raw_input_vector _ _ _ e positive]
    rfl
  rw [product_vector_reads_mul φ _ _ _ _ positive basis table,
    residue_determinant_reads_det φ T d U M n positive basis table unit, matrixRead, wordRead,
    read_scalar_vector φ d b U positive basis, unit, _root_.mul_one]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithPaymentReading
