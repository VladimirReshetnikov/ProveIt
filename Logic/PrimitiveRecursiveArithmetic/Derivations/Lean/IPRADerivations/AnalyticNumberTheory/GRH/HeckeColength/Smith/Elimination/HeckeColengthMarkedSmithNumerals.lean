import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Elimination.HeckeColengthSmithFinalDeterminant
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Elimination.HeckeColengthSmithPackedCanonical
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Elimination.HeckeColengthSmithPaymentNumerals

/-! Closed marked source words feed the actual Smith loop and preserve
its original determinant and paid exponent bound. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthMarkedSmithNumerals

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open PacketLanguage (primeCode)
open RiemannIPRA (termValue naturalTerms_sound)
open StandardArithmetic (holds_lt eval_zero)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open HeckeColengthIrreducibleSearch (firstMonicIrreducibleWord)
open HeckeColengthMonicTensor (monicProductWord)
open HeckeColengthMonicWordLift (prescribedMonicWord)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable)
open HeckeColengthPackedSmithInput (packedSmithInput)
open HeckeColengthPivotMatrix (unitVector)
open HeckeColengthRawPivotUnitReading (raw_packet_modulus_positive)
open HeckeColengthRawResidueInput (rawInputVector)
open HeckeColengthRawWordEdge (readRawRow)
open HeckeColengthResidueAlgebra (readResidueVector)
open HeckeColengthResidueDeterminant (residueDeterminant)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor)
open HeckeColengthSmithElimination (smithElimination smithStateField)
open HeckeColengthSmithEliminationExponent (monic_smith_paid_exponent_word_sum)
open HeckeColengthSmithExponentWord (smithExponentPrefixSum)
open HeckeColengthSmithFinalDeterminant (monic_smith_final_product_reads_determinant_at)
open HeckeColengthSmithInitialPayment (monic_smith_initial_paid)
open HeckeColengthSmithPackedCanonical (packed_smith_input_canonical)
open HeckeColengthSmithPaymentNumerals (prove_marked_source_payment_at_numerals)
open TerminalFiniteAlgebraEmbedding (basisProductEntry)

set_option autoImplicit false
set_option maxHeartbeats 760000

open scoped BigOperators

private abbrev assignment : Fin 0 → ℕ := Fin.elim0
private abbrev noAssumptions : List (Fm PTm 0) := []

private def markedPacket (p D S H : PTm 0) : PTm 0 :=
  let q := pw p (succ H)
  rawPacketFromTensor q D (monicProductWord q D (prescribedMonicWord p (succ H) D)) S

/-- The marked source's literal closed matrix and payment words
produce the bounded Smith exponent sum and original determinant readback
as object iPRA proofs in the same generated monic packet. -/
theorem prove_marked_smith_at_numerals (p D S H A W n : PTm 0)
    (hpc : noAssumptions ⊢[PRAAx] le one (ap1 primeCode p))
    (hD : noAssumptions ⊢[PRAAx] le one D)
    (found : noAssumptions ⊢[PRAAx] lt (firstMonicIrreducibleWord p D) (pw p D))
    {K : Type*} [CommRing K] [Algebra (ZMod (termValue (modulus (markedPacket p D S H)) assignment)) K]
    (basis : Module.Basis (Fin (termValue (width (markedPacket p D S H)) assignment))
      (ZMod (termValue (modulus (markedPacket p D S H)) assignment)) K)
    (source : Matrix (Fin (termValue n assignment)) (Fin (termValue n assignment)) K)
    (multiplier : K) :
    let q := pw p (succ H)
    let C := monicProductWord q D (prescribedMonicWord p (succ H) D)
    let P := markedPacket p D S H
    let Q := modulus P
    let d := width P
    let T := productTable P C
    let U := unitVector P
    let φ := algebraMap (ZMod (termValue Q assignment)) K
    let M := packedSmithInput P A n n
    let state := smithElimination P C p (succ H) M n U n
    (∀ i j, basis i * basis j = ∑ l : Fin (termValue d assignment),
      φ (termValue (basisProductEntry T (num i.val) (num j.val) (num l.val)) assignment) * basis l) →
    readResidueVector φ U d basis = 1 →
    (∀ i j, readRawRow φ A (num j.val+n*num i.val) basis = source i j) →
    readRawRow φ W zero basis = multiplier →
    source.det * multiplier = φ (termValue (pw p H) assignment) →
    (noAssumptions ⊢[PRAAx] le (smithExponentPrefixSum P C p (succ H) M n U n) H) ∧
      ∀ l : PTm 0, (noAssumptions ⊢[PRAAx] lt l d) →
        (noAssumptions ⊢[PRAAx] entry (smithStateField state 3) l ≐ entry (residueDeterminant Q T d U M n) l) := by
  intro q C P Q d T U φ M state table unit entries payment paid
  have pPos := (prime_of_test hpc).andE₁
  have hq : noAssumptions ⊢[PRAAx] le two q := le_trans pPos (le_base_pw (Order.lt_succ_of_le (zero_le H)))
  have hQ := raw_packet_modulus_positive q D C S (le_trans le_one_two hq)
  have pos := (holds_lt zero Q assignment).mp (naturalTerms_sound hQ assignment (by simp [noAssumptions]))
  have positive : 0 < termValue Q assignment := by simpa only [eval_zero] using pos
  have raw := prove_marked_source_payment_at_numerals P C A W n (pw p H) positive basis source multiplier
    table unit entries payment paid
  have initial := monic_smith_initial_paid p D S H M n (rawInputVector P W zero) hpc hD raw
  have canon := packed_smith_input_canonical P A n hQ
  exact ⟨monic_smith_paid_exponent_word_sum p D S M n H (rawInputVector P W zero) hpc hD found canon initial,
    fun l live => monic_smith_final_product_reads_determinant_at p D S M n H (rawInputVector P W zero) l
      hpc hD found live canon initial⟩

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthMarkedSmithNumerals
