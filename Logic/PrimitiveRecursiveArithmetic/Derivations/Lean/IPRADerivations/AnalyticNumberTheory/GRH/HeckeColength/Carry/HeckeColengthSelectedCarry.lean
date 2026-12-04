import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Carry.HeckeColengthSelectedPivot
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Carry.HeckeColengthCarryMinor

/-!
# Reduce the actual selected determinant by its computed pivot

The original packed augmented matrix supplies its reduced
coordinates. The prescribed prime polynomial supplies the pivot
guard. Expand the same determinant into the carried pivot entry
and the ordered recursive minor.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSelectedCarry

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open PacketLanguage (primeCode)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthCarryMinor (monic_scaled_carry_minor_at)
open HeckeColengthCarryScale (scaledCarryTable)
open HeckeColengthIrreducibleSearch (firstMonicIrreducibleWord)
open HeckeColengthMonicTensor (monicProductWord)
open HeckeColengthMonicWordLift (prescribedMonicWord lift_monic_word_lt)
open HeckeColengthPackedMinor (modulus width order selectedMinor)
open HeckeColengthPackedProducts (productTable)
open HeckeColengthPivotMatrix (sourceColumn subst_sourceColumn unitVector)
open HeckeColengthPivotSelection (choosePivot subst_choosePivot)
open HeckeColengthResidueAlgebra (productVector)
open HeckeColengthResidueDeterminant (residueDeterminant subst_residueDeterminant)
open HeckeColengthResidueMinorSign (residueSignBit)
open HeckeColengthResidueOrderedMinor (orderedResidueMinor)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor)
open HeckeColengthSelectedDeterminant (selectedDeterminant)
open HeckeColengthSelectedPivot (monic_prescribed_selected_minor_pivot_live)

set_option autoImplicit false
set_option maxHeartbeats 500000

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- After the first irreducible word has been found, the original
selected determinant can use its computed carrying pivot with no
additional pivot or coordinate hypotheses. -/
theorem monic_prescribed_selected_carry_minor_at (p D S v W a c l H : PTm k)
    (hpc : Γ ⊢[PRAAx] le one (ap1 primeCode p)) (hD : Γ ⊢[PRAAx] le one D)
    (found : Γ ⊢[PRAAx] lt (firstMonicIrreducibleWord p D) (pw p D)) :
    let q := pw p (succ H)
    let F := prescribedMonicWord p (succ H) D
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    let Q := modulus P
    let d := width P
    let T := productTable P C
    let U := unitVector P
    let A := selectedMinor P v W
    let m := pred (order P)
    let r := choosePivot P C (sourceColumn A (succ m) c) (succ m)
    let B := scaledCarryTable P C A a (succ m) c
    let M := orderedResidueMinor B m r c
    (Γ ⊢[PRAAx] lt c (order P)) →
    (Γ ⊢[PRAAx] lt l d) →
    (Γ ⊢[PRAAx] rem (a * entry (selectedDeterminant P v W C) l) Q ≐
      rem (residueSignBit Q (par (r+c)) *
        entry (productVector Q T d (cell B r c) (residueDeterminant Q T d U M m)) l) Q) := by
  intro q F C P Q d T U A m r B M hc hl
  let n := order P
  have hp : Γ ⊢[PRAAx] le two p := (prime_of_test hpc).andE₁
  have pLeq : Γ ⊢[PRAAx] le p q := le_base_pw (Order.lt_succ_of_le (zero_le H))
  have hq : Γ ⊢[PRAAx] le two q := le_trans hp pLeq
  have fit : Γ ⊢[PRAAx] lt F (pw q D) := lift_monic_word_lt p q D (firstMonicIrreducibleWord p D) (le_trans le_one_two hq)
  have nPos : Γ ⊢[PRAAx] le one n := le_trans (Order.succ_le_succ (zero_le c)) hc
  have nEq : Γ ⊢[PRAAx] n ≐ succ m := Common.pos_of_one_le nPos
  have exactPivot := monic_prescribed_selected_minor_pivot_live p D S v W c H hpc hD found hc
  have pivotEq : Γ ⊢[PRAAx] choosePivot P C (sourceColumn A n c) n ≐ r := by
    unfold r
    ipra_congr (choosePivot (var 0) (var 1) (sourceColumn (var 2) (var 3) (var 4)) (var 3) : PTm 5)
      with [.eqRefl P, .eqRefl C, .eqRefl A, nEq, .eqRefl c]
  have live : Γ ⊢[PRAAx] lt r (succ m) := lt_congr pivotEq nEq exactPivot
  have det := monic_scaled_carry_minor_at q D F S U A a m c l hq hD fit (lt_congr (.eqRefl c) nEq hc) live hl
  have detEq : Γ ⊢[PRAAx] selectedDeterminant P v W C ≐ residueDeterminant Q T d U A (succ m) := by
    unfold selectedDeterminant
    ipra_congr (residueDeterminant (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
      with [.eqRefl Q, .eqRefl T, .eqRefl d, .eqRefl U, .eqRefl A, nEq]
  exact (congrAp2 remF (congrMul (.eqRefl a) (entry_congr detEq (.eqRefl l))) (.eqRefl Q)).eqTrans det

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSelectedCarry
