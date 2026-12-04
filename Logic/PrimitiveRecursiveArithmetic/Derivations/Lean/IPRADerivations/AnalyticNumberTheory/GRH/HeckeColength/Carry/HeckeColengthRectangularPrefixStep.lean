import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Carry.HeckeColengthRectangularPrefix
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueMatrixAssociative
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Carry.HeckeColengthColumnPrefixDeterminant

/-! Impose the next original Smith restriction in the computed rectangular prefix. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthRectangularPrefixStep

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open PacketLanguage (primeCode)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthColumnPrefixDeterminant (determinantDigit subst_determinantDigit)
open HeckeColengthIrreducibleSearch (firstMonicIrreducibleWord)
open HeckeColengthMonicTensor (monicProductWord)
open HeckeColengthMonicWordLift (prescribedMonicWord lift_monic_word_lt)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPivotMatrix (sourceColumn)
open HeckeColengthPivotSelection (choosePivot carryColumn)
open HeckeColengthRawPivotUnitReading (raw_packet_tensor_unit_fields)
open HeckeColengthRectangularCarry (monic_rectangular_carry_column_at)
open HeckeColengthRectangularPrefix (rectangularCoefficientPrefix rectangular_coefficient_prefix_succ
  monic_rectangular_prefix_pivot_live)
open HeckeColengthResidueMatrixAssociative (monic_residue_matrix_product_rect_assoc_at)
open HeckeColengthResidueMatrixProduct (residueMatrixProduct residueMatrixProductRect subst_residueMatrixProductRect)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor)

set_option autoImplicit false
set_option maxHeartbeats 620000

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- The next cumulative coefficient product acts by the chosen
original square carrier at every column of the rectangular family. -/
theorem monic_rectangular_prefix_next_product_at (q D F S A p E n r c i j l : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D)
    (hF : Γ ⊢[PRAAx] lt F (pw q D)) (hi : Γ ⊢[PRAAx] lt i n) (hj : Γ ⊢[PRAAx] lt j r) :
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    let K := rectangularCoefficientPrefix P C A p E n r c
    let L := rectangularCoefficientPrefix P C A p E n r (succ c)
    let B := residueMatrixProductRect P C K A n r
    let M := carryColumn P C B (pw p (entry E c)) n c
    (Γ ⊢[PRAAx] lt l (width P)) →
    (Γ ⊢[PRAAx] entry (cell (residueMatrixProductRect P C L A n r) i j) l ≐
      entry (cell (residueMatrixProductRect P C M B n r) i j) l) := by
  intro C P K L B M hl
  let K' := residueMatrixProduct P C M K n
  have next : Γ ⊢[PRAAx] L ≐ K' := rectangular_coefficient_prefix_succ P C A p E n r c
  have product : Γ ⊢[PRAAx] residueMatrixProductRect P C L A n r ≐ residueMatrixProductRect P C K' A n r := by
    ipra_congr (residueMatrixProductRect (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
      with [.eqRefl P, .eqRefl C, next, .eqRefl A, .eqRefl n, .eqRefl r]
  exact (entry_congr (entry_congr (entry_congr product (.eqRefl i)) (.eqRefl j)) (.eqRefl l)).eqTrans
    (monic_residue_matrix_product_rect_assoc_at q D F S M K A n r i j l hq hD hF hi hj hl)

/-- The actual next prefix carries the new projection coordinate
into its prescribed ideal and scales the coefficient determinant by the
same prime power. -/
theorem monic_rectangular_prefix_step_at (p D S A E n r H c i l : PTm k)
    (hpc : Γ ⊢[PRAAx] le one (ap1 primeCode p)) (hD : Γ ⊢[PRAAx] le one D)
    (found : Γ ⊢[PRAAx] lt (firstMonicIrreducibleWord p D) (pw p D))
    (hi : Γ ⊢[PRAAx] lt i n) (hc : Γ ⊢[PRAAx] lt c r)
    (he : Γ ⊢[PRAAx] le (entry E c) (succ H)) :
    let q := pw p (succ H)
    let C := monicProductWord q D (prescribedMonicWord p (succ H) D)
    let P := rawPacketFromTensor q D C S
    let K := rectangularCoefficientPrefix P C A p E n r c
    let L := rectangularCoefficientPrefix P C A p E n r (succ c)
    let a := pw p (entry E c)
    (Γ ⊢[PRAAx] lt l (width P)) →
    (Γ ⊢[PRAAx] rem (entry (cell (residueMatrixProductRect P C L A n r) i c) l) a ≐ zero ⋏
      determinantDigit P C L n l ≐ rem (a * determinantDigit P C K n l) (modulus P)) := by
  intro q C P K L a hl
  let F := prescribedMonicWord p (succ H) D
  let B := residueMatrixProductRect P C K A n r
  let M := carryColumn P C B a n c
  let K' := residueMatrixProduct P C M K n
  let t := pw p (monus (succ H) (entry E c))
  have hp := (prime_of_test hpc).andE₁
  have hq := le_trans hp (le_base_pw (Order.lt_succ_of_le (zero_le H)))
  have fit := lift_monic_word_lt p q D (firstMonicIrreducibleWord p D) (le_trans le_one_two hq)
  have positive := pw_one_le (le_trans le_one_two hp) (entry E c)
  have fields := raw_packet_tensor_unit_fields (Γ := Γ) q D C S
  have precise : Γ ⊢[PRAAx] modulus P ≐ a*t :=
    fields.andE₁.eqTrans ((congrAp2 powF (eq_add_of_le he) (.eqRefl p)).eqTrans (pw_add _ _ _))
  have hn : Γ ⊢[PRAAx] le one n := le_trans (Order.succ_le_succ (zero_le i)) hi
  have live := monic_rectangular_prefix_pivot_live p D S A E n r H c hpc hD found hn hc
  have carry := monic_rectangular_carry_column_at q D F S B K a n r c i l t hq hD fit hi hc positive
    precise live hl
  have next : Γ ⊢[PRAAx] L ≐ K' := rectangular_coefficient_prefix_succ P C A p E n r c
  have action := monic_rectangular_prefix_next_product_at q D F S A p E n r c i c l hq hD fit hi hc hl
  have det : Γ ⊢[PRAAx] determinantDigit P C L n l ≐ determinantDigit P C K' n l := by
    ipra_congr (determinantDigit (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
      with [.eqRefl P, .eqRefl C, next, .eqRefl n, .eqRefl l]
  exact .andI ((congrAp2 remF action (.eqRefl a)).eqTrans carry.andE₁) (det.eqTrans carry.andE₂)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthRectangularPrefixStep
