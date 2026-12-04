import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Elimination.HeckeColengthSmithEliminationExponent
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueIdentityDeterminant

/-! At full width, the actual accumulated pivot product reads the
original determinant with no residual matrix factor. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithFinalDeterminant

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open PacketLanguage (primeCode)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.RuntimeWordAppend (remainder_small)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthIrreducibleSearch (firstMonicIrreducibleWord)
open HeckeColengthMonicCommutative (monic_raw_product_vector_comm)
open HeckeColengthMonicTensor (monicProductWord)
open HeckeColengthMonicUnitReading (monic_tensor_unit_search_succeeds)
open HeckeColengthMonicWordLift (prescribedMonicWord lift_monic_word_lt)
open HeckeColengthNormalizedColumn (divisible_residue_row_at)
open HeckeColengthPackedMinor (modulus width unitWord)
open HeckeColengthPackedProducts (productTable subst_productTable)
open HeckeColengthPivotMatrix (unitVector)
open HeckeColengthRawPivotUnitReading (raw_packet_modulus_positive raw_packet_tensor_unit_certified)
open HeckeColengthResidueAlgebra (productVector packed_vectors_eq_of_entries)
open HeckeColengthResidueDeterminant
  (residueDeterminant subst_residueDeterminant residue_determinant_coordinate_reduced)
open HeckeColengthResidueDeterminantCongruence (residue_determinant_matrix_congr_at)
open HeckeColengthResidueIdentityDeterminant (residue_identity_det_at)
open HeckeColengthResidueMatrixCongruence (equalResidueMatrices)
open HeckeColengthResidueMatrixIdentity (residueIdentity)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor)
open HeckeColengthResidueUnitLaws (certified_left_unit_at)
open HeckeColengthResidueUnitSearch (unitBit subst_unitBit)
open HeckeColengthSelectedDeterminant (residueWordVector)
open HeckeColengthSmithCanonicalBit (smithCanonicalBit)
open HeckeColengthSmithElimination (smithElimination smithStateField smithState smith_state_field_at)
open HeckeColengthSmithEliminationDeterminant
  (smithStateDeterminant smithDeterminantPaid monic_smith_paid_elimination_determinant)
open HeckeColengthSmithEliminationExponent (monic_smith_paid_elimination_exponent)
open HeckeColengthSmithEliminationWidth (smith_elimination_width)
open TerminalRowMultiplicity (subst_digitRows)

set_option autoImplicit false
set_option maxHeartbeats 900000

variable {k : ℕ} {Γ : List (Fm PTm k)}

private theorem empty_residue_det (P C A : PTm k)
    (positive : Γ ⊢[PRAAx] le one (modulus P)) (cert : Γ ⊢[PRAAx] unitBit P C (unitWord P) ≐ one) :
    Γ ⊢[PRAAx] residueDeterminant (modulus P) (productTable P C) (width P) (unitVector P) A zero ≐ unitVector P := by
  refine packed_vectors_eq_of_entries (width P) _ _ ⟨_, _, rfl⟩ ⟨_, _, rfl⟩ (.allI (.impI ?_))
  let P' := Syn.shift P
  let C' := Syn.shift C
  let A' := Syn.shift A
  let Q := modulus P'
  let d := width P'
  let T := productTable P' C'
  let U := unitVector P'
  let l : PTm (k+1) := var 0
  let Δ := lt l (Syn.shift (width P)) :: Γ.map Fm.shift
  have live : Δ ⊢[PRAAx] lt l d := by
    simpa only [Δ, P', d, width, Syn.shift, subst_fstT, subst_sndT] using
      (Prf.hyp0 : Δ ⊢[PRAAx] lt l (Syn.shift (width P)))
  have hQ : Δ ⊢[PRAAx] le one Q := by
    simpa only [P', Q, modulus, Syn.shift, subst_fstT] using (Order.shift_one_le positive).wk
  have cert' : Δ ⊢[PRAAx] unitBit P' C' (unitWord P') ≐ one := by
    simpa only [P', C', Fm.shift, Fm.subst_eq, Syn.shift, subst_unitBit, unitWord, subst_sndT,
      ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] using cert.shift.wk
  have same : Δ ⊢[PRAAx] equalResidueMatrices Q d zero A' (residueIdentity P' zero) := by
    refine .allI (.impI ?_)
    let i : PTm (k+2) := var 0
    let Λ := lt i (Syn.shift zero) :: Δ.map Fm.shift
    have empty : Λ ⊢[PRAAx] lt i zero := by
      simpa only [Λ, Syn.shift, ConciseIPRA.PTm.subst_zero] using
        (Prf.hyp0 : Λ ⊢[PRAAx] lt i (Syn.shift zero))
    exact .botE _ (lt_irrefl i _ (lt_of_lt_of_le empty (zero_le i)))
  have read := residue_determinant_matrix_congr_at Q T d U A' (residueIdentity P' zero) zero l hQ live same
  simpa only [Δ, P', C', A', Q, d, T, U, l, Syn.shift, subst_entry, subst_residueDeterminant, subst_productTable,
    width, modulus, unitVector, unitWord, residueWordVector, subst_digitRows, subst_fstT, subst_sndT,
    ConciseIPRA.PTm.subst_zero] using read.eqTrans (residue_identity_det_at P' C' zero l hQ cert' live)

/-- The final signed pivot vector equals the determinant of the
original supplied matrix at every address of its actual residue basis. -/
theorem monic_smith_final_product_reads_determinant_at (p D S A n H W l : PTm k)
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
    let state := smithElimination P C p (succ H) A n U n
    (Γ ⊢[PRAAx] lt l d) →
    (Γ ⊢[PRAAx] smithCanonicalBit Q d A n ≐ one) →
    (Γ ⊢[PRAAx] smithDeterminantPaid P C p H (smithStateDeterminant P C U (smithState A n zero U)) W) →
    (Γ ⊢[PRAAx] entry (smithStateField state 3) l ≐ entry (residueDeterminant Q T d U A n) l) := by
  intro q F C P Q d T U state hl canon paid
  let V := smithStateField state 3
  let M := smithStateField state 0
  let w := smithStateField state 1
  let E := residueDeterminant Q T d U A n
  let L := residueDeterminant Q T d U M w
  have hp := (prime_of_test hpc).andE₁
  have hq : Γ ⊢[PRAAx] le two q := le_trans hp (le_base_pw (Order.lt_succ_of_le (zero_le H)))
  have basePos := le_trans le_one_two hq
  have fit := lift_monic_word_lt p q D (firstMonicIrreducibleWord p D) basePos
  have positive := raw_packet_modulus_positive q D C S basePos
  have cert := raw_packet_tensor_unit_certified q D C S (monic_tensor_unit_search_succeeds q D F hq hD fit)
  have finalWidth : Γ ⊢[PRAAx] w ≐ zero :=
    (smith_elimination_width (Γ := Γ) P C p (succ H) A n U n).eqTrans (monus_self n)
  have empty : Γ ⊢[PRAAx] L ≐ residueDeterminant Q T d U M zero := by
    ipra_congr (residueDeterminant (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
      with [.eqRefl Q, .eqRefl T, .eqRefl d, .eqRefl U, .eqRefl M, finalWidth]
  have lastEq := empty.eqTrans (empty_residue_det P C M positive cert)
  have last : Γ ⊢[PRAAx] smithStateDeterminant P C U state ≐ productVector Q T d V U := by
    unfold smithStateDeterminant
    ipra_congr (productVector (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
      with [.eqRefl Q, .eqRefl T, .eqRefl d, .eqRefl V, lastEq]
  have first : Γ ⊢[PRAAx] smithStateDeterminant P C U (smithState A n zero U) ≐ productVector Q T d U E := by
    unfold smithStateDeterminant
    ipra_congr (productVector (var 0) (var 1) (var 2) (var 3)
      (residueDeterminant (var 0) (var 1) (var 2) (var 4) (var 5) (var 6)) : PTm 7)
      with [.eqRefl Q, .eqRefl T, .eqRefl d, smith_state_field_at A n zero U 3, .eqRefl U,
        smith_state_field_at A n zero U 0, smith_state_field_at A n zero U 1]
  have invariant := monic_smith_paid_elimination_determinant p D S A n U H W n hpc hD found (le_refl n) canon paid
  have vector := last.eqSymm.eqTrans (invariant.eqTrans first)
  have factor := (monic_smith_paid_elimination_exponent p D S A n H W n hpc hD found (le_refl n) canon paid).andE₂
  have vBound := (divisible_residue_row_at Q d (pw p (smithStateField state 2)) V l factor hl).andE₁
  have finalUnit := (entry_congr (monic_raw_product_vector_comm q D F S V U basePos hD) (.eqRefl l)).eqTrans
    ((certified_left_unit_at P C (unitWord P) V l positive cert hl).eqTrans
      (remainder_small Q (entry V l) positive vBound))
  have initialUnit := (certified_left_unit_at P C (unitWord P) E l positive cert hl).eqTrans
    (residue_determinant_coordinate_reduced Q T d U A n l positive hl)
  exact finalUnit.eqSymm.eqTrans ((entry_congr vector (.eqRefl l)).eqTrans initialUnit)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithFinalDeterminant
