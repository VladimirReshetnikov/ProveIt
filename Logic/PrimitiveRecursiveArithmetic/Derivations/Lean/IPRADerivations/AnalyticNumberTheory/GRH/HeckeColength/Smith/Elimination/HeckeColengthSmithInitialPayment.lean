import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Elimination.HeckeColengthSmithEliminationDeterminant
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.LocalArithmetic.HeckeColengthMonicUnitReading

/-! An exact paid source determinant supplies the paid initial state
without an extra product or unit witness. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithInitialPayment

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open PacketLanguage (primeCode)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open HeckeColengthIrreducibleSearch (firstMonicIrreducibleWord)
open HeckeColengthMonicTensor (monicProductWord)
open HeckeColengthMonicUnitReading (monic_tensor_unit_search_succeeds)
open HeckeColengthMonicWordLift (prescribedMonicWord lift_monic_word_lt)
open HeckeColengthPackedMinor (modulus width unitWord)
open HeckeColengthPackedProducts (productTable subst_productTable)
open HeckeColengthPivotMatrix (unitVector)
open HeckeColengthRawPivotUnitReading (raw_packet_modulus_positive raw_packet_tensor_unit_certified)
open HeckeColengthResidueAlgebra (productVector subst_productVector packed_vectors_eq_of_entries)
open HeckeColengthResidueDeterminant (residueDeterminant subst_residueDeterminant residue_determinant_coordinate_reduced)
open HeckeColengthResidueSums (scalarVector)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor)
open HeckeColengthResidueUnitLaws (certified_left_unit_at)
open HeckeColengthResidueUnitSearch (unitBit subst_unitBit)
open HeckeColengthSelectedDeterminant (residueWordVector)
open HeckeColengthSmithElimination (smithState smith_state_field_at)
open HeckeColengthSmithEliminationDeterminant (smithStateDeterminant smithDeterminantPaid)
open TerminalRowMultiplicity (subst_digitRows)

set_option autoImplicit false
set_option maxHeartbeats 800000

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- In the actual accepted basis the initial Smith state's product is
the literal packed determinant of the source matrix. -/
theorem smith_initial_determinant_eq (P C A n : PTm k)
    (positive : Γ ⊢[PRAAx] le one (modulus P)) (cert : Γ ⊢[PRAAx] unitBit P C (unitWord P) ≐ one) :
    let Q := modulus P
    let d := width P
    let T := productTable P C
    let U := unitVector P
    Γ ⊢[PRAAx] smithStateDeterminant P C U (smithState A n zero U) ≐ residueDeterminant Q T d U A n := by
  intro Q d T U
  let E := residueDeterminant Q T d U A n
  have first : Γ ⊢[PRAAx] smithStateDeterminant P C U (smithState A n zero U) ≐ productVector Q T d U E := by
    unfold smithStateDeterminant
    ipra_congr (productVector (var 0) (var 1) (var 2) (var 3)
      (residueDeterminant (var 0) (var 1) (var 2) (var 4) (var 5) (var 6)) : PTm 7)
      with [.eqRefl Q, .eqRefl T, .eqRefl d, smith_state_field_at A n zero U 3, .eqRefl U,
        smith_state_field_at A n zero U 0, smith_state_field_at A n zero U 1]
  refine first.eqTrans (packed_vectors_eq_of_entries d _ _ ⟨_, _, rfl⟩ ⟨_, _, rfl⟩ (.allI (.impI ?_)))
  let P' := Syn.shift P
  let C' := Syn.shift C
  let A' := Syn.shift A
  let n' := Syn.shift n
  let Q' := modulus P'
  let d' := width P'
  let T' := productTable P' C'
  let U' := unitVector P'
  let E' := residueDeterminant Q' T' d' U' A' n'
  let l : PTm (k+1) := var 0
  let Δ := lt l (Syn.shift d) :: Γ.map Fm.shift
  have live : Δ ⊢[PRAAx] lt l d' := by
    simpa only [Δ, P', d', d, width, Syn.shift, subst_fstT, subst_sndT] using
      (Prf.hyp0 : Δ ⊢[PRAAx] lt l (Syn.shift d))
  have hQ : Δ ⊢[PRAAx] le one Q' := by
    simpa only [P', Q', modulus, Syn.shift, subst_fstT] using (Order.shift_one_le positive).wk
  have cert' : Δ ⊢[PRAAx] unitBit P' C' (unitWord P') ≐ one := by
    simpa only [P', C', Fm.shift, Fm.subst_eq, Syn.shift, subst_unitBit, unitWord, subst_sndT,
      ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] using cert.shift.wk
  have product := (certified_left_unit_at P' C' (unitWord P') E' l hQ cert' live).eqTrans
    (residue_determinant_coordinate_reduced Q' T' d' U' A' n' l hQ live)
  simpa only [Δ, P', C', A', n', Q', d', T', U', E', Q, d, T, U, E, l, Syn.shift, subst_entry,
    subst_residueDeterminant, subst_productVector, subst_productTable, width, modulus, unitVector, unitWord,
    residueWordVector, subst_digitRows, subst_fstT, subst_sndT] using product

/-- The original packed determinant payment directly satisfies the
initial-state premise of the uniform paid Smith calculation. -/
theorem monic_smith_initial_paid (p D S H A n W : PTm k)
    (hpc : Γ ⊢[PRAAx] le one (ap1 primeCode p)) (hD : Γ ⊢[PRAAx] le one D) :
    let q := pw p (succ H)
    let F := prescribedMonicWord p (succ H) D
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    let Q := modulus P
    let d := width P
    let T := productTable P C
    let U := unitVector P
    (Γ ⊢[PRAAx] productVector Q T d (residueDeterminant Q T d U A n) W ≐ scalarVector Q d (pw p H) U) →
    (Γ ⊢[PRAAx] smithDeterminantPaid P C p H (smithStateDeterminant P C U (smithState A n zero U)) W) := by
  intro q F C P Q d T U paid
  have hp := (prime_of_test hpc).andE₁
  have hq : Γ ⊢[PRAAx] le two q := le_trans hp (le_base_pw (Order.lt_succ_of_le (zero_le H)))
  have basePos := le_trans le_one_two hq
  have fit := lift_monic_word_lt p q D (firstMonicIrreducibleWord p D) basePos
  have positive := raw_packet_modulus_positive q D C S basePos
  have cert := raw_packet_tensor_unit_certified q D C S (monic_tensor_unit_search_succeeds q D F hq hD fit)
  have initial := smith_initial_determinant_eq P C A n positive cert
  refine (?_ : Γ ⊢[PRAAx] productVector Q T d (smithStateDeterminant P C U (smithState A n zero U)) W ≐
    productVector Q T d (residueDeterminant Q T d U A n) W).eqTrans paid
  ipra_congr (productVector (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [.eqRefl Q, .eqRefl T, .eqRefl d, initial, .eqRefl W]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithInitialPayment
