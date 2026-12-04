import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Carry.HeckeColengthColumnDivisibility
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Carry.HeckeColengthSelectedPivot
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Carry.HeckeColengthQuotientSearch
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Elimination.HeckeColengthSmithInitialPayment
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Elimination.HeckeColengthSmithCanonicalBit
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Elimination.HeckeColengthSmithRemainder

/-! Run the paid Smith computation on the minor and quotient returned
by the original augmented-column search. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithSelectedPayment

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open PacketLanguage (primeCode)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open HeckeColengthColumnDivisibility (divisible_source_column_cell_at)
open HeckeColengthMonicTensor (monicProductWord)
open HeckeColengthMonicWordLift (prescribedMonicWord)
open HeckeColengthNormalizedColumn (subst_divisibleResidueRow)
open HeckeColengthPackedMinor (modulus width order unitWord selectedMinor subst_selectedMinor
  augmented_cell_at augmented_coordinate_identity identityCoordinate)
open HeckeColengthPackedProducts (productTable subst_productTable)
open HeckeColengthPivotMatrix (unitVector)
open HeckeColengthQuotientSearch (selectedQuotientBit subst_selectedQuotientBit selectedQuotientSearch
  searchLimit selected_quotient_search_accepted)
open HeckeColengthQuotientWitness (quotientProduct quotient_witness_at scaledUnit)
open HeckeColengthRawPivotUnitReading (raw_packet_modulus_positive)
open HeckeColengthResidueAlgebra (productVector subst_productVector packed_vectors_eq_of_entries)
open HeckeColengthResidueSums (scalarVector subst_scalarVector scalar_vector_at)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor)
open HeckeColengthSelectedDeterminant (residueWordVector selectedDeterminant subst_selectedDeterminant residue_word_vector_at)
open HeckeColengthSelectedPivot (selected_minor_source_column_reduced)
open HeckeColengthSmithCanonicalBit (smithCanonicalBit smith_canonical_bit_reflect)
open HeckeColengthSmithElimination (smithState)
open HeckeColengthSmithEliminationDeterminant (smithDeterminantPaid smithStateDeterminant)
open HeckeColengthSmithInitialPayment (monic_smith_initial_paid)
open HeckeColengthSmithMatrixMinimum
  (smithMatrixCells subst_smithMatrixCells smith_matrix_cells_index_at)
open HeckeColengthSmithRemainder (divisible_row_congr)
open TerminalRowMultiplicity (subst_digitRows)

set_option autoImplicit false
set_option maxHeartbeats 670000

variable {k : ℕ} {Γ : List (Fm PTm k)}

private theorem scaled_unit_coordinate_eq (P a l : PTm k) (live : Γ ⊢[PRAAx] lt l (width P)) :
    Γ ⊢[PRAAx] entry (scaledUnit P a) l ≐
      entry (scalarVector (modulus P) (width P) a (unitVector P)) l := by
  have enc := (augmented_cell_at P a zero (order P) l live).eqTrans
    (augmented_coordinate_identity P a zero (order P) l (le_refl (order P)))
  have index : Γ ⊢[PRAAx] eqb zero (monus (order P) (order P)) ≐ one :=
    (Common.congrEqb (.eqRefl zero) (monus_self (order P))).eqTrans (eqb_of_eq (.eqRefl zero))
  have digit := residue_word_vector_at (modulus P) (width P) (unitWord P) l live
  have weight := (congrMul index (.eqRefl a)).eqTrans (one_mul a)
  have same : Γ ⊢[PRAAx] identityCoordinate P a zero (order P) l ≐
      rem (a * entry (unitVector P) l) (modulus P) :=
    congrAp2 remF (congrMul weight digit.eqSymm) (.eqRefl _)
  exact enc.eqTrans (same.eqTrans (scalar_vector_at (modulus P) (width P) a (unitVector P) l live).eqSymm)

/-- The exact selected quotient test pays the literal determinant
against the same scalar vector used by the Smith recurrence. -/
theorem selected_quotient_payment (P C v a W K : PTm k)
    (accepted : Γ ⊢[PRAAx] selectedQuotientBit P C v a W K ≐ one) :
    let Q := modulus P
    let d := width P
    let T := productTable P C
    let U := unitVector P
    Γ ⊢[PRAAx] productVector Q T d (selectedDeterminant P v W C) (residueWordVector Q d K) ≐
      scalarVector Q d a U := by
  intro Q d T U
  refine packed_vectors_eq_of_entries d _ _ ⟨_, _, rfl⟩ ⟨_, _, rfl⟩ (.allI (.impI ?_))
  let P' := Syn.shift P
  let C' := Syn.shift C
  let v' := Syn.shift v
  let a' := Syn.shift a
  let W' := Syn.shift W
  let K' := Syn.shift K
  let Q' := modulus P'
  let d' := width P'
  let l : PTm (k+1) := var 0
  let Δ := lt l (Syn.shift d) :: Γ.map Fm.shift
  have live : Δ ⊢[PRAAx] lt l d' := by
    simpa only [Δ, l, P', d', d, Syn.shift, width, subst_fstT, subst_sndT] using
      (Prf.hyp0 : Δ ⊢[PRAAx] lt l (Syn.shift d))
  have yes : Δ ⊢[PRAAx] selectedQuotientBit P' C' v' a' W' K' ≐ one := by
    simpa only [P', C', v', a', W', K', Fm.shift, Fm.subst_eq, Syn.shift, subst_selectedQuotientBit,
      ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] using accepted.shift.wk
  have source := quotient_witness_at P' C' (selectedDeterminant P' v' W' C') a' K' l live yes
  have target := scaled_unit_coordinate_eq P' a' l live
  simpa only [Δ, l, P', C', v', a', W', K', Q', d', Q, d, T, U, Syn.shift, quotientProduct, subst_productVector,
    subst_productTable, subst_selectedDeterminant, subst_scalarVector, modulus, width, unitWord, unitVector,
    residueWordVector, subst_digitRows, subst_fstT, subst_sndT] using source.eqTrans target

/-- The literal minor selected from the augmented source has canonical
digits, including when its width is zero. -/
theorem smith_selected_minor_canonical (P v W : PTm k)
    (positive : Γ ⊢[PRAAx] le one (modulus P)) :
    Γ ⊢[PRAAx] smithCanonicalBit (modulus P) (width P) (selectedMinor P v W) (order P) ≐ one := by
  let n := order P
  let d := width P
  let A := selectedMinor P v W
  refine (smith_canonical_bit_reflect (modulus P) d A n).iffMpr (.allI (.impI ?_))
  let t : PTm (k+1) := var 0
  let Δ := lt t (Syn.shift (n*n)) :: Γ.map Fm.shift
  let P' := Syn.shift P
  let v' := Syn.shift v
  let W' := Syn.shift W
  let n' := order P'
  let Q' := modulus P'
  let d' := width P'
  let A' := selectedMinor P' v' W'
  have live : Δ ⊢[PRAAx] lt t (n'*n') := by
    simpa only [Δ, n, n', P', order, Syn.shift, PTm.subst_mul, subst_fstT, subst_sndT] using
      (Prf.hyp0 : Δ ⊢[PRAAx] lt t (Syn.shift (n*n)))
  have hn : Δ ⊢[PRAAx] le one n' := by
    refine .orE (zero_or_succ n') ?_ ?_
    · have empty := lt_congr (.eqRefl t) ((congrMul Prf.hyp0 Prf.hyp0).eqTrans (mul_zero zero)) live.wk
      exact .botE _ (lt_irrefl t _ (lt_of_lt_of_le empty (zero_le t)))
    · exact le_congr (.eqRefl one) (eq_succ_pred Prf.hyp0).eqSymm (Order.succ_le_succ (zero_le (pred n')))
  have pos : Δ ⊢[PRAAx] le one Q' := by
    simpa only [Q', P', modulus, Syn.shift, subst_fstT] using (Order.shift_one_le positive).wk
  have row := Division.quo_lt_of_lt_mul (Common.pos_of_one_le hn) live
  have col := rem_lt t n' hn
  have reduced := divisible_source_column_cell_at Q' d' one A' n' (rem t n') (quo t n') row
    (selected_minor_source_column_reduced P' v' W' (rem t n') pos col)
  have read := (smith_matrix_cells_index_at A' n' t live).eqSymm
  have atIndex := divisible_row_congr Q' d' one read reduced
  simpa only [Δ, t, P', v', W', n', n, A', A, Q', d', d, Syn.shift, subst_entry, subst_selectedMinor, subst_smithMatrixCells,
    order, modulus, width, subst_fstT, subst_sndT, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] using atIndex

/-- A successful original search supplies both initial guards for
the exact selected source matrix, without a separate input matrix
word or payment witness. -/
theorem monic_selected_search_initial_guards (p D S H v : PTm k)
    (hpc : Γ ⊢[PRAAx] le one (ap1 primeCode p)) (hD : Γ ⊢[PRAAx] le one D) :
    let q := pw p (succ H)
    let C := monicProductWord q D (prescribedMonicWord p (succ H) D)
    let P := rawPacketFromTensor q D C S
    let Q := modulus P
    let d := width P
    let m := order P
    let U := unitVector P
    let result := selectedQuotientSearch P C v (pw p H)
    let W := fstT result
    let A := selectedMinor P v W
    let K := residueWordVector Q d (sndT result)
    let initial := smithStateDeterminant P C U (smithState A m zero U)
    (Γ ⊢[PRAAx] lt result (searchLimit P)) →
    (Γ ⊢[PRAAx] (smithCanonicalBit Q d A m ≐ one) ⋏ smithDeterminantPaid P C p H initial K) := by
  intro q C P Q d m U result W A K initial success
  have accepted := (selected_quotient_search_accepted P C v (pw p H) success).andE₂.andE₂
  have paid := selected_quotient_payment P C v (pw p H) W (sndT result) accepted
  have hq := pw_one_le (le_trans le_one_two (prime_of_test hpc).andE₁) (succ H)
  have positive := raw_packet_modulus_positive q D C S hq
  exact .andI (smith_selected_minor_canonical P v W positive)
    (monic_smith_initial_paid p D S H A m K hpc hD paid)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithSelectedPayment
