import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Projection.HeckeColengthSmithBasisPrefix
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Projection.HeckeColengthSmithSourceTransition
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Projection.HeckeColengthSmithColumnAction
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueMatrixAssociative

/-! The computed basis times the original matrix continues to represent
the same active source matrix at every surviving original address. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithBasisTransport

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open PacketLanguage (primeCode)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.RuntimePermutationDeletion (slot subst_slot slot_bound)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthCarryCoefficientSum (dotData subst_dotData dotBody dot_body_at)
open HeckeColengthIrreducibleSearch (firstMonicIrreducibleWord)
open HeckeColengthMonicTensor (monicProductWord)
open HeckeColengthMonicWordLift (prescribedMonicWord lift_monic_word_lt)
open HeckeColengthNormalizedColumn (divisibleSourceColumn)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable)
open HeckeColengthRawPivotUnitReading (raw_packet_tensor_unit_fields raw_packet_modulus_positive)
open HeckeColengthResidueAlgebra (productVector)
open HeckeColengthResidueMatrixAssociative (monic_residue_matrix_product_two_width_assoc_at)
open HeckeColengthResidueMatrixProduct (residueMatrixProductRect residue_matrix_product_rect_at)
open HeckeColengthResidueOrderedMinor (orderedResidueMinor)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor)
open HeckeColengthSmithBasisPrefix (deleteBasisRow subst_deleteBasisRow delete_basis_row_at)
open HeckeColengthSmithClearing (smithCrossClear)
open HeckeColengthSmithColumnAction (smithColumnAgreement smith_column_action_at)
open HeckeColengthSmithMatrixMinimum (smithMatrixCells smithMatrixMinimum smith_matrix_minimum_position)
open HeckeColengthSmithRowMatrix (smithRowMatrix)
open HeckeColengthSmithSourceTransition (monic_smith_source_transition_at)
open HeckeColengthSourceMinimum (minimumValuationPosition)

set_option autoImplicit false
set_option maxHeartbeats 850000

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- Deleting active basis rows commutes with multiplication by the
original square source matrix at every kept coordinate. -/
theorem delete_basis_row_product_at (P C B A m n r i j l : PTm k)
    (hQ : Γ ⊢[PRAAx] le one (modulus P)) (bound : Γ ⊢[PRAAx] le (succ m) n)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j n) (hl : Γ ⊢[PRAAx] lt l (width P)) :
    Γ ⊢[PRAAx] entry (cell (residueMatrixProductRect P C (deleteBasisRow B m n r) A n n) i j) l ≐
      entry (cell (residueMatrixProductRect P C B A n n) (slot r i) j) l := by
  let L := deleteBasisRow B m n r
  let t := slot r i
  have hin : Γ ⊢[PRAAx] lt i n :=
    lt_of_lt_of_le hi (le_trans (le_of_lt (Order.lt_succ_of_le (le_refl m))) bound)
  have htn : Γ ⊢[PRAAx] lt t n := lt_of_lt_of_le (slot_bound m r i hi) bound
  refine (residue_matrix_product_rect_at P C L A n n i j l hin hj hl).eqTrans
    (Prf.eqTrans ?_ (residue_matrix_product_rect_at P C B A n n t j l htn hj hl).eqSymm)
  refine rem_sum_congr dotBody dotBody (dotData P C L A i j l) (dotData P C B A t j l) n
    (Common.pos_of_one_le hQ) (.allI (.impI ?_))
  let P' := Syn.shift P
  let C' := Syn.shift C
  let B' := Syn.shift B
  let A' := Syn.shift A
  let m' := Syn.shift m
  let n' := Syn.shift n
  let r' := Syn.shift r
  let i' := Syn.shift i
  let j' := Syn.shift j
  let l' := Syn.shift l
  let t' := slot r' i'
  let L' := deleteBasisRow B' m' n' r'
  let s : PTm (k+1) := var 0
  let Δ := lt s n' :: Γ.map Fm.shift
  let Q' := modulus P'
  let T' := productTable P' C'
  let d' := width P'
  have read := delete_basis_row_at B' m' n' r' i' s (Order.shift_lt hi).wk (Prf.hyp0 : Δ ⊢[PRAAx] lt s n')
  have mul : Δ ⊢[PRAAx] productVector Q' T' d' (cell L' i' s) (cell A' s j') ≐
      productVector Q' T' d' (cell B' t' s) (cell A' s j') := by
    ipra_congr (productVector (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
      with [.eqRefl Q', .eqRefl T', .eqRefl d', read, .eqRefl (cell A' s j')]
  have result := (dot_body_at (Γ := Δ) P' C' L' A' i' j' s l').eqTrans
    ((entry_congr mul (.eqRefl l')).eqTrans (dot_body_at P' C' B' A' t' j' s l').eqSymm)
  simpa only [Δ, s, n', P', C', B', A', m', r', i', j', l', t', t, L', L, Q', Syn.shift,
    modulus, subst_fstT, subst_dotData, subst_slot, subst_deleteBasisRow] using congrAp2 remF result (.eqRefl Q')

/-- The literal active source matrix continues to represent the given
original source at its correctly reindexed column, using the actual
reconstructed left-basis step. -/
theorem monic_smith_basis_source_step_at (p D S A B O columns m N H i j l : PTm k)
    (hpc : Γ ⊢[PRAAx] le one (ap1 primeCode p)) (hD : Γ ⊢[PRAAx] le one D)
    (found : Γ ⊢[PRAAx] lt (firstMonicIrreducibleWord p D) (pw p D))
    (bound : Γ ⊢[PRAAx] le (succ m) N) (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    let n := succ m
    let q := pw p (succ H)
    let F := prescribedMonicWord p (succ H) D
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    let Q := modulus P
    let d := width P
    let Z := smithMatrixCells A n
    let t := minimumValuationPosition p (succ H) d Z (n*n)
    let a := quo t d
    let r := quo a n
    let c := rem a n
    let L := smithRowMatrix P C A r c n
    let X := smithCrossClear P C A r c n
    let next := orderedResidueMinor X m r c
    let B₁ := residueMatrixProductRect P C L B n N
    let nextBasis := deleteBasisRow B₁ m N r
    let j' := slot c j
    let original := entry columns j'
    let oldReading := residueMatrixProductRect P C B O N N
    (Γ ⊢[PRAAx] lt (smithMatrixMinimum p (succ H) d A n) (succ H)) →
    (Γ ⊢[PRAAx] divisibleSourceColumn Q d one Z (n*n)) →
    (Γ ⊢[PRAAx] lt original N) →
    (Γ ⊢[PRAAx] smithColumnAgreement Q d A oldReading n j' original) →
    (Γ ⊢[PRAAx] lt l d) →
    (Γ ⊢[PRAAx] entry (cell next i j) l ≐
      entry (cell (residueMatrixProductRect P C nextBasis O N N) i original) l) := by
  intro n q F C P Q d Z t a r c L X next B₁ nextBasis j' original oldReading strict reduced origin agree live
  let i' := slot r i
  have hp := (prime_of_test hpc).andE₁
  have hq : Γ ⊢[PRAAx] le two q := le_trans hp (le_base_pw (Order.lt_succ_of_le (zero_le H)))
  have fit := lift_monic_word_lt p q D (firstMonicIrreducibleWord p D) (le_trans le_one_two hq)
  have positive := raw_packet_modulus_positive q D C S (le_trans le_one_two hq)
  have hi' := slot_bound m r i hi
  have hj' := slot_bound m c j hj
  have step := monic_smith_source_transition_at p D S A m H i j l hpc hD found hi hj strict reduced live
  have rel := smith_column_action_at P C L A oldReading n n N i' j' original l positive hi' hj' origin live agree
  have compose := monic_residue_matrix_product_two_width_assoc_at q D F S L B O n N N
    i' original l hq hD fit hi' bound origin live
  have delete := delete_basis_row_product_at P C B₁ O m N r i original l positive bound hi origin live
  exact step.eqTrans (rel.eqTrans (compose.eqSymm.eqTrans delete.eqSymm))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithBasisTransport
