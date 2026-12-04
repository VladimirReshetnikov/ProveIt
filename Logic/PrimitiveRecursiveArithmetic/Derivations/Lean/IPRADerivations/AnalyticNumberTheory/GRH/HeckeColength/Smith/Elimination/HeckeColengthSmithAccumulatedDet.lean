import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Elimination.HeckeColengthSmithElimination

/-! Multiplying by the running signed pivot product preserves the exact
determinant across the computed two-sided Smith step. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithAccumulatedDet

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open PacketLanguage (primeCode)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthIrreducibleSearch (firstMonicIrreducibleWord)
open HeckeColengthMonicWordLift (prescribedMonicWord lift_monic_word_lt)
open HeckeColengthNormalizedColumn (divisibleSourceColumn)
open HeckeColengthMonicResidueRepack (monic_raw_residue_tensor_assoc)
open HeckeColengthMonicTensor (monicProductWord subst_monicProductWord)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable subst_productTable)
open HeckeColengthRawPivotUnitReading (raw_packet_modulus_positive raw_packet_tensor_unit_fields)
open HeckeColengthResidueAlgebra (productVector subst_productVector packed_vectors_eq_of_entries)
open HeckeColengthResidueDeterminant (residueDeterminant subst_residueDeterminant)
open HeckeColengthResidueMinorSign (residueSignBit subst_residueSignBit)
open HeckeColengthResidueOrderedMinor (orderedResidueMinor subst_orderedResidueMinor)
open HeckeColengthResiduePivotLaplace (clearedOutsidePivot subst_clearedOutsidePivot)
open HeckeColengthResidueScalar (product_vector_scale_left)
open HeckeColengthResidueSums (scalarVector scalar_vector_at subst_scalarVector)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor subst_rawPacketFromTensor)
open HeckeColengthSmithClearing (smithRowClear subst_smithRowClear smithCrossClear subst_smithCrossClear)
open HeckeColengthSmithLaplace (monic_smith_cross_laplace_at)
open HeckeColengthSmithElimination (smithAdvance smithStateField smith_state_field_at)
open HeckeColengthSmithGlobalLaplace (monic_smith_global_column_cleared)
open HeckeColengthSmithMatrixMinimum (smithMatrixCells smithMatrixMinimum smith_matrix_minimum_position)
open HeckeColengthSourceMinimum (minimumValuationPosition)

set_option autoImplicit false
set_option maxHeartbeats 850000

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- The real packed determinant is one residue vector equality,
with the cofactor sign applied to the original pivot in its own basis. -/
theorem monic_smith_cross_laplace_vector (q D F S U A r c m : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D)
    (hF : Γ ⊢[PRAAx] lt F (pw q D))
    (hr : Γ ⊢[PRAAx] lt r (succ m)) (hc : Γ ⊢[PRAAx] lt c (succ m)) :
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    let Q := modulus P
    let d := width P
    let T := productTable P C
    let B := smithRowClear P C A r c (succ m)
    let X := smithCrossClear P C A r c (succ m)
    let E := residueDeterminant Q T d U (orderedResidueMinor X m r c) m
    let s := residueSignBit Q (par (r+c))
    let Y := scalarVector Q d s (cell A r c)
    (Γ ⊢[PRAAx] clearedOutsidePivot B m r c d) →
    (Γ ⊢[PRAAx] residueDeterminant Q T d U A (succ m) ≐ productVector Q T d Y E) := by
  intro C P Q d T B X E s Y cleared
  refine packed_vectors_eq_of_entries d _ _ ⟨_, _, rfl⟩ ⟨_, _, rfl⟩ (.allI (.impI ?_))
  let q' := Syn.shift q
  let D' := Syn.shift D
  let F' := Syn.shift F
  let S' := Syn.shift S
  let U' := Syn.shift U
  let A' := Syn.shift A
  let r' := Syn.shift r
  let c' := Syn.shift c
  let m' := Syn.shift m
  let C' := monicProductWord q' D' F'
  let P' := rawPacketFromTensor q' D' C' S'
  let Q' := modulus P'
  let d' := width P'
  let T' := productTable P' C'
  let B' := smithRowClear P' C' A' r' c' (succ m')
  let X' := smithCrossClear P' C' A' r' c' (succ m')
  let E' := residueDeterminant Q' T' d' U' (orderedResidueMinor X' m' r' c') m'
  let s' := residueSignBit Q' (par (r'+c'))
  let Y' := scalarVector Q' d' s' (cell A' r' c')
  let l : PTm (k+1) := var 0
  let Δ := lt l (Syn.shift d) :: Γ.map Fm.shift
  have hc' : Δ ⊢[PRAAx] lt c' (succ m') := by
    simpa only [c', m', Syn.shift, ConciseIPRA.PTm.subst_succ] using (Order.shift_lt hc).wk
  have hr' : Δ ⊢[PRAAx] lt r' (succ m') := by
    simpa only [r', m', Syn.shift, ConciseIPRA.PTm.subst_succ] using (Order.shift_lt hr).wk
  have fit : Δ ⊢[PRAAx] lt F' (pw q' D') := by
    simpa only [F', q', D', Syn.shift, pw, subst_ap2] using (Order.shift_lt hF).wk
  have live : Δ ⊢[PRAAx] lt l d' := by
    simpa only [Δ, d', P', C', d, P, C, q', D', F', S', width, Syn.shift, subst_fstT, subst_sndT,
      subst_rawPacketFromTensor, subst_monicProductWord] using (Prf.hyp0 : Δ ⊢[PRAAx] lt l (Syn.shift d))
  have clear : Δ ⊢[PRAAx] clearedOutsidePivot B' m' r' c' d' := by
    simpa only [Δ, B', B, A', r', c', m', d', P', C', d, P, C, q', D', F', S', width, Syn.shift, Fm.shift,
      subst_clearedOutsidePivot, subst_smithRowClear, subst_fstT, subst_sndT, subst_rawPacketFromTensor,
      subst_monicProductWord, ConciseIPRA.PTm.subst_succ] using cleared.shift.wk
  have expansion := monic_smith_cross_laplace_at q' D' F' S' U' A' r' c' m' l
    (shift_two_le hq).wk (Order.shift_one_le hD).wk fit hr' hc' live clear
  have positive := raw_packet_modulus_positive (Γ := Δ) q' D' C' S' (le_trans le_one_two (shift_two_le hq).wk)
  have scale := product_vector_scale_left Q' T' d' s' (cell A' r' c') E' positive
  have read :=
    (entry_congr scale (.eqRefl l)).eqTrans (scalar_vector_at Q' d' s' (productVector Q' T' d' (cell A' r' c') E') l live)
  have result := expansion.eqTrans read.eqSymm
  simpa only [Δ, l, q', D', F', S', U', A', r', c', m', C', P', Q', d', T', B', X', E', s', Y',
    Q, d, T, X, E, s, Y, P, C, Syn.shift, modulus, width, subst_fstT, subst_sndT, subst_cell, subst_entry,
    subst_scalarVector, subst_productVector, subst_residueDeterminant, subst_residueSignBit, subst_productTable,
    subst_rawPacketFromTensor, subst_monicProductWord, subst_orderedResidueMinor, subst_smithCrossClear,
    ConciseIPRA.PTm.subst_succ, subst_ap1, PTm.subst_add] using result

/-- The running product multiplied by the current determinant is
invariant after appending the literal signed pivot. -/
theorem monic_smith_cross_accumulated_at (q D F S U A r c m V : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D)
    (hF : Γ ⊢[PRAAx] lt F (pw q D))
    (hr : Γ ⊢[PRAAx] lt r (succ m)) (hc : Γ ⊢[PRAAx] lt c (succ m)) :
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    let Q := modulus P
    let d := width P
    let T := productTable P C
    let B := smithRowClear P C A r c (succ m)
    let X := smithCrossClear P C A r c (succ m)
    let E := residueDeterminant Q T d U (orderedResidueMinor X m r c) m
    let s := residueSignBit Q (par (r+c))
    let Y := scalarVector Q d s (cell A r c)
    (Γ ⊢[PRAAx] clearedOutsidePivot B m r c d) →
    (Γ ⊢[PRAAx] productVector Q T d V (residueDeterminant Q T d U A (succ m)) ≐
      productVector Q T d (productVector Q T d V Y) E) := by
  intro C P Q d T B X E s Y cleared
  have det := monic_smith_cross_laplace_vector q D F S U A r c m hq hD hF hr hc cleared
  have rewrite : Γ ⊢[PRAAx] productVector Q T d V (residueDeterminant Q T d U A (succ m)) ≐
      productVector Q T d V (productVector Q T d Y E) := by
    ipra_congr (productVector (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
      with [.eqRefl Q, .eqRefl T, .eqRefl d, .eqRefl V, det]
  exact rewrite.eqTrans (monic_raw_residue_tensor_assoc q D F S V Y E hq hD hF).eqSymm

/-- The state returned by the actual global Smith advance preserves the
product of its previous running pivot factor and determinant. -/
theorem monic_smith_advance_preserves_determinant (p D S U A m H e V : PTm k)
    (hpc : Γ ⊢[PRAAx] le one (ap1 primeCode p)) (hD : Γ ⊢[PRAAx] le one D)
    (found : Γ ⊢[PRAAx] lt (firstMonicIrreducibleWord p D) (pw p D)) :
    let n := succ m
    let q := pw p (succ H)
    let F := prescribedMonicWord p (succ H) D
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    let Q := modulus P
    let d := width P
    let T := productTable P C
    let state := smithAdvance P C p (succ H) A m e V
    (Γ ⊢[PRAAx] lt (smithMatrixMinimum p (succ H) d A n) (succ H)) →
    (Γ ⊢[PRAAx] divisibleSourceColumn Q d one (smithMatrixCells A n) (n*n)) →
    (Γ ⊢[PRAAx] productVector Q T d V (residueDeterminant Q T d U A n) ≐
      productVector Q T d (smithStateField state 3)
        (residueDeterminant Q T d U (smithStateField state 0) (smithStateField state 1))) := by
  intro n q F C P Q d T state strict reduced
  let Z := smithMatrixCells A n
  let t := minimumValuationPosition p (succ H) d Z (n*n)
  let a := quo t d
  let r := quo a n
  let c := rem a n
  let X := smithCrossClear P C A r c n
  let R := orderedResidueMinor X m r c
  let Y := scalarVector Q d (residueSignBit Q (par (r+c))) (cell A r c)
  let W := productVector Q T d V Y
  let total := e + smithMatrixMinimum p (succ H) d A n
  have hp := (prime_of_test hpc).andE₁
  have hq : Γ ⊢[PRAAx] le two q := le_trans hp (le_base_pw (Order.lt_succ_of_le (zero_le H)))
  have fit := lift_monic_word_lt p q D (firstMonicIrreducibleWord p D) (le_trans le_one_two hq)
  have fields := raw_packet_tensor_unit_fields (Γ := Γ) q D C S
  have dPos : Γ ⊢[PRAAx] le one d := le_congr (.eqRefl one) fields.andE₂.andE₁.eqSymm hD
  have hn : Γ ⊢[PRAAx] le one n := Order.succ_le_succ (zero_le m)
  have loc := smith_matrix_minimum_position p (succ H) d A n dPos hn
  have clear := monic_smith_global_column_cleared p D S A m H hpc hD found strict reduced
  have accumulate := monic_smith_cross_accumulated_at q D F S U A r c m V hq hD fit loc.andE₁ loc.andE₂.andE₁ clear
  have outMatrix : Γ ⊢[PRAAx] smithStateField state 0 ≐ R := smith_state_field_at R m total W 0
  have outWidth : Γ ⊢[PRAAx] smithStateField state 1 ≐ m := smith_state_field_at R m total W 1
  have outProduct : Γ ⊢[PRAAx] smithStateField state 3 ≐ W := smith_state_field_at R m total W 3
  refine accumulate.eqTrans ?_
  ipra_congr (productVector (var 0) (var 1) (var 2) (var 3)
    (residueDeterminant (var 0) (var 1) (var 2) (var 4) (var 5) (var 6)) : PTm 7)
    with [.eqRefl Q, .eqRefl T, .eqRefl d, outProduct.eqSymm, .eqRefl U, outMatrix.eqSymm, outWidth.eqSymm]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithAccumulatedDet
