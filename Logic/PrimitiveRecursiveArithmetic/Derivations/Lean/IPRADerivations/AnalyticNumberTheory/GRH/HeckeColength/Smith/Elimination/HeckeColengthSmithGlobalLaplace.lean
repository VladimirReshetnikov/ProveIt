import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Elimination.HeckeColengthSmithLaplace
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Elimination.HeckeColengthSmithNextMinimum

/-! The bounded global minimum supplies the cleared-column guard
of the determinant recurrence on the original packed matrix. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithGlobalLaplace

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open PacketLanguage (primeCode)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open HeckeColengthIrreducibleSearch (firstMonicIrreducibleWord subst_firstMonicIrreducibleWord)
open HeckeColengthMonicTensor (monicProductWord subst_monicProductWord)
open HeckeColengthMonicWordLift (prescribedMonicWord subst_prescribedMonicWord lift_monic_word_lt)
open HeckeColengthNormalizedColumn (divisibleSourceColumn subst_divisibleSourceColumn)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable)
open HeckeColengthRawPivotUnitReading (raw_packet_tensor_unit_fields)
open HeckeColengthResidueAlgebra (productVector)
open HeckeColengthResidueDeterminant (residueDeterminant)
open HeckeColengthResidueMinorSign (residueSignBit)
open HeckeColengthResidueOrderedMinor (orderedResidueMinor)
open HeckeColengthResiduePivotLaplace (clearedOutsidePivot)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor subst_rawPacketFromTensor)
open HeckeColengthSmithClearing (smithRowClear subst_smithRowClear smithCrossClear monic_smith_row_clear_at)
open HeckeColengthSmithLaplace (monic_smith_cross_laplace_at)
open HeckeColengthSmithMatrixMinimum (smithMatrixCells subst_smithMatrixCells smithMatrixMinimum
  subst_smithMatrixMinimum smith_matrix_minimum_position)
open HeckeColengthSmithNextMinimum (reduced_matrix_cell)
open HeckeColengthSmithPivotQuotient (monic_smith_pivot_quotient_live)
open HeckeColengthSourceMinimum (minimumValuationPosition subst_minimumValuationPosition)

set_option autoImplicit false
set_option maxHeartbeats 830000

variable {k : ℕ} {Γ : List (Fm PTm k)}

private theorem monic_smith_global_column_zero_at (p D S A n H i l : PTm k)
    (hpc : Γ ⊢[PRAAx] le one (ap1 primeCode p)) (hD : Γ ⊢[PRAAx] le one D)
    (hn : Γ ⊢[PRAAx] le one n) (found : Γ ⊢[PRAAx] lt (firstMonicIrreducibleWord p D) (pw p D))
    (hi : Γ ⊢[PRAAx] lt i n) :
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
    (Γ ⊢[PRAAx] lt (smithMatrixMinimum p (succ H) d A n) (succ H)) →
    (Γ ⊢[PRAAx] divisibleSourceColumn Q d one Z (n*n)) →
    (Γ ⊢[PRAAx] neg (i ≐ r)) →
    (Γ ⊢[PRAAx] lt l d) →
    (Γ ⊢[PRAAx] entry (cell (smithRowClear P C A r c n) i c) l ≐ zero) := by
  intro q F C P Q d Z t a r c strict reduced hne hl
  have hp := (prime_of_test hpc).andE₁
  have hq : Γ ⊢[PRAAx] le two q := le_trans hp (le_base_pw (Order.lt_succ_of_le (zero_le H)))
  have fields := raw_packet_tensor_unit_fields (Γ := Γ) q D C S
  have dPos : Γ ⊢[PRAAx] le one d := le_congr (.eqRefl one) fields.andE₂.andE₁.eqSymm hD
  have loc := smith_matrix_minimum_position p (succ H) d A n dPos hn
  have hr := loc.andE₁
  have hc := loc.andE₂.andE₁
  have pivot := reduced_matrix_cell Q d A n r c hn hr hc reduced
  have target := reduced_matrix_cell Q d A n i c hn hi hc reduced
  have quotient := monic_smith_pivot_quotient_live p D S A n H i c hpc hD hn found hi hc strict pivot target
  exact monic_smith_row_clear_at q D F S A r c n i l hq hD hr hc hi hne quotient hl

/-- The actual global minimum supplies the full cleared-column guard
on the literal first-side shear, from canonical source coordinates. -/
theorem monic_smith_global_column_cleared (p D S A m H : PTm k)
    (hpc : Γ ⊢[PRAAx] le one (ap1 primeCode p)) (hD : Γ ⊢[PRAAx] le one D)
    (found : Γ ⊢[PRAAx] lt (firstMonicIrreducibleWord p D) (pw p D)) :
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
    (Γ ⊢[PRAAx] lt (smithMatrixMinimum p (succ H) d A n) (succ H)) →
    (Γ ⊢[PRAAx] divisibleSourceColumn Q d one Z (n*n)) →
    (Γ ⊢[PRAAx] clearedOutsidePivot (smithRowClear P C A r c n) m r c d) := by
  intro n q F C P Q d Z t a r c strict reduced
  refine .allI (.impI (.impI (.allI (.impI ?_))))
  let p' := Syn.shift (Syn.shift p)
  let D' := Syn.shift (Syn.shift D)
  let S' := Syn.shift (Syn.shift S)
  let A' := Syn.shift (Syn.shift A)
  let m' := Syn.shift (Syn.shift m)
  let H' := Syn.shift (Syn.shift H)
  let n' := succ m'
  let q' := pw p' (succ H')
  let F' := prescribedMonicWord p' (succ H') D'
  let C' := monicProductWord q' D' F'
  let P' := rawPacketFromTensor q' D' C' S'
  let Q' := modulus P'
  let d' := width P'
  let Z' := smithMatrixCells A' n'
  let t' := minimumValuationPosition p' (succ H') d' Z' (n'*n')
  let a' := quo t' d'
  let r' := quo a' n'
  let c' := rem a' n'
  let i : PTm (k+2) := var 1
  let l : PTm (k+2) := var 0
  let Δ := lt l (Syn.shift (Syn.shift d)) ::
    (neg (var 0 ≐ Syn.shift r) :: lt (var 0) (succ (Syn.shift m)) :: Γ.map Fm.shift).map Fm.shift
  have live : Δ ⊢[PRAAx] lt i n' := by
    have raw : Δ ⊢[PRAAx] (lt (var 0) (succ (Syn.shift m))).shift := Prf.hyp0.wk.wk
    simpa only [i, n', m', Fm.shift, Syn.shift, subst_lt, ConciseIPRA.PTm.subst_succ, Syn.subst_var,
      Fin.succ_zero_eq_one] using raw
  have away : Δ ⊢[PRAAx] neg (i ≐ r') := by
    have raw : Δ ⊢[PRAAx] (neg (var 0 ≐ Syn.shift r)).shift := Prf.hyp0.wk
    simpa only [i, r', a', t', Z', d', P', C', F', q', n', A', S', H', p', D', m', r, a, t, Z, d, P, C, F, q, n,
      Fm.shift, Syn.shift, subst_neg, Fm.subst_eq, subst_minimumValuationPosition, subst_smithMatrixCells,
      subst_rawPacketFromTensor, subst_monicProductWord, subst_prescribedMonicWord, quo, rem, pw, subst_ap2,
      width, subst_fstT, subst_sndT, PTm.subst_mul, ConciseIPRA.PTm.subst_succ, Syn.subst_var,
      Fin.succ_zero_eq_one] using raw
  have coord : Δ ⊢[PRAAx] lt l d' := by
    simpa only [Δ, l, d', P', C', F', q', d, P, C, F, q, p', D', S', H', width, Syn.shift, subst_fstT, subst_sndT,
      subst_rawPacketFromTensor, subst_monicProductWord, subst_prescribedMonicWord, pw, subst_ap2,
      ConciseIPRA.PTm.subst_succ] using (Prf.hyp0 : Δ ⊢[PRAAx] lt l (Syn.shift (Syn.shift d)))
  have prime' : Δ ⊢[PRAAx] le one (ap1 primeCode p') := by
    simpa only [Δ, p', Syn.shift, subst_ap1, List.map_cons] using
      (Order.shift_one_le (Order.shift_one_le hpc)).wk.wk.wk
  have found' : Δ ⊢[PRAAx] lt (firstMonicIrreducibleWord p' D') (pw p' D') := by
    simpa only [Δ, p', D', Syn.shift, subst_firstMonicIrreducibleWord, pw, subst_ap2, List.map_cons] using
      (Order.shift_lt (Order.shift_lt found)).wk.wk.wk
  have strict' : Δ ⊢[PRAAx] lt (smithMatrixMinimum p' (succ H') d' A' n') (succ H') := by
    simpa only [Δ, p', D', S', A', H', n', m', d', P', C', F', q', n, d, P, C, F, q, Syn.shift,
      subst_smithMatrixMinimum, width, subst_fstT, subst_sndT, subst_rawPacketFromTensor, subst_monicProductWord,
      subst_prescribedMonicWord, pw, subst_ap2, ConciseIPRA.PTm.subst_succ, List.map_cons] using
        (Order.shift_lt (Order.shift_lt strict)).wk.wk.wk
  have reduced' : Δ ⊢[PRAAx] divisibleSourceColumn Q' d' one Z' (n'*n') := by
    simpa only [Δ, Q', d', P', C', F', q', p', D', S', H', A', n', m', Z', Q, d, P, C, F, q, n, Z,
      Syn.shift, Fm.shift, modulus, width, subst_fstT, subst_sndT, subst_rawPacketFromTensor,
      subst_monicProductWord, subst_prescribedMonicWord, subst_smithMatrixCells, subst_divisibleSourceColumn,
      pw, subst_ap2, PTm.subst_mul, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero, List.map_cons] using
        reduced.shift.shift.wk.wk.wk
  have hn' : Δ ⊢[PRAAx] le one n' := Order.succ_le_succ (zero_le m')
  have proof := monic_smith_global_column_zero_at p' D' S' A' n' H' i l prime'
    (Order.shift_one_le (Order.shift_one_le hD)).wk.wk.wk hn' found' live strict' reduced' away coord
  simpa only [Δ, i, l, r', c', a', t', Z', d', P', C', F', q', n', A', S', H', p', D', m', r, c, a, t, Z, d,
    P, C, F, q, n, Syn.shift, subst_smithRowClear, subst_cell, subst_entry, subst_minimumValuationPosition,
    subst_smithMatrixCells, subst_rawPacketFromTensor, subst_monicProductWord, subst_prescribedMonicWord,
    quo, rem, pw, subst_ap2, width, subst_fstT, subst_sndT, PTm.subst_mul, ConciseIPRA.PTm.subst_succ,
    Syn.subst_var, Fin.succ_zero_eq_one, ConciseIPRA.PTm.subst_zero] using proof

/-- The uniform packed determinant step uses the actual computed minimum,
unchanged pivot, and ordered smaller matrix after both shears. -/
theorem monic_smith_global_laplace_at (p D S U A m H l : PTm k)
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
    let Z := smithMatrixCells A n
    let t := minimumValuationPosition p (succ H) d Z (n*n)
    let a := quo t d
    let r := quo a n
    let c := rem a n
    let X := smithCrossClear P C A r c n
    (Γ ⊢[PRAAx] lt l d) →
    (Γ ⊢[PRAAx] lt (smithMatrixMinimum p (succ H) d A n) (succ H)) →
    (Γ ⊢[PRAAx] divisibleSourceColumn Q d one Z (n*n)) →
    (Γ ⊢[PRAAx] entry (residueDeterminant Q T d U A n) l ≐
      rem (residueSignBit Q (par (r+c)) * entry (productVector Q T d (cell A r c)
        (residueDeterminant Q T d U (orderedResidueMinor X m r c) m)) l) Q) := by
  intro n q F C P Q d T Z t a r c X hl strict reduced
  have hp := (prime_of_test hpc).andE₁
  have hq : Γ ⊢[PRAAx] le two q := le_trans hp (le_base_pw (Order.lt_succ_of_le (zero_le H)))
  have fit := lift_monic_word_lt p q D (firstMonicIrreducibleWord p D) (le_trans le_one_two hq)
  have fields := raw_packet_tensor_unit_fields (Γ := Γ) q D C S
  have dPos : Γ ⊢[PRAAx] le one d := le_congr (.eqRefl one) fields.andE₂.andE₁.eqSymm hD
  have hn : Γ ⊢[PRAAx] le one n := Order.succ_le_succ (zero_le m)
  have loc := smith_matrix_minimum_position p (succ H) d A n dPos hn
  exact monic_smith_cross_laplace_at q D F S U A r c m l hq hD fit loc.andE₁ loc.andE₂.andE₁ hl
    (monic_smith_global_column_cleared p D S A m H hpc hD found strict reduced)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithGlobalLaplace
