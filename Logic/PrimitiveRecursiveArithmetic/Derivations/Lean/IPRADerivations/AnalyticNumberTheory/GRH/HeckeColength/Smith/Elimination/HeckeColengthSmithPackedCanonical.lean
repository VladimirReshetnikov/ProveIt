import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Elimination.HeckeColengthPackedSmithInput
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Elimination.HeckeColengthSmithCanonicalBit
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Elimination.HeckeColengthSmithRemainder

/-! The literal row-major word compiler produces the exact canonical
matrix guard needed by the Smith calculation. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithPackedCanonical

open_ipra exports
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthNormalizedColumn (divisibleSourceColumn divisibleResidueRow subst_divisibleResidueRow)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedSmithInput (packedSmithInput subst_packedSmithInput packed_smith_input_at)
open HeckeColengthRawResidueInput (rawInputDigit raw_input_vector_at)
open HeckeColengthSmithCanonicalBit (smithCanonicalBit smith_canonical_bit_reflect)
open HeckeColengthSmithMatrixMinimum (smithMatrixCells subst_smithMatrixCells smith_matrix_cells_index_at)

set_option autoImplicit false
set_option maxHeartbeats 690000

variable {k : ℕ} {Γ : List (Fm PTm k)}

private theorem packed_cell_canonical (P W n i j : PTm k)
    (hQ : Γ ⊢[PRAAx] le one (modulus P)) (hi : Γ ⊢[PRAAx] lt i n) (hj : Γ ⊢[PRAAx] lt j n) :
    Γ ⊢[PRAAx] divisibleResidueRow (modulus P) (width P) one (cell (packedSmithInput P W n n) i j) := by
  refine .allI (.impI ?_)
  let P' := Syn.shift P
  let W' := Syn.shift W
  let n' := Syn.shift n
  let i' := Syn.shift i
  let j' := Syn.shift j
  let l : PTm (k+1) := var 0
  let Δ := lt l (Syn.shift (width P)) :: Γ.map Fm.shift
  let Q := modulus P'
  let d := width P'
  let x := entry (cell (packedSmithInput P' W' n' n') i' j') l
  have live : Δ ⊢[PRAAx] lt l d := by
    simpa only [Δ, P', d, width, Syn.shift, subst_fstT, subst_sndT] using
      (Prf.hyp0 : Δ ⊢[PRAAx] lt l (Syn.shift (width P)))
  have positive : Δ ⊢[PRAAx] le one Q := by
    simpa only [P', Q, modulus, Syn.shift, subst_fstT] using (Order.shift_one_le hQ).wk
  let a := j'+n'*i'
  have raw := packed_smith_input_at (Γ := Δ) P' W' n' n' i' j' (Order.shift_lt hi).wk (Order.shift_lt hj).wk
  have read : Δ ⊢[PRAAx] x ≐ rawInputDigit P' W' a l :=
    (entry_congr raw (.eqRefl l)).eqTrans (raw_input_vector_at P' W' a l live)
  have small : Δ ⊢[PRAAx] lt (rawInputDigit P' W' a l) Q := rem_lt _ _ positive
  have result := Prf.andI (lt_congr read.eqSymm (.eqRefl Q) small) (rem_one (Γ := Δ) x)
  simpa only [Δ, P', W', n', i', j', l, x, Q, d, Syn.shift, subst_packedSmithInput, subst_cell, subst_entry,
    modulus, width, subst_fstT, subst_sndT, ConciseIPRA.PTm.subst_zero, ConciseIPRA.PTm.subst_succ] using result

/-- The exact original word layout automatically supplies the
canonical matrix bit for the full decoded square matrix. -/
theorem packed_smith_input_canonical (P W n : PTm k)
    (positive : Γ ⊢[PRAAx] le one (modulus P)) :
    Γ ⊢[PRAAx] smithCanonicalBit (modulus P) (width P) (packedSmithInput P W n n) n ≐ one := by
  let A := packedSmithInput P W n n
  refine (smith_canonical_bit_reflect (modulus P) (width P) A n).iffMpr (.allI (.impI ?_))
  let i : PTm (k+1) := var 0
  let Δ := lt i (Syn.shift (n*n)) :: Γ.map Fm.shift
  let n' := Syn.shift n
  let P' := Syn.shift P
  let W' := Syn.shift W
  let A' := packedSmithInput P' W' n' n'
  let Q := modulus P'
  let d := width P'
  let Z := smithMatrixCells A' n'
  have live : Δ ⊢[PRAAx] lt i (n'*n') := by
    simpa only [Δ, n', Syn.shift, PTm.subst_mul] using (Prf.hyp0 : Δ ⊢[PRAAx] lt i (Syn.shift (n*n)))
  have hn : Δ ⊢[PRAAx] le one n' := by
    refine .orE (zero_or_succ n') ?_ ?_
    · have impossible := lt_congr (.eqRefl i) ((congrMul Prf.hyp0 Prf.hyp0).eqTrans (mul_zero zero)) live.wk
      exact .botE _ (lt_irrefl i _ (lt_of_lt_of_le impossible (zero_le i)))
    · exact le_congr (.eqRefl one) (eq_succ_pred Prf.hyp0).eqSymm (Order.succ_le_succ (zero_le (pred n')))
  have hQ : Δ ⊢[PRAAx] le one Q := by
    simpa only [Q, P', modulus, Syn.shift, subst_fstT] using (Order.shift_one_le positive).wk
  have canon := packed_cell_canonical P' W' n' (quo i n') (rem i n') hQ
    (Division.quo_lt_of_lt_mul (Common.pos_of_one_le hn) live) (rem_lt i n' hn)
  have read := (smith_matrix_cells_index_at A' n' i live).eqSymm
  have fact := HeckeColengthSmithRemainder.divisible_row_congr Q d one read canon
  simpa only [Δ, i, P', W', n', A', A, Q, d, Z, Syn.shift, subst_entry, subst_packedSmithInput,
    subst_smithMatrixCells, modulus, width, subst_fstT, subst_sndT,
    ConciseIPRA.PTm.subst_zero, ConciseIPRA.PTm.subst_succ] using fact

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithPackedCanonical
