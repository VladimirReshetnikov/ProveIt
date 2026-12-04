import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Projection.HeckeColengthSmithTriangularProjection
import IPRADerivations.Foundations.RuntimePermutationWords

/-! Enumerate the original addresses emitted by the actual Smith steps
as a checked runtime permutation in their original pivot order. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithColumnPermutation

open_ipra exports
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode sequence_length)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords
  (range distinct distinctFrom tuple encode horizon permutationBit checker_reflection encoded_tuple encode_bound encode_decode digit)
open HeckeColengthPackedMinor (width)
open HeckeColengthSmithBasisPrefix (subst_smithBasisPivotColumn)
open HeckeColengthSmithColumnHistory (smith_emitted_columns_distinct)
open HeckeColengthSmithElimination (subst_smithElimination)
open HeckeColengthSmithSourceColumns (smithEmittedColumn subst_smithColumnPrefix)
open HeckeColengthSmithTriangularProjection (smith_emitted_column_original_bound)

set_option autoImplicit false
set_option maxHeartbeats 830000

variable {k : ℕ} {Γ : List (Fm PTm k)}

ipra_subst smithEmittedColumn [subst_entry, subst_smithColumnPrefix, subst_smithBasisPivotColumn, subst_smithElimination]

private def data (P C p H A n U : PTm k) : PTm k := pairVector 6 ![P,C,p,H,A,n,U]
ipra_subst data [pairVector, subst_pairT]

private def field (x : PTm k) (i : Fin 7) : PTm k := pairVectorField 6 x i

private theorem subst_field {n : ℕ} (σ : Fin k → PTm n) (x : PTm k) (i : Fin 7) :
    Syn.subst σ (field x i) = field (Syn.subst σ x) i := subst_pairVectorField σ 6 x i

private theorem field_at (P C p H A n U : PTm k) (i : Fin 7) :
    Γ ⊢[PRAAx] field (data P C p H A n U) i ≐ ![P,C,p,H,A,n,U] i :=
  pairVectorField_eq 6 ![P,C,p,H,A,n,U] (.eqRefl _) i

private def emitsBody : PTm 2 :=
  let x := var 1
  smithEmittedColumn (field x 0) (field x 1) (field x 2) (field x 3) (field x 4) (field x 5) (field x 6) (var 0)

/-- The literal sequence of emitted original column addresses. -/
def smithEmittedColumnWord (P C p H A n U : PTm k) : PTm k :=
  sequence emitsBody n (data P C p H A n U)
ipra_subst smithEmittedColumnWord [subst_sequence, subst_data]

theorem smith_emitted_column_word_at (P C p H A n U i : PTm k) (hi : Γ ⊢[PRAAx] lt i n) :
    Γ ⊢[PRAAx] entry (smithEmittedColumnWord P C p H A n U) i ≐ smithEmittedColumn P C p H A n U i := by
  refine (sequence_decode emitsBody hi).eqTrans ?_
  simp only [emitsBody, inst2, subst_smithEmittedColumn, subst_field, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_congr (smithEmittedColumn (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) : PTm 8)
    with [field_at P C p H A n U 0, field_at P C p H A n U 1, field_at P C p H A n U 2,
      field_at P C p H A n U 3, field_at P C p H A n U 4, field_at P C p H A n U 5,
      field_at P C p H A n U 6, .eqRefl i]

/-- The actual pivot order is a runtime tuple of original indices. -/
theorem smith_emitted_column_tuple (P C p H A n U : PTm k)
    (hd : Γ ⊢[PRAAx] le one (width P)) :
    Γ ⊢[PRAAx] tuple (smithEmittedColumnWord P C p H A n U) n := by
  refine .andI (sequence_length emitsBody n (data P C p H A n U)) (.andI ?_ ?_)
  · refine .allI (.impI ?_)
    let P' := Syn.shift P
    let C' := Syn.shift C
    let p' := Syn.shift p
    let H' := Syn.shift H
    let A' := Syn.shift A
    let n' := Syn.shift n
    let U' := Syn.shift U
    let i : PTm (k+1) := var 0
    let Δ := lt i n' :: Γ.map Fm.shift
    have d : Δ ⊢[PRAAx] le one (width P') := by
      simpa only [P', Syn.shift, width, subst_fstT, subst_sndT] using (Order.shift_one_le hd).wk
    have live : Δ ⊢[PRAAx] lt i n' := Prf.hyp0
    have bound := smith_emitted_column_original_bound P' C' p' H' A' n' U' i d live
    have read := smith_emitted_column_word_at P' C' p' H' A' n' U' i live
    simpa only [Δ, P', C', p', H', A', n', U', i, Syn.shift, subst_smithEmittedColumnWord] using
      lt_congr read.eqSymm (.eqRefl n') bound
  · refine .allI (.impI (.allI (.impI ?_)))
    let first : PTm (k+1) := var 0
    let i : PTm (k+2) := var 0
    let j : PTm (k+2) := var (Fin.succ 0)
    let sh := fun x : PTm k => Syn.shift (Syn.shift x)
    let P' := sh P
    let C' := sh C
    let p' := sh p
    let H' := sh H
    let A' := sh A
    let n' := sh n
    let U' := sh U
    let Δ₁ := lt first (Syn.shift n) :: Γ.map Fm.shift
    let Δ := lt i j :: Δ₁.map Fm.shift
    have live : Δ ⊢[PRAAx] lt j n' := by
      simpa only [Δ, Δ₁, i, j, first, n', sh, Syn.shift, Syn.subst_var] using
        (Order.shift_lt (Prf.hyp0 : Δ₁ ⊢[PRAAx] lt first (Syn.shift n))).wk
    have d : Δ ⊢[PRAAx] le one (width P') := by
      simpa only [P', sh, Fm.shift, Syn.shift, width, subst_fstT, subst_sndT, subst_le, one,
        ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] using hd.shift.wk.shift.wk
    have order : Δ ⊢[PRAAx] lt i j := Prf.hyp0
    have earlier := lt_of_lt_of_le order (le_of_lt live)
    have readI := smith_emitted_column_word_at P' C' p' H' A' n' U' i earlier
    have readJ := smith_emitted_column_word_at P' C' p' H' A' n' U' j live
    have distinct := smith_emitted_columns_distinct P' C' p' H' A' n' U' i j d order live
    have separate : Δ ⊢[PRAAx] neg (entry (smithEmittedColumnWord P' C' p' H' A' n' U') j ≐
        entry (smithEmittedColumnWord P' C' p' H' A' n' U') i) :=
      .impI (distinct.wk.impE (readI.wk.eqSymm.eqTrans (Prf.hyp0.eqSymm.eqTrans readJ.wk)))
    simpa only [Δ, Δ₁, i, j, first, P', C', p', H', A', n', U', sh, Syn.shift, Syn.subst_var, subst_smithEmittedColumnWord] using separate

/-- Encode the literal pivot order in the existing permutation codec. -/
def smithColumnPermutationCode (P C p H A n U : PTm k) : PTm k :=
  encode (smithEmittedColumnWord P C p H A n U) n

theorem smith_column_permutation_code (P C p H A n U : PTm k)
    (hd : Γ ⊢[PRAAx] le one (width P)) :
    Γ ⊢[PRAAx] lt (smithColumnPermutationCode P C p H A n U) (horizon n) ⋏
      permutationBit n (smithColumnPermutationCode P C p H A n U) ≐ one := by
  let w := smithEmittedColumnWord P C p H A n U
  have pack := smith_emitted_column_tuple P C p H A n U hd
  exact .andI (encode_bound w n pack.andE₂.andE₁)
    ((checker_reflection n (encode w n)).iffMpr (encoded_tuple w n pack))

theorem smith_column_permutation_digit (P C p H A n U i : PTm k)
    (hd : Γ ⊢[PRAAx] le one (width P)) (hi : Γ ⊢[PRAAx] lt i n) :
    Γ ⊢[PRAAx] digit n (smithColumnPermutationCode P C p H A n U) i ≐ smithEmittedColumn P C p H A n U i := by
  have pack := smith_emitted_column_tuple P C p H A n U hd
  exact (encode_decode (smithEmittedColumnWord P C p H A n U) n i pack.andE₂.andE₁ hi).eqTrans
    (smith_emitted_column_word_at P C p H A n U i hi)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithColumnPermutation
