import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Elimination.HeckeColengthSmithGuards
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.LocalArithmetic.HeckeColengthMonicUnitDigits

/-! A product paying the original determinant budget is nonzero at the
same precision, which rules out a capped pivot in its current matrix. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithPaidPivot

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open PacketLanguage (primeCode)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminant (wordCode)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (count subst_count digit digit_bound)
open LeanProofs.IPRA.Foundations.RuntimeWordAppend (power_positive remainder_small)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthIrreducibleSearch (firstMonicIrreducibleWord)
open HeckeColengthMonicTensor (monicProductWord)
open HeckeColengthMonicUnitDigits (monic_raw_unit_digit_at)
open HeckeColengthMonicWordLift (prescribedMonicWord lift_monic_word_lt)
open HeckeColengthNormalizedColumn (divisibleSourceColumn subst_divisibleSourceColumn)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable)
open HeckeColengthPivotMatrix (unitVector)
open HeckeColengthRawPivotUnitReading (raw_packet_tensor_unit_fields)
open HeckeColengthResidueAlgebra (productVector)
open HeckeColengthResidueDeterminant (residueDeterminant subst_residueDeterminant
  residue_determinant_as_signed_sum_at productTerm product_term_zero_at signedResidueTerm)
open HeckeColengthResidueSums (scalarVector scalar_vector_at)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor)
open HeckeColengthResidueZeroFold (product_vector_zero)
open HeckeColengthSmithGuards (smith_matrix_zero_at_cap)
open HeckeColengthSmithMatrixMinimum (smithMatrixCells subst_smithMatrixCells smithMatrixMinimum subst_smithMatrixMinimum)
open TerminalJetResidueProducts (zeroCoordinates zero_coordinates_at zero_coordinates_congr)

set_option autoImplicit false
set_option maxHeartbeats 860000

variable {k : ℕ} {Γ : List (Fm PTm k)}

private theorem smith_capped_cell_zero (p H A n d i j : PTm k)
    (hp : Γ ⊢[PRAAx] le one p) (hd : Γ ⊢[PRAAx] le one d) (hn : Γ ⊢[PRAAx] le one n)
    (hi : Γ ⊢[PRAAx] lt i n) (hj : Γ ⊢[PRAAx] lt j n)
    (reduced : Γ ⊢[PRAAx] divisibleSourceColumn (pw p H) d one (smithMatrixCells A n) (n*n))
    (cap : Γ ⊢[PRAAx] le H (smithMatrixMinimum p H d A n)) :
    Γ ⊢[PRAAx] zeroCoordinates (cell A i j) d := by
  refine .allI (.impI ?_)
  let l : PTm (k+1) := var 0
  let Δ := lt l (Syn.shift d) :: Γ.map Fm.shift
  let p' := Syn.shift p
  let H' := Syn.shift H
  let A' := Syn.shift A
  let n' := Syn.shift n
  let d' := Syn.shift d
  let i' := Syn.shift i
  let j' := Syn.shift j
  have canon : Δ ⊢[PRAAx] divisibleSourceColumn (pw p' H') d' one (smithMatrixCells A' n') (n'*n') := by
    simpa only [p', H', A', n', d', Fm.shift, Syn.shift, pw, subst_ap2, subst_smithMatrixCells,
      subst_divisibleSourceColumn, PTm.subst_mul, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] using reduced.shift.wk
  have saturated : Δ ⊢[PRAAx] le H' (smithMatrixMinimum p' H' d' A' n') := by
    simpa only [H', p', d', A', n', Syn.shift, subst_smithMatrixMinimum] using (Order.shift_le cap).wk
  have digit := smith_matrix_zero_at_cap p' H' A' n' d' i' j' l (Order.shift_one_le hp).wk
    (Order.shift_one_le hd).wk (Order.shift_one_le hn).wk (Order.shift_lt hi).wk (Order.shift_lt hj).wk
    (Prf.hyp0 : Δ ⊢[PRAAx] lt l d') canon saturated
  simpa only [Δ, A', i', j', l, Syn.shift, subst_cell, subst_entry, ConciseIPRA.PTm.subst_zero] using digit

private theorem smith_capped_det_digit_zero (p H T U A n d l : PTm k)
    (hp : Γ ⊢[PRAAx] le one p) (hd : Γ ⊢[PRAAx] le one d) (hn : Γ ⊢[PRAAx] le one n)
    (hl : Γ ⊢[PRAAx] lt l d)
    (reduced : Γ ⊢[PRAAx] divisibleSourceColumn (pw p H) d one (smithMatrixCells A n) (n*n))
    (cap : Γ ⊢[PRAAx] le H (smithMatrixMinimum p H d A n)) :
    Γ ⊢[PRAAx] entry (residueDeterminant (pw p H) T d U A n) l ≐ zero := by
  let f : PTm 2 := zero
  have allZero : Γ ⊢[PRAAx] ap2 (sumF f) (count n) zero ≐ zero :=
    sum_zero_of_bounded f zero (count n) (.allI (.impI (by
      simpa only [f, inst2, ConciseIPRA.PTm.subst_zero] using (Prf.eqRefl (zero : PTm (k+1))))))
  refine (residue_determinant_as_signed_sum_at f (pw p H) T d U A n l zero hl (.allI (.impI ?_))).eqTrans
    ((congrAp2 remF allZero (.eqRefl _)).eqTrans (rem_zero _))
  let s : PTm (k+1) := var 0
  let Δ := lt s (Syn.shift (count n)) :: Γ.map Fm.shift
  let p' := Syn.shift p
  let H' := Syn.shift H
  let T' := Syn.shift T
  let U' := Syn.shift U
  let A' := Syn.shift A
  let n' := Syn.shift n
  let d' := Syn.shift d
  let l' := Syn.shift l
  let q' := pw p' H'
  have canon : Δ ⊢[PRAAx] divisibleSourceColumn q' d' one (smithMatrixCells A' n') (n'*n') := by
    simpa only [q', p', H', A', n', d', Fm.shift, Syn.shift, pw, subst_ap2, subst_smithMatrixCells,
      subst_divisibleSourceColumn, PTm.subst_mul, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] using reduced.shift.wk
  have saturated : Δ ⊢[PRAAx] le H' (smithMatrixMinimum p' H' d' A' n') := by
    simpa only [H', p', d', A', n', Syn.shift, subst_smithMatrixMinimum] using (Order.shift_le cap).wk
  have firstCol : Δ ⊢[PRAAx] lt zero n' := (Order.shift_one_le hn).wk
  have row := digit_bound n' (wordCode n' s) zero firstCol
  have chosen := smith_capped_cell_zero p' H' A' n' d' (digit n' (wordCode n' s) zero) zero
    (Order.shift_one_le hp).wk (Order.shift_one_le hd).wk (Order.shift_one_le hn).wk row firstCol canon saturated
  have vanished := product_term_zero_at q' T' d' U' A' n' s zero firstCol chosen
  have value := zero_coordinates_at (productTerm q' T' d' U' A' n' s) d' l' vanished (Order.shift_lt hl).wk
  have signed : Δ ⊢[PRAAx] signedResidueTerm q' T' d' U' A' n' s l' ≐ zero :=
    mul_eq_zero_of_right value
  simpa only [Δ, s, f, q', p', H', T', d', U', A', n', l', Syn.shift, pw, subst_ap2,
    inst2, ConciseIPRA.PTm.subst_zero] using signed.eqSymm

/-- At full capped valuation a positive-width packed source matrix has
zero determinant in the very same residue algebra. -/
theorem smith_capped_det_zero (p H T U A n d : PTm k)
    (hp : Γ ⊢[PRAAx] le one p) (hd : Γ ⊢[PRAAx] le one d) (hn : Γ ⊢[PRAAx] le one n)
    (reduced : Γ ⊢[PRAAx] divisibleSourceColumn (pw p H) d one (smithMatrixCells A n) (n*n))
    (cap : Γ ⊢[PRAAx] le H (smithMatrixMinimum p H d A n)) :
    Γ ⊢[PRAAx] zeroCoordinates (residueDeterminant (pw p H) T d U A n) d := by
  refine .allI (.impI ?_)
  let l : PTm (k+1) := var 0
  let Δ := lt l (Syn.shift d) :: Γ.map Fm.shift
  let p' := Syn.shift p
  let H' := Syn.shift H
  let T' := Syn.shift T
  let U' := Syn.shift U
  let A' := Syn.shift A
  let n' := Syn.shift n
  let d' := Syn.shift d
  have canon : Δ ⊢[PRAAx] divisibleSourceColumn (pw p' H') d' one (smithMatrixCells A' n') (n'*n') := by
    simpa only [p', H', A', n', d', Fm.shift, Syn.shift, pw, subst_ap2, subst_smithMatrixCells,
      subst_divisibleSourceColumn, PTm.subst_mul, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] using reduced.shift.wk
  have saturated : Δ ⊢[PRAAx] le H' (smithMatrixMinimum p' H' d' A' n') := by
    simpa only [H', p', d', A', n', Syn.shift, subst_smithMatrixMinimum] using (Order.shift_le cap).wk
  have digit := smith_capped_det_digit_zero p' H' T' U' A' n' d' l (Order.shift_one_le hp).wk
    (Order.shift_one_le hd).wk (Order.shift_one_le hn).wk (Prf.hyp0 : Δ ⊢[PRAAx] lt l d') canon saturated
  simpa only [Δ, p', H', T', U', A', n', d', l, Syn.shift, pw, subst_ap2, subst_residueDeterminant,
    subst_entry, ConciseIPRA.PTm.subst_zero] using digit

/-- The original paid budget at precision `p^(H+1)` has zeroth
coordinate exactly `p^H` in the generated monic basis. -/
theorem monic_paid_budget_coordinate (p D S H : PTm k)
    (hpc : Γ ⊢[PRAAx] le one (ap1 primeCode p)) (hD : Γ ⊢[PRAAx] le one D) :
    let q := pw p (succ H)
    let F := prescribedMonicWord p (succ H) D
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    let Q := modulus P
    let d := width P
    Γ ⊢[PRAAx] entry (scalarVector Q d (pw p H) (unitVector P)) zero ≐ pw p H := by
  intro q F C P Q d
  have hp := (prime_of_test hpc).andE₁
  have pPos := le_trans le_one_two hp
  have hq : Γ ⊢[PRAAx] le two q := le_trans hp (le_base_pw (Order.lt_succ_of_le (zero_le H)))
  have fit := lift_monic_word_lt p q D (firstMonicIrreducibleWord p D) (le_trans le_one_two hq)
  have fields := raw_packet_tensor_unit_fields (Γ := Γ) q D C S
  have dPos : Γ ⊢[PRAAx] le one d := le_congr (.eqRefl one) fields.andE₂.andE₁.eqSymm hD
  have live : Γ ⊢[PRAAx] lt zero d := dPos
  have aPos := power_positive p H pPos
  have rightOne : Γ ⊢[PRAAx] pw p H*one ≐ pw p H := by ipra_ring
  have greater : Γ ⊢[PRAAx] lt (pw p H) q :=
    lt_congr rightOne (pw_succ p H).eqSymm (Order.mul_lt_mul_left aPos hp)
  have reduce := remainder_small Q (pw p H) (le_congr (.eqRefl one) fields.andE₁.eqSymm (le_trans le_one_two hq))
    (lt_congr (.eqRefl _) fields.andE₁.eqSymm greater)
  have unit := (monic_raw_unit_digit_at q D F S zero hq hD fit live).eqTrans (eqb_of_eq (.eqRefl zero))
  exact (scalar_vector_at Q d (pw p H) (unitVector P) zero live).eqTrans
    ((congrAp2 remF ((congrMul (.eqRefl (pw p H)) unit).eqTrans rightOne) (.eqRefl Q)).eqTrans reduce)

/-- If the literal running determinant can pay the original budget
through a residue multiplier, the current computed minimum is strict. -/
theorem monic_paid_smith_pivot_strict (p D S H A n U V W : PTm k)
    (hpc : Γ ⊢[PRAAx] le one (ap1 primeCode p)) (hD : Γ ⊢[PRAAx] le one D)
    (hn : Γ ⊢[PRAAx] le one n) :
    let q := pw p (succ H)
    let F := prescribedMonicWord p (succ H) D
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    let Q := modulus P
    let d := width P
    let T := productTable P C
    let Fdet := residueDeterminant Q T d U A n
    (Γ ⊢[PRAAx] divisibleSourceColumn Q d one (smithMatrixCells A n) (n*n)) →
    (Γ ⊢[PRAAx] productVector Q T d (productVector Q T d V Fdet) W ≐ scalarVector Q d (pw p H) (unitVector P)) →
    (Γ ⊢[PRAAx] lt (smithMatrixMinimum p (succ H) d A n) (succ H)) := by
  intro q F C P Q d T Fdet reduced paid
  have hp := le_trans le_one_two (prime_of_test hpc).andE₁
  have fields := raw_packet_tensor_unit_fields (Γ := Γ) q D C S
  have dPos : Γ ⊢[PRAAx] le one d := le_congr (.eqRefl one) fields.andE₂.andE₁.eqSymm hD
  let z := smithMatrixMinimum p (succ H) d A n
  refine .orE (lt_or_le z (succ H)) Prf.hyp0 ?_
  let Δ := le (succ H) z :: Γ
  have positive := power_positive p H hp
  have live : Δ ⊢[PRAAx] lt zero d := dPos.wk
  let Vdet := productVector Q T d V Fdet
  let paidVector := productVector Q T d Vdet W
  have reducedQ : Δ ⊢[PRAAx] divisibleSourceColumn q d one (smithMatrixCells A n) (n*n) := by
    let G : Fm PTm 4 := divisibleSourceColumn (var 0) (var 1) one (var 2) (var 3)
    have before : Δ ⊢[PRAAx] G.subst ![Q,d,smithMatrixCells A n,n*n] := by
      simpa only [G, subst_divisibleSourceColumn, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
        ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] using reduced.wk
    have transport := Prf.eqSubst G ![Q,d,smithMatrixCells A n,n*n] ![q,d,smithMatrixCells A n,n*n]
      (fun i ↦ by fin_cases i <;> first | exact fields.andE₁.wk | exact .eqRefl _) before
    simpa only [G, subst_divisibleSourceColumn, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] using transport
  have raw := smith_capped_det_zero p (succ H) T U A n d hp.wk dPos.wk hn.wk reducedQ
    (Prf.hyp0 : Δ ⊢[PRAAx] le (succ H) z)
  have detEq : Δ ⊢[PRAAx] residueDeterminant q T d U A n ≐ Fdet := by
    ipra_congr (residueDeterminant (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
      with [fields.andE₁.eqSymm.wk, .eqRefl T, .eqRefl d, .eqRefl U, .eqRefl A, .eqRefl n]
  have detZero := zero_coordinates_congr d detEq raw
  have leftZero := product_vector_zero Q T d V Fdet (.orI₂ detZero)
  have paidZero := product_vector_zero Q T d Vdet W (.orI₁ leftZero)
  have atZero := zero_coordinates_at paidVector d zero paidZero live
  have paidValue : Δ ⊢[PRAAx] entry paidVector zero ≐ pw p H :=
    (entry_congr paid.wk (.eqRefl zero)).eqTrans (monic_paid_budget_coordinate p D S H hpc.wk hD.wk)
  have impossible := paidValue.eqSymm.eqTrans atZero
  exact .botE _ ((Common.ne_of_lt (show Δ ⊢[PRAAx] lt zero (pw p H) from positive.wk)).impE impossible.eqSymm)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithPaidPivot
