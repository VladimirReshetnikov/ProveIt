import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColengthSmithRemainder

/-! The exact smaller packed matrix retains the previous common factor,
so its own computed minimum cannot decrease. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithNextMinimum

open_ipra exports
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.RuntimePermutationDeletion (slot slot_bound)
open LeanProofs.IPRA.Foundations.RuntimeWordAppend (power_positive)
open LeanProofs.IPRA.Foundations.SequenceComposition (add_lt_left)
open HeckeColengthCappedValuation (cappedValuation capped_valuation_le capped_valuation_next_fails)
open HeckeColengthNormalizedColumn (divisibleResidueRow subst_divisibleResidueRow divisible_residue_row_at
  divisibleSourceColumn)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPrimePrecision (rem_of_multiple_precision)
open HeckeColengthResidueOrderedMinor (orderedResidueMinor)
open HeckeColengthSmithClearing (smithCrossClear)
open HeckeColengthSmithMatrixMinimum (smithMatrixCells smithMatrixMinimum subst_smithMatrixMinimum
  smith_matrix_cells_at smith_matrix_minimum_position smith_matrix_minimum_divides_at)
open HeckeColengthSmithRemainder (smith_ordered_remainder_divisible)
open HeckeColengthSourceMinimum (minimumValuationPosition)

set_option autoImplicit false
set_option maxHeartbeats 720000

variable {k : ℕ} {Γ : List (Fm PTm k)}

private theorem divisibility_lowers_valuation_bound (p H x e : PTm k)
    (hp : Γ ⊢[PRAAx] le one p) (cap : Γ ⊢[PRAAx] le e H)
    (divides : Γ ⊢[PRAAx] rem x (pw p e) ≐ zero) :
    Γ ⊢[PRAAx] le e (cappedValuation p H x) := by
  let v := cappedValuation p H x
  refine .orE (lt_or_le v e) ?_ Prf.hyp0
  let Δ := lt v e :: Γ
  have lower : Δ ⊢[PRAAx] le (succ v) e := Prf.hyp0
  have nextFails := capped_valuation_next_fails p H x (lt_of_lt_of_le (Prf.hyp0 : Δ ⊢[PRAAx] lt v e) cap.wk)
  let b := pw p (succ v)
  let t := pw p (monus e (succ v))
  have precise : Δ ⊢[PRAAx] pw p e ≐ b*t :=
    (congrAp2 powF (eq_add_of_le lower) (.eqRefl p)).eqTrans (pw_add _ _ _)
  have reduce := rem_of_multiple_precision (pw p e) b t x (power_positive p e hp.wk)
    (power_positive p (succ v) hp.wk) precise
  have nextDivides : Δ ⊢[PRAAx] rem x b ≐ zero :=
    reduce.eqSymm.eqTrans ((congrAp2 remF divides.wk (.eqRefl b)).eqTrans (rem_zero b))
  exact .botE _ (nextFails.impE nextDivides)

/-- At the actual minimum, read out its common divisor in every live
canonical source cell. -/
theorem smith_matrix_minimum_divisible_cell (p H q D A n i j : PTm k)
    (hD : Γ ⊢[PRAAx] le one D) (hn : Γ ⊢[PRAAx] le one n)
    (hi : Γ ⊢[PRAAx] lt i n) (hj : Γ ⊢[PRAAx] lt j n)
    (reduced : Γ ⊢[PRAAx] divisibleResidueRow q D one (cell A i j)) :
    Γ ⊢[PRAAx] divisibleResidueRow q D (pw p (smithMatrixMinimum p H D A n)) (cell A i j) := by
  refine .allI (.impI ?_)
  let Δ := lt (var 0) (Syn.shift D) :: Γ.map Fm.shift
  let l : PTm (k+1) := var 0
  let p' := Syn.shift p
  let H' := Syn.shift H
  let D' := Syn.shift D
  let A' := Syn.shift A
  let n' := Syn.shift n
  let i' := Syn.shift i
  let j' := Syn.shift j
  have live : Δ ⊢[PRAAx] lt l D' := Prf.hyp0
  have divides := smith_matrix_minimum_divides_at p' H' D' A' n' i' j' l
    (Order.shift_one_le hD).wk (Order.shift_one_le hn).wk (Order.shift_lt hi).wk (Order.shift_lt hj).wk live
  have small := (reduced.allOpen.wk.impE live).andE₁
  simpa only [Δ, l, p', H', D', A', n', i', j', Syn.shift, pw, rem, subst_ap2,
    subst_smithMatrixMinimum, subst_cell, subst_entry] using Prf.andI small divides

/-- Read a canonical cell from the certificate on the full flattened matrix. -/
theorem reduced_matrix_cell (Q d A n i j : PTm k)
    (hn : Γ ⊢[PRAAx] le one n) (hi : Γ ⊢[PRAAx] lt i n) (hj : Γ ⊢[PRAAx] lt j n)
    (reduced : Γ ⊢[PRAAx] divisibleSourceColumn Q d one (smithMatrixCells A n) (n*n)) :
    Γ ⊢[PRAAx] divisibleResidueRow Q d one (cell A i j) := by
  let t := n*i+j
  let Z := smithMatrixCells A n
  have live : Γ ⊢[PRAAx] lt t (n*n) :=
    lt_of_lt_of_le (lt_congr (.eqRefl t) (mul_succ n i).eqSymm (add_lt_left (n*i) hj))
      (mul_le_mul_left n hi)
  have test : Γ ⊢[PRAAx] lt t (n*n) ⟶ divisibleResidueRow Q d one (entry Z t) := by
    ipra_simpa_inst [divisibleSourceColumn, Fm.subst_imp, subst_lt, subst_entry, subst_divisibleResidueRow] using
      Prf.allE t reduced
  exact HeckeColengthSmithRemainder.divisible_row_congr Q d one
    (smith_matrix_cells_at A n i j hn hi hj) (test.impE live)

/-- Every surviving matrix cell is a canonical multiple of the previous
computed pivot power. The source reduction guard is on its literal
flattened cell table. -/
theorem smith_next_matrix_divisible_at (P C p H A m i j : PTm k)
    (hp : Γ ⊢[PRAAx] le one p) (hd : Γ ⊢[PRAAx] le one (width P))
    (precision : Γ ⊢[PRAAx] modulus P ≐ pw p H)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    let n := succ m
    let Q := modulus P
    let d := width P
    let Z := smithMatrixCells A n
    let e := smithMatrixMinimum p H d A n
    let s := minimumValuationPosition p H d Z (n*n)
    let a := quo s d
    let r := quo a n
    let c := rem a n
    let B := smithCrossClear P C A r c n
    let R := orderedResidueMinor B m r c
    (Γ ⊢[PRAAx] divisibleSourceColumn Q d one Z (n*n)) →
    (Γ ⊢[PRAAx] divisibleResidueRow Q d (pw p e) (cell R i j)) := by
  intro n Q d Z e s a r c B R reduced
  have hn : Γ ⊢[PRAAx] le one n := Order.succ_le_succ (zero_le m)
  have loc := smith_matrix_minimum_position p H d A n hd hn
  have hr := loc.andE₁
  have hc := loc.andE₂.andE₁
  have cap : Γ ⊢[PRAAx] le e H :=
    le_congr loc.andE₂.andE₂.andE₂.eqSymm (.eqRefl H) (capped_valuation_le p H _)
  have hQ := le_congr (.eqRefl one) precision.eqSymm (power_positive p H hp)
  have multiple : Γ ⊢[PRAAx] Q ≐ pw p e*pw p (monus H e) :=
    precision.eqTrans ((congrAp2 powF (eq_add_of_le cap) (.eqRefl p)).eqTrans (pw_add _ _ _))
  have factor (u v : PTm k) (hu : Γ ⊢[PRAAx] lt u n) (hv : Γ ⊢[PRAAx] lt v n) :
      Γ ⊢[PRAAx] divisibleResidueRow Q d (pw p e) (cell A u v) :=
    smith_matrix_minimum_divisible_cell p H Q d A n u v hd hn hu hv
      (reduced_matrix_cell Q d A n u v hn hu hv reduced)
  have row := slot_bound m r i hi
  have col := slot_bound m c j hj
  exact smith_ordered_remainder_divisible P C A r c m i j _ _ hQ (power_positive p e hp) multiple hr hc hi hj
    (factor _ _ row col) (factor _ _ hr col) (factor _ _ row hc) (factor _ _ hr hc)

/-- On the actual ordered residual matrix, the next computed minimum
valuation is at least the preceding pivot's valuation. -/
theorem smith_next_matrix_minimum_ge (P C p H A m : PTm k)
    (hp : Γ ⊢[PRAAx] le one p) (hd : Γ ⊢[PRAAx] le one (width P))
    (precision : Γ ⊢[PRAAx] modulus P ≐ pw p H) (hm : Γ ⊢[PRAAx] le one m) :
    let n := succ m
    let Q := modulus P
    let d := width P
    let Z := smithMatrixCells A n
    let e := smithMatrixMinimum p H d A n
    let s := minimumValuationPosition p H d Z (n*n)
    let a := quo s d
    let r := quo a n
    let c := rem a n
    let B := smithCrossClear P C A r c n
    let R := orderedResidueMinor B m r c
    (Γ ⊢[PRAAx] divisibleSourceColumn Q d one Z (n*n)) →
    (Γ ⊢[PRAAx] le e (smithMatrixMinimum p H d R m)) := by
  intro n Q d Z e s a r c B R reduced
  have hn : Γ ⊢[PRAAx] le one n := Order.succ_le_succ (zero_le m)
  have loc := smith_matrix_minimum_position p H d A n hd hn
  have cap : Γ ⊢[PRAAx] le e H :=
    le_congr loc.andE₂.andE₂.andE₂.eqSymm (.eqRefl H) (capped_valuation_le p H _)
  let t := minimumValuationPosition p H d (smithMatrixCells R m) (m*m)
  let u := quo t d
  let i := quo u m
  let j := rem u m
  let l := rem t d
  have next := smith_matrix_minimum_position p H d R m hd hm
  have divisor := smith_next_matrix_divisible_at P C p H A m i j hp hd precision next.andE₁ next.andE₂.andE₁ reduced
  have digit := divisible_residue_row_at Q d (pw p e) (cell R i j) l divisor next.andE₂.andE₂.andE₁
  exact le_congr (.eqRefl e) next.andE₂.andE₂.andE₂.eqSymm
    (divisibility_lowers_valuation_bound p H (entry (cell R i j) l) e hp cap digit.andE₂)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithNextMinimum
