import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Projection.HeckeColengthSourceMinimum

/-! Choose the least-valuation coefficient across the exact square residue matrix. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithMatrixMinimum

open_ipra exports
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.RuntimeWordAppend (divide_unique)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr add_lt_left)
open HeckeColengthCappedValuation (cappedValuation subst_cappedValuation capped_valuation_divisible capped_valuation_lt_of_nonzero)
open HeckeColengthSourceMinimum (minimumValuation minimumValuationPosition minimum_valuation_position_live
  minimum_valuation_le_at subst_minimumValuation subst_minimumValuationPosition)
open HeckeColengthNormalizedColumn (divisibleResidueRow)

set_option autoImplicit false
set_option maxHeartbeats 500000

variable {k : ℕ} {Γ : List (Fm PTm k)}

private def cellsBody : PTm 2 :=
  cell (fstT (var 1)) (quo (var 0) (sndT (var 1))) (rem (var 0) (sndT (var 1)))

/-- The actual residue cells, packed with columns varying fastest. -/
def smithMatrixCells (A n : PTm k) : PTm k :=
  sequence cellsBody (n*n) (pairT A n)

ipra_subst smithMatrixCells [subst_sequence, subst_pairT, PTm.subst_mul]

/-- A live flat address is decoded using its row and column quotient and remainder. -/
theorem smith_matrix_cells_index_at (A n t : PTm k) (ht : Γ ⊢[PRAAx] lt t (n*n)) :
    Γ ⊢[PRAAx] entry (smithMatrixCells A n) t ≐ cell A (quo t n) (rem t n) := by
  refine (sequence_decode cellsBody ht).eqTrans ?_
  simp only [cellsBody, inst2, subst_cell, quo, rem, subst_ap2, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_congr (cell (var 0) (quo (var 1) (var 2)) (rem (var 1) (var 2)) : PTm 3)
    with [fst_pair A n, .eqRefl t, snd_pair A n]

/-- The flattened matrix contains the exact original cell at its usual ordinal. -/
theorem smith_matrix_cells_at (A n i j : PTm k)
    (hn : Γ ⊢[PRAAx] le one n) (hi : Γ ⊢[PRAAx] lt i n) (hj : Γ ⊢[PRAAx] lt j n) :
    Γ ⊢[PRAAx] entry (smithMatrixCells A n) (n*i+j) ≐ cell A i j := by
  let t := n*i+j
  have live : Γ ⊢[PRAAx] lt t (n*n) :=
    lt_of_lt_of_le (lt_congr (.eqRefl t) (mul_succ n i).eqSymm (add_lt_left (n*i) hj))
      (mul_le_mul_left n hi)
  have split := divide_unique n t i j hn (.eqRefl t) hj
  exact (smith_matrix_cells_index_at A n t live).eqTrans
    (entry_congr (entry_congr (.eqRefl A) split.andE₁) split.andE₂)

/-- The valuation of the computed global pivot in the original tensor matrix. -/
def smithMatrixMinimum (p H D A n : PTm k) : PTm k :=
  minimumValuation p H D (smithMatrixCells A n) (n*n)

ipra_subst smithMatrixMinimum [subst_minimumValuation, subst_smithMatrixCells, PTm.subst_mul]

/-- The original row, column and basis index of the minimum all lie
within the original packed matrix, and the chosen coefficient has the
reported minimum. -/
theorem smith_matrix_minimum_position (p H D A n : PTm k)
    (hD : Γ ⊢[PRAAx] le one D) (hn : Γ ⊢[PRAAx] le one n) :
    let t := minimumValuationPosition p H D (smithMatrixCells A n) (n*n)
    let a := quo t D
    let i := quo a n
    let j := rem a n
    let l := rem t D
    Γ ⊢[PRAAx] lt i n ⋏ lt j n ⋏ lt l D ⋏
      smithMatrixMinimum p H D A n ≐ cappedValuation p H (entry (cell A i j) l) := by
  intro t a i j l
  have nonempty : Γ ⊢[PRAAx] le one (n*n) :=
    le_congr (one_mul one) (.eqRefl _) (Common.mul_le_mul hn hn)
  have loc := minimum_valuation_position_live p H D (smithMatrixCells A n) (n*n) hD nonempty
  have row := Division.quo_lt_of_lt_mul (Common.pos_of_one_le hn) loc.andE₁
  have col := rem_lt a n hn
  have select := smith_matrix_cells_index_at A n a loc.andE₁
  have val : Γ ⊢[PRAAx] smithMatrixMinimum p H D A n ≐ cappedValuation p H (entry (cell A i j) l) := by
    change Γ ⊢[PRAAx] cappedValuation p H (entry (entry (smithMatrixCells A n) a) l) ≐ _
    ipra_congr (cappedValuation (var 0) (var 1) (entry (var 2) (var 3)) : PTm 4)
      with [.eqRefl p, .eqRefl H, select, .eqRefl l]
  exact .andI row (.andI col (.andI loc.andE₂ val))

/-- Every actual residue cell is divisible by the prime power
at the globally chosen Smith pivot. -/
theorem smith_matrix_minimum_divides_at (p H D A n i j l : PTm k)
    (hD : Γ ⊢[PRAAx] le one D) (hn : Γ ⊢[PRAAx] le one n)
    (hi : Γ ⊢[PRAAx] lt i n) (hj : Γ ⊢[PRAAx] lt j n) (hl : Γ ⊢[PRAAx] lt l D) :
    Γ ⊢[PRAAx] rem (entry (cell A i j) l) (pw p (smithMatrixMinimum p H D A n)) ≐ zero := by
  let t := n*i+j
  have live : Γ ⊢[PRAAx] lt t (n*n) :=
    lt_of_lt_of_le (lt_congr (.eqRefl t) (mul_succ n i).eqSymm (add_lt_left (n*i) hj))
      (mul_le_mul_left n hi)
  have nonempty : Γ ⊢[PRAAx] le one (n*n) :=
    le_congr (one_mul one) (.eqRefl _) (Common.mul_le_mul hn hn)
  have lower := minimum_valuation_le_at p H D (smithMatrixCells A n) (n*n) t l hD nonempty live hl
  have factor := capped_valuation_divisible p H (entry (entry (smithMatrixCells A n) t) l)
    (smithMatrixMinimum p H D A n) lower
  exact (congrAp2 remF (entry_congr (smith_matrix_cells_at A n i j hn hi hj) (.eqRefl l))
    (.eqRefl (pw p (smithMatrixMinimum p H D A n)))).eqSymm.eqTrans factor

/-- At the actual minimum, read out its common divisor in every live
canonical source cell. -/
theorem smith_matrix_cell_divisible_at_minimum (p H q D A n i j : PTm k)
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

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithMatrixMinimum
