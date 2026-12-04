import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Counting.CountedDiskBlaschkeCircularMean
import IPRADerivations.Analysis.Polynomials.Elimination.Bivariate.Gaussian.GaussianBivariatePowerExpansion
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.GaussianRationalFubini

/-! # Power moments of the actual finite circular mean -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskCircularPowerExpansion

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianRationalHorner (qmul ofGaussian)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalReciprocal (power subst_power)
open GaussianRationalFubini
  (row column rowBody columnBody rowFirst columnFirst rowSumBody columnSumBody
    row_entry column_entry row_sum_at column_sum_at)
open GaussianRationalFiniteSum
  (sum multiplyBody multiply_body_at sum_multiply)
open GaussianRationalPowerExpansion (termBody term_body_at)
open GaussianOffDominantTerms (term subst_term term_congr)
open GaussianBalancedRadiusSyntax (coefficient subst_coefficient)
open GaussianBivariatePowerExpansion (powerSum evaluate_power_sum)
open CountedDiskBlaschkeCircularMean (circularMean evaluationBody evaluation_at)
open ComplexLogarithmRemainder (oneCode)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def gridData (C d S : PTm n) : PTm n := pairT C (pairT d S)

ipra_subst gridData

def gridBody : PTm 3 :=
  term (fstT (var 2)) (fstT (sndT (var 2))) (entry (sndT (sndT (var 2))) (var 0)) (var 1)

private theorem grid_at (C d S i j : PTm n) : Γ ⊢[PRAAx]
    inst3 gridBody i j (gridData C d S) ≐ term C d (entry S i) j := by
  simp only [gridBody, inst3, subst_term, subst_entry, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  have tail := snd_pair (Γ := Γ) C (pairT d S)
  exact term_congr (fst_pair _ _) tail.fstE
    (LeanProofs.IPRA.Foundations.SequenceComposition.entry_congr tail.sndE (.eqRefl i)) (.eqRefl j)

private theorem row_power_sum (C d S i : PTm n) : Γ ⊢[PRAAx]
    row gridBody i (succ d) (gridData C d S) ≐ powerSum C d (entry S i) := by
  refine GaussianRationalFiniteSum.sum_congr_bounded (rowBody gridBody) termBody
    (succ d) (pairT i (gridData C d S)) (GaussianRationalPowerExpansion.data C d (entry S i)) ?_
  refine .allI (.impI ?_)
  simpa only [Syn.shift, subst_pairT, subst_gridData, subst_entry,
    GaussianRationalPowerExpansion.subst_data] using
    ((row_entry (a := gridBody) (Syn.shift i) (var 0) (gridData (Syn.shift C) (Syn.shift d) (Syn.shift S))).eqTrans
      ((grid_at (Syn.shift C) (Syn.shift d) (Syn.shift S) (Syn.shift i) (var 0)).eqTrans
        (term_body_at (Syn.shift C) (Syn.shift d) (entry (Syn.shift S) (Syn.shift i)) (var 0)).eqSymm))

def momentBody : PTm 2 := power (entry (fstT (var 1)) (var 0)) (sndT (var 1))
def momentSum (S m j : PTm n) := sum momentBody m (pairT S j)

ipra_subst momentSum

theorem moment_at (S i j : PTm n) : Γ ⊢[PRAAx]
    inst2 momentBody i (pairT S j) ≐ power (entry S i) j := by
  simp only [momentBody, inst2, subst_power, subst_entry, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_congr (power (entry (var 0) (var 1)) (var 2) : PTm 3)
    with [fst_pair S j, .eqRefl i, snd_pair S j]

private theorem column_weighted_moment (C d S m j : PTm n) : Γ ⊢[PRAAx]
    column gridBody j m (gridData C d S) ≐ qmul (coefficient C d j) (momentSum S m j) := by
  have read : Γ ⊢[PRAAx] column gridBody j m (gridData C d S) ≐
      sum (multiplyBody momentBody) m (pairT (coefficient C d j) (pairT S j)) := by
    refine GaussianRationalFiniteSum.sum_congr_bounded (columnBody gridBody) (multiplyBody momentBody)
      m (pairT j (gridData C d S)) (pairT (coefficient C d j) (pairT S j)) ?_
    refine .allI (.impI ?_)
    let Δ := lt (var 0) (Syn.shift m) :: Γ.map Fm.shift
    let p := coefficient (Syn.shift C) (Syn.shift d) (Syn.shift j)
    have lhs : Δ ⊢[PRAAx] inst2 (columnBody gridBody) (var 0)
        (pairT (Syn.shift j) (gridData (Syn.shift C) (Syn.shift d) (Syn.shift S))) ≐
        qmul p (power (entry (Syn.shift S) (var 0)) (Syn.shift j)) :=
      (column_entry gridBody (var 0) (Syn.shift j) _).eqTrans
        (grid_at (Syn.shift C) (Syn.shift d) (Syn.shift S) (var 0) (Syn.shift j))
    have rhs : Δ ⊢[PRAAx] inst2 (multiplyBody momentBody) (var 0)
        (pairT p (pairT (Syn.shift S) (Syn.shift j))) ≐
        qmul p (power (entry (Syn.shift S) (var 0)) (Syn.shift j)) :=
      (multiply_body_at momentBody p (var 0) _).eqTrans
        (qmul_congr (.eqRefl _) (moment_at (Syn.shift S) (var 0) (Syn.shift j)))
    simpa only [Δ, p, Syn.shift, subst_pairT, subst_gridData, subst_coefficient] using lhs.eqTrans rhs.eqSymm
  exact read.eqTrans (sum_multiply _ _ _ _)

def weightedBody : PTm 2 :=
  qmul (coefficient (fstT (var 1)) (fstT (sndT (var 1))) (var 0))
    (momentSum (fstT (sndT (sndT (var 1)))) (sndT (sndT (sndT (var 1)))) (var 0))

def weightedData (C d S m : PTm n) := pairT C (pairT d (pairT S m))

ipra_subst weightedData

theorem weighted_at (C d S m j : PTm n) : Γ ⊢[PRAAx]
    inst2 weightedBody j (weightedData C d S m) ≐ qmul (coefficient C d j) (momentSum S m j) := by
  simp only [weightedBody, weightedData, inst2, GaussianRationalHorner.subst_qmul, subst_coefficient, subst_momentSum,
    subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  have dSm := snd_pair (Γ := Γ) C (pairT d (pairT S m))
  have Sm := dSm.sndE
  ipra_congr (qmul (coefficient (var 0) (var 1) (var 4)) (momentSum (var 2) (var 3) (var 4)) : PTm 5)
    with [fst_pair _ _, dSm.fstE, Sm.fstE, Sm.sndE, .eqRefl j]

/-- Interchange the original point evaluations with the finite degree sum.
The coefficient at each original degree multiplies that degree's exact sample moment. -/
theorem mean_by_degree (C d S m : PTm n) (hlen : Γ ⊢[PRAAx] length C ≐ succ d) :
    Γ ⊢[PRAAx] circularMean C S m ≐
      qmul (ofGaussian oneCode m) (sum weightedBody (succ d) (weightedData C d S m)) := by
  have start : Γ ⊢[PRAAx] sum evaluationBody m (pairT C S) ≐
      rowFirst gridBody m (succ d) (gridData C d S) := by
    refine GaussianRationalFiniteSum.sum_congr_bounded evaluationBody (rowSumBody gridBody)
      m (pairT C S) (pairT (succ d) (gridData C d S)) ?_
    refine .allI (.impI ?_)
    let Δ := lt (var 0) (Syn.shift m) :: Γ.map Fm.shift
    have size : Δ ⊢[PRAAx] length (Syn.shift C) ≐ succ (Syn.shift d) := by
      simpa only [Syn.shift, subst_length, ConciseIPRA.PTm.subst_succ] using (Order.shift_eq hlen).wk
    have lhs := (evaluation_at (Γ := Δ) (Syn.shift C) (Syn.shift S) (var 0)).eqTrans
      (evaluate_power_sum _ _ _ size)
    have rhs := (row_sum_at (Γ := Δ) gridBody (var 0) (succ (Syn.shift d)) _).eqTrans
      (row_power_sum (Syn.shift C) (Syn.shift d) (Syn.shift S) (var 0))
    simpa only [Δ, Syn.shift, subst_pairT, subst_gridData, ConciseIPRA.PTm.subst_succ] using lhs.eqTrans rhs.eqSymm
  have finish : Γ ⊢[PRAAx] columnFirst gridBody m (succ d) (gridData C d S) ≐
      sum weightedBody (succ d) (weightedData C d S m) := by
    refine GaussianRationalFiniteSum.sum_congr_bounded (columnSumBody gridBody) weightedBody
      (succ d) (pairT m (gridData C d S)) (weightedData C d S m) ?_
    refine .allI (.impI ?_)
    let Δ := lt (var 0) (Syn.shift (succ d)) :: Γ.map Fm.shift
    have lhs := (column_sum_at (Γ := Δ) gridBody (var 0) (Syn.shift m) _).eqTrans
      (column_weighted_moment (Syn.shift C) (Syn.shift d) (Syn.shift S) (Syn.shift m) (var 0))
    have rhs := weighted_at (Γ := Δ) (Syn.shift C) (Syn.shift d) (Syn.shift S) (Syn.shift m) (var 0)
    simpa only [Δ, Syn.shift, subst_pairT, subst_gridData, subst_weightedData] using lhs.eqTrans rhs.eqSymm
  exact qmul_congr (.eqRefl _) (start.eqTrans ((GaussianRationalFubini.fubini gridBody m (succ d) (gridData C d S)).eqTrans finish))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskCircularPowerExpansion
