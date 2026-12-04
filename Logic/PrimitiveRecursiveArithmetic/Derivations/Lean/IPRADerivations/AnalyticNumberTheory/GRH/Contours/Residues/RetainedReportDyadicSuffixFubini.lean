import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedReportDyadicTailMass
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedReportDyadicLevel

/-! Reindexing the actual weighted rectangular grid by its dyadic suffixes. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 2000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedReportDyadicSuffixFubini

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BoundedSyntax (ltBit subst_ltBit lt_bit_cases lt_bit_one_iff)
open GaussianCoefficientNameBounds (unit subst_unit)
open RetainedLeftBinWeights (weightNumerator weightDenominator subst_weightNumerator)
open RetainedReportWeightedHead (weightBody weight_body_at)
open RetainedReportTailWeights (tailWeight)
open RetainedReportDyadicTailMass (suffixWeight suffixBody suffix_body_at suffix_mass)
open RetainedReportDyadicLevel (level level_within start_by_bin)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def cell (J H c j : PTm n) : PTm n := weightNumerator J H j*ltBit c (succ j)

ipra_subst cell [subst_weightNumerator,subst_ltBit]

private theorem cell_active (J H c j : PTm n) (h : Γ ⊢[PRAAx] le c j) :
    Γ ⊢[PRAAx] cell J H c j ≐ weightNumerator J H j :=
  (congrMul (.eqRefl _) ((lt_bit_one_iff c (succ j)).iffMpr (Common.lt_succ_of_le h))).eqTrans
    (Common.mul_one_right _)

private theorem cell_inactive (J H c j : PTm n) (h : Γ ⊢[PRAAx] lt j c) :
    Γ ⊢[PRAAx] cell J H c j ≐ zero := by
  have flag : Γ ⊢[PRAAx] ltBit c (succ j) ≐ zero :=
    .orE (lt_bit_cases c (succ j)) Prf.hyp0
      (le_lt_absurd _ (Common.le_of_lt_succ ((lt_bit_one_iff c (succ j)).wk.iffMp Prf.hyp0)) h.wk)
  exact (congrMul (.eqRefl _) flag).eqTrans (mul_zero _)

/-- Coordinates are original bin, dyadic level, and paired `(J,H)`. -/
def grid : PTm 3 :=
  cell (fstT (var 2)) (sndT (var 2)) (unit (var 1)*sndT (var 2)) (var 0)

private theorem grid_at (J H j k : PTm n) :
    Γ ⊢[PRAAx] inst3 grid j k (pairT J H) ≐ cell J H (unit k*H) j := by
  simp only [grid,inst3,subst_cell,subst_unit,subst_fstT,subst_sndT,PTm.subst_mul,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.head_cons,Matrix.tail_cons]
  unfold cell
  refine congrMul ?_ ?_
  · simpa only [weightBody,inst2,subst_weightNumerator,subst_fstT,subst_sndT,
      Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one] using weight_body_at (Γ := Γ) J H j
  · ipra_congr (ltBit (var 0) (var 1) : PTm 2)
      with [congrMul (.eqRefl (unit k)) (snd_pair J H),.eqRefl (succ j)] using [subst_ltBit]

private theorem col_at (J H j k : PTm n) :
    Γ ⊢[PRAAx] inst2 (colB grid) j (pairT k (pairT J H)) ≐ cell J H (unit k*H) j := by
  rw [inst2_colB]
  exact (congrInst3 grid (.eqRefl _) (fst_pair _ _) (snd_pair _ _)).eqTrans (grid_at J H j k)

private theorem row_at (J H j k : PTm n) :
    Γ ⊢[PRAAx] inst2 (rowB grid) k (pairT j (pairT J H)) ≐ cell J H (unit k*H) j := by
  rw [inst2_rowB]
  exact (congrInst3 grid (fst_pair _ _) (.eqRefl _) (snd_pair _ _)).eqTrans (grid_at J H j k)

private theorem col_zero_prefix (J H k N : PTm n) (hN : Γ ⊢[PRAAx] le N (unit k*H)) :
    Γ ⊢[PRAAx] ap2 (sumF (colB grid)) N (pairT k (pairT J H)) ≐ zero := by
  refine sum_zero_of_bounded _ _ N (.allI (.impI ?_))
  rw [shift_pairT,shift_pairT]
  let s (a : PTm n) := Syn.shift a
  let i : PTm (n+1) := var 0
  let Δ := lt i (s N) :: Γ.map Fm.shift
  have high : Δ ⊢[PRAAx] le (s N) (unit (s k)*s H) := by
    simpa only [s,Fm.shift,Syn.shift,subst_le,PTm.subst_mul,subst_unit] using hN.shift.wk
  exact (col_at (s J) (s H) i (s k)).eqTrans
    (cell_inactive (s J) (s H) _ i (lt_of_lt_of_le Prf.hyp0 high))

private theorem col_after_start (J H k r : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF (offB (colB grid))) r (pairT (unit k*H) (pairT k (pairT J H))) ≐
      tailWeight J H (unit k*H) r := by
  refine sum_congr_bounded _ _ _ _ r (.allI (.impI ?_))
  simp only [Syn.shift,subst_pairT,PTm.subst_mul,subst_unit]
  let s (a : PTm n) := Syn.shift a
  let i : PTm (n+1) := var 0
  let c := unit (s k)*s H
  let j := c+i
  exact (inst2_offB_pair _ _ _ _).eqTrans ((col_at (s J) (s H) j (s k)).eqTrans
    ((cell_active (s J) (s H) c j (le_add_right c i)).eqTrans
      (((inst2_offB_pair weightBody i c (pairT (s J) (s H))).eqTrans
        (weight_body_at (s J) (s H) j)).eqSymm)))

/-- Each column is the exact suffix from its dyadic starting bin to the report cutoff. -/
theorem column_eq_suffix (J H k : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF (colB grid)) (succ J) (pairT k (pairT J H)) ≐ suffixWeight J H k := by
  let M := succ J
  let c := unit k*H
  let x := pairT k (pairT J H)
  let r := monus M c
  refine .orE (lt_or_le c M) ?_ ?_
  · have cut := eq_add_of_le (le_of_lt (Prf.hyp0 : lt c M :: Γ ⊢[PRAAx] lt c M))
    refine (congrAp2 (sumF (colB grid)) cut (.eqRefl x)).eqTrans ((sum_split _ c r x).eqTrans ?_)
    exact (congrAdd (col_zero_prefix J H k c (le_refl c)) (col_after_start J H k r)).eqTrans (zero_add _)
  · have endBefore : le M c :: Γ ⊢[PRAAx] le M c := Prf.hyp0
    have empty : le M c :: Γ ⊢[PRAAx] suffixWeight J H k ≐ zero :=
      (congrAp2 (sumF (offB weightBody)) endBefore (.eqRefl _)).eqTrans (sum_zero _ _)
    exact (col_zero_prefix J H k M endBefore).eqTrans empty.eqSymm

/-- Each row covers the number of required suffixes times its original weight. -/
theorem row_covers (J H j : PTm n) (hH : Γ ⊢[PRAAx] le one H) (hj : Γ ⊢[PRAAx] le j J) :
    Γ ⊢[PRAAx] le (level H j*weightNumerator J H j)
      (ap2 (sumF (rowB grid)) (succ J) (pairT j (pairT J H))) := by
  let L := level H j
  let x := pairT j (pairT J H)
  let W := weightNumerator J H j
  have low : Γ ⊢[PRAAx] le (L*W) (ap2 (sumF (rowB grid)) L x) := by
    refine uniform_bound_le_sum (rowB grid) (.allI (.impI ?_))
    rw [shift_pairT,shift_pairT]
    simp only [W,Syn.shift,subst_weightNumerator]
    let s (a : PTm n) := Syn.shift a
    let k : PTm (n+1) := var 0
    let Δ := lt k (s L) :: Γ.map Fm.shift
    have levelCast : s L = level (s H) (s j) := by simp only [s,L,Syn.shift,RetainedReportDyadicLevel.subst_level]
    have atLevel : Δ ⊢[PRAAx] lt k (level (s H) (s j)) := by rw [← levelCast]; exact Prf.hyp0
    have pos := (Order.shift_one_le hH).wk (ψ := lt k (s L))
    exact le_congr (.eqRefl _) ((row_at (s J) (s H) (s j) k).eqTrans
      (cell_active (s J) (s H) _ _ (start_by_bin (s H) (s j) k pos atLevel))).eqSymm (le_refl _)
  have cut := eq_add_of_le (level_within J H j hH hj)
  exact le_trans low (le_congr (.eqRefl _) ((sum_split _ L (monus (succ J) L) x).eqSymm.eqTrans
    (congrAp2 (sumF (rowB grid)) cut.eqSymm (.eqRefl _))) (le_add_right _ _))

/-- Whole grid cost using exactly the report bins and all potentially live dyadic suffixes. -/
theorem grid_paid (J H : PTm n) (hH : Γ ⊢[PRAAx] le (num 5) H) :
    Γ ⊢[PRAAx] le (ap2 (sumF (oB grid)) (succ J) (pairT (succ J) (pairT J H)))
      (num 10*weightDenominator J) := by
  refine le_congr ((fubini grid (succ J) (succ J) (pairT J H)).eqTrans ?_).eqSymm
    (.eqRefl _) (suffix_mass J H (succ J) hH)
  refine sum_congr_bounded _ _ _ _ (succ J) (.allI (.impI ?_))
  simp only [shift_pairT,shift_succ'']
  let s (a : PTm n) := Syn.shift a
  let k : PTm (n+1) := var 0
  exact (pB_at grid k (succ (s J)) (pairT (s J) (s H))).eqTrans
    ((column_eq_suffix (s J) (s H) k).eqTrans (suffix_body_at (s J) (s H) k).eqSymm)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedReportDyadicSuffixFubini
