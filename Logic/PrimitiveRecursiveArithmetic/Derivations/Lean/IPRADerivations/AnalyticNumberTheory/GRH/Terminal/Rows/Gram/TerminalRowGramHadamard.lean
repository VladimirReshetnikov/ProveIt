import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Rows.Gram.TerminalRowGramHadamardStep
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Rows.Gram.TerminalRowGramHadamardSchedule

/-!
# Uniform Hadamard bound for the actual weighted Gram determinant

The finite forward schedule computes the cleared residual tables and their
column caps. A quantifier-free induction from the empty table now bounds each
determinant on that same schedule, ending at the original table and cap.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowGramHadamard

open_ipra exports
open LeanProofs.IPRA.Analysis
open TerminalRowGramDiagonal (diagonalValue)
open TerminalRowGramPivotDeterminant (residualColumns subst_residualColumns)
open TerminalRowGramPivotOrder (determinantValue subst_determinantValue)
open TerminalRowGramHadamardStep (empty_gram_bound weighted_gram_hadamard_step)
open TerminalRowGramHadamardSchedule (stageTable subst_stageTable stageCap subst_stageCap
  stage_table_zero stage_cap_zero stage_table_succ stage_cap_succ stage_width_succ
  columnCaps subst_columnCaps stage_caps_forward column_caps_at)
open RationalArithmetic (multiply)
open RationalScalarPowerGaussianEmbedding (power subst_power)
open RationalArgmin (rationalLE subst_rationalLE rationalLE_congr)

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem stage_table_index_congr (w : PTm 2) (A b N x L : PTm n) {i j : PTm n}
    (h : Γ ⊢[PRAAx] i ≐ j) :
    Γ ⊢[PRAAx] stageTable w A b N x L i ≐ stageTable w A b N x L j := by
  ipra_congr (stageTable w (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
    with [.eqRefl A, .eqRefl b, .eqRefl N, .eqRefl x, .eqRefl L, h] using [subst_stageTable]

private theorem stage_cap_index_congr (w : PTm 2) (A b N x L : PTm n) {i j : PTm n}
    (h : Γ ⊢[PRAAx] i ≐ j) :
    Γ ⊢[PRAAx] stageCap w A b N x L i ≐ stageCap w A b N x L j := by
  ipra_congr (stageCap w (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
    with [.eqRefl A, .eqRefl b, .eqRefl N, .eqRefl x, .eqRefl L, h] using [subst_stageCap]

private theorem determinant_table_congr (w : PTm 2) (b N x : PTm n) {A B : PTm n}
    (h : Γ ⊢[PRAAx] A ≐ B) : Γ ⊢[PRAAx] determinantValue w A b N x ≐ determinantValue w B b N x := by
  ipra_congr (determinantValue w (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [h, .eqRefl b, .eqRefl N, .eqRefl x] using [subst_determinantValue]

private theorem power_base_congr (k : PTm n) {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] power a k ≐ power b k := by
  ipra_congr (power (var 0) (var 1) : PTm 2) with [h, .eqRefl k] using [subst_power]

private def backwardBound (w : PTm 2) (A b N x L j : PTm n) : Fm PTm n :=
  rationalLE (determinantValue w (stageTable w A b N x L (monus N j)) b j x)
    (power (stageCap w A b N x L (monus N j)) j)

ipra_subst backwardBound [subst_rationalLE, subst_determinantValue, subst_stageTable, subst_stageCap, subst_power]

private theorem backward_step (w : PTm 2) (A b N x L j : PTm n)
    (initial : Γ ⊢[PRAAx] columnCaps w A b N x L)
    (hj : Γ ⊢[PRAAx] le (succ j) N) (previous : Γ ⊢[PRAAx] backwardBound w A b N x L j) :
    Γ ⊢[PRAAx] backwardBound w A b N x L (succ j) := by
  let s := monus N (succ j)
  let t := monus N j
  let B := stageTable w A b N x L s
  let C := stageCap w A b N x L s
  let d := diagonalValue w B b x zero
  have next : Γ ⊢[PRAAx] t ≐ succ s := stage_width_succ N j hj
  have width : Γ ⊢[PRAAx] monus N (succ s) ≐ j :=
    (congrMonus (.eqRefl N) next.eqSymm).eqTrans
      (Common.monus_monus_of_le (le_trans (le_succ_self j) hj))
  have widthNow : Γ ⊢[PRAAx] monus N s ≐ succ j := Common.monus_monus_of_le hj
  have nonempty : Γ ⊢[PRAAx] lt zero (monus N s) :=
    lt_congr (.eqRefl _) widthNow.eqSymm (Order.lt_succ_of_le (zero_le j))
  have pivotCap := column_caps_at w B b (monus N s) x C zero
    (stage_caps_forward w A b N x L s initial (Common.monus_le_self _ _)) nonempty
  have read : Γ ⊢[PRAAx] residualColumns w B b (monus N (succ s)) x ≐ residualColumns w B b j x := by
    ipra_congr (residualColumns w (var 0) (var 1) (var 2) (var 3) : PTm 4)
      with [.eqRefl B, .eqRefl b, width, .eqRefl x] using [subst_residualColumns]
  have nextTable : Γ ⊢[PRAAx] stageTable w A b N x L t ≐ residualColumns w B b j x :=
    (stage_table_index_congr w A b N x L next).eqTrans ((stage_table_succ w A b N x L s).eqTrans read)
  have nextCap : Γ ⊢[PRAAx] stageCap w A b N x L t ≐ multiply (multiply d d) C :=
    (stage_cap_index_congr w A b N x L next).eqTrans (stage_cap_succ w A b N x L s)
  have residual := rationalLE_congr (determinant_table_congr w b j x nextTable)
    (power_base_congr j nextCap) previous
  exact weighted_gram_hadamard_step w B b j x C pivotCap residual

/-- The actual weighted Gram determinant is at most the uniform squared column cap to the
original number of columns. All stages and the final bound are derived inside iPRA. -/
theorem weighted_gram_hadamard (w : PTm 2) (A b N x L : PTm n)
    (initial : Γ ⊢[PRAAx] columnCaps w A b N x L) :
    Γ ⊢[PRAAx] rationalLE (determinantValue w A b N x) (power L N) := by
  have initialShift : Γ.map Fm.shift ⊢[PRAAx]
      columnCaps w (Syn.shift A) (Syn.shift b) (Syn.shift N) (Syn.shift x) (Syn.shift L) := by
    simpa only [Fm.shift, Syn.shift, subst_columnCaps] using initial.shift
  have all : Γ ⊢[PRAAx] .all (le (var 0) (Syn.shift N) ⟶
      backwardBound w (Syn.shift A) (Syn.shift b) (Syn.shift N) (Syn.shift x) (Syn.shift L) (var 0)) := by
    ipra_qfind (⟨le_QF _ _, le_QF _ _⟩) [subst_le, subst_backwardBound]
    · exact .impI (empty_gram_bound w (stageTable w A b N x L (monus N zero)) b x
        (stageCap w A b N x L (monus N zero))).wk
    · refine .impI ?_
      let j : PTm (n + 1) := var 0
      let bound := backwardBound w (Syn.shift A) (Syn.shift b) (Syn.shift N) (Syn.shift x) (Syn.shift L) j
      let Δ := le (succ j) (Syn.shift N) :: (le j (Syn.shift N) ⟶ bound) :: Γ.map Fm.shift
      have previous : Δ ⊢[PRAAx] bound := Prf.impE Prf.hyp1 (le_trans (le_succ_self j) Prf.hyp0)
      exact backward_step w (Syn.shift A) (Syn.shift b) (Syn.shift N) (Syn.shift x) (Syn.shift L)
        j initialShift.wk.wk Prf.hyp0 previous
  have atN : Γ ⊢[PRAAx] le N N ⟶ backwardBound w A b N x L N := by
    ipra_simpa_inst [Fm.subst_imp, subst_le, subst_backwardBound] using all.allE N
  have originalTable := (stage_table_index_congr (Γ := Γ) w A b N x L (monus_self N)).eqTrans
    (stage_table_zero w A b N x L)
  have originalCap := (stage_cap_index_congr (Γ := Γ) w A b N x L (monus_self N)).eqTrans
    (stage_cap_zero w A b N x L)
  exact rationalLE_congr (determinant_table_congr w b N x originalTable) (power_base_congr N originalCap)
    (Prf.impE atN (le_refl N))

/-- The uniform bound as a closed iPRA sequent for a fixed primitive-recursive row weight. -/
theorem actual_weighted_gram_hadamard_closed (w : PTm 2) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 5
      (columnCaps w (var 0) (var 1) (var 2) (var 3) (var 4) ⟶
        rationalLE (determinantValue w (var 0) (var 1) (var 2) (var 3)) (power (var 4) (var 2))) :=
  closeUniv 5 (.impI (weighted_gram_hadamard w _ _ _ _ _ Prf.hyp0))


end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowGramHadamard
