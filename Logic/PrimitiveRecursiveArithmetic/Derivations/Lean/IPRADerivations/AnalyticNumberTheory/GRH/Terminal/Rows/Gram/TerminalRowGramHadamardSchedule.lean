import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Rows.Gram.TerminalRowGramPivotOrder
import IPRADerivations.Foundations.BoundedEnumeration

/-!
# Forward schedule for weighted Gram elimination

The state records the current original residual row table and its rational
column norm cap. A bounded comparison bit carries the cap invariant through
the same primitive-recursive schedule.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowGramHadamardSchedule

open_ipra exports
open LeanProofs.IPRA.Analysis
open TerminalRowGramPivotDeterminant (residualColumns subst_residualColumns)
open TerminalRowGramDiagonal (diagonalValue subst_diagonalValue diagonal_value_nonnegative)
open TerminalRowGramPivotOrder (residual_diagonal_order)
open RationalArithmetic (multiply subst_multiply multiply_monotone)
open RationalArgmin (rationalLE subst_rationalLE rationalLE_congr transitive left subst_left)
open GaussianRationalSyntheticBounds (natCode natCode_nonnegative)
open RationalAlgebra (multiply_associative)
open GaussianRationalL1 (nonnegative_of_lower)
open LeanProofs.IPRA.Foundations.BoundedReflection (allB all_intro all_elim)
open LeanProofs.IPRA.Foundations.BoundedEnumeration (vb kept_of_valid valid_of_kept)

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def advance (w : PTm 2) (S b N x j : PTm n) : PTm n :=
  let A := fstT S
  let L := sndT S
  let d := diagonalValue w A b x zero
  pairT (residualColumns w A b (monus N (succ j)) x) (multiply (multiply d d) L)

ipra_subst advance [subst_pairT, subst_fstT, subst_sndT, subst_residualColumns, subst_multiply,
  subst_diagonalValue, PTm.subst_monus, PTm.subst_succ, PTm.subst_zero]

private def stageData (A b N x L : PTm n) : PTm n := pairT (pairT A L) (pairT b (pairT N x))

private def stageBase : PTm 1 := fstT (var 0)

private def stageStep (w : PTm 2) : PTm 3 :=
  advance w (var 1) (fstT (sndT (var 2))) (fstT (sndT (sndT (var 2))))
    (sndT (sndT (sndT (var 2)))) (var 0)

private def stageF (w : PTm 2) : PR 2 := rec2 stageBase (stageStep w)

/-- The actual primitive-recursive pivot schedule from the supplied original table and cap. -/
def stageState (w : PTm 2) (A b N x L j : PTm n) : PTm n :=
  ap2 (stageF w) j (stageData A b N x L)

def stageTable (w : PTm 2) (A b N x L j : PTm n) : PTm n := fstT (stageState w A b N x L j)

def stageCap (w : PTm 2) (A b N x L j : PTm n) : PTm n := sndT (stageState w A b N x L j)

ipra_subst stageData [subst_pairT]
ipra_subst stageState [subst_ap2, subst_stageData]
ipra_subst stageTable [subst_fstT, subst_stageState]
ipra_subst stageCap [subst_sndT, subst_stageState]

theorem stage_zero (w : PTm 2) (A b N x L : PTm n) :
    Γ ⊢[PRAAx] stageState w A b N x L zero ≐ pairT A L := by
  refine (rec2_zero stageBase (stageStep w) (stageData A b N x L)).eqTrans ?_
  simpa only [stageBase, stageData, subst_fstT, Syn.subst_var, Matrix.cons_val_zero] using
    (fst_pair (Γ := Γ) (pairT A L) (pairT b (pairT N x)))

theorem stage_succ (w : PTm 2) (A b N x L j : PTm n) :
    let B := stageTable w A b N x L j
    let C := stageCap w A b N x L j
    let d := diagonalValue w B b x zero
    Γ ⊢[PRAAx] stageState w A b N x L (succ j) ≐
      pairT (residualColumns w B b (monus N (succ j)) x) (multiply (multiply d d) C) := by
  intro B C d
  refine (rec2_succ stageBase (stageStep w) j (stageData A b N x L)).eqTrans ?_
  let D := stageData A b N x L
  let S := stageState w A b N x L j
  have rest := snd_pair (Γ := Γ) (pairT A L) (pairT b (pairT N x))
  have tail := (congrSnd rest).eqTrans (snd_pair b (pairT N x))
  have e : Γ ⊢[PRAAx] advance w S (fstT (sndT D)) (fstT (sndT (sndT D))) (sndT (sndT (sndT D))) j ≐
      advance w S b N x j := by
    dsimp only [D, stageData]
    ipra_congr (advance w (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
      with [.eqRefl S, (congrFst rest).eqTrans (fst_pair _ _), (congrFst tail).eqTrans (fst_pair _ _),
        (congrSnd tail).eqTrans (snd_pair _ _), .eqRefl j] using [subst_advance]
  change Γ ⊢[PRAAx] Syn.subst ![j,S,D] (stageStep w) ≐ advance w S b N x j
  simpa only [stageStep, subst_advance, subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] using e

theorem stage_table_zero (w : PTm 2) (A b N x L : PTm n) :
    Γ ⊢[PRAAx] stageTable w A b N x L zero ≐ A :=
  (congrFst (stage_zero w A b N x L)).eqTrans (fst_pair A L)

theorem stage_cap_zero (w : PTm 2) (A b N x L : PTm n) :
    Γ ⊢[PRAAx] stageCap w A b N x L zero ≐ L :=
  (congrSnd (stage_zero w A b N x L)).eqTrans (snd_pair A L)

theorem stage_table_succ (w : PTm 2) (A b N x L j : PTm n) :
    Γ ⊢[PRAAx] stageTable w A b N x L (succ j) ≐
      residualColumns w (stageTable w A b N x L j) b (monus N (succ j)) x :=
  (congrFst (stage_succ w A b N x L j)).eqTrans (fst_pair _ _)

theorem stage_cap_succ (w : PTm 2) (A b N x L j : PTm n) :
    let d := diagonalValue w (stageTable w A b N x L j) b x zero
    Γ ⊢[PRAAx] stageCap w A b N x L (succ j) ≐ multiply (multiply d d) (stageCap w A b N x L j) :=
  (congrSnd (stage_succ w A b N x L j)).eqTrans (snd_pair _ _)

/-- At a live stage the remaining width is one plus the next remaining width. -/
theorem stage_width_succ (N j : PTm n) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] monus N j ≐ succ (monus N (succ j)) :=
  Common.monus_succ_of_lt hj

private def capData (A b x C : PTm n) : PTm n := pairT A (pairT b (pairT x C))

private def orderDefect (a c : PTm n) : PTm n := monus (left a c) (left c a)

ipra_subst orderDefect [subst_left, PTm.subst_monus]

private def capDefect (w : PTm 2) : PTm 2 :=
  orderDefect
    (diagonalValue w (fstT (var 1)) (fstT (sndT (var 1))) (fstT (sndT (sndT (var 1)))) (var 0))
    (sndT (sndT (sndT (var 1))))

private def capBody (w : PTm 2) : PTm 2 := vb (capDefect w)

/-- The exact bounded comparison bit for the original row table and its current norm cap. -/
def columnCapsBit (w : PTm 2) (A b N x C : PTm n) : PTm n := allB (capBody w) N (capData A b x C)

ipra_subst capData [subst_pairT]
ipra_subst columnCapsBit [allB, subst_ap2, subst_capData]

/-- Every live column of the original row table has a rational norm at most the given cap. -/
def columnCaps (w : PTm 2) (A b N x C : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶
    rationalLE (diagonalValue w (Syn.shift A) (Syn.shift b) (Syn.shift x) (var 0)) (Syn.shift C))

ipra_subst columnCaps [subst_lt, subst_rationalLE, subst_diagonalValue, Syn.subst_shift, Syn.shift_subst]

private theorem cap_defect_at (w : PTm 2) (A b x C j : PTm n) :
    Γ ⊢[PRAAx] inst2 (capDefect w) j (capData A b x C) ≐
      orderDefect (diagonalValue w A b x j) C := by
  change Γ ⊢[PRAAx] Syn.subst ![j, capData A b x C] (capDefect w) ≐ _
  simp only [capDefect, capData, subst_orderDefect, subst_diagonalValue, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have rest := snd_pair (Γ := Γ) A (pairT b (pairT x C))
  have tail := (congrSnd rest).eqTrans (snd_pair b (pairT x C))
  ipra_congr (orderDefect (diagonalValue w (var 0) (var 1) (var 2) (var 3)) (var 4) : PTm 5)
    with [fst_pair _ _, (congrFst rest).eqTrans (fst_pair _ _), (congrFst tail).eqTrans (fst_pair _ _),
      .eqRefl j, (congrSnd tail).eqTrans (snd_pair _ _)]
    using [subst_orderDefect, subst_diagonalValue]

theorem column_caps_at (w : PTm 2) (A b N x C j : PTm n)
    (h : Γ ⊢[PRAAx] columnCaps w A b N x C) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] rationalLE (diagonalValue w A b x j) C := by
  have rule : Γ ⊢[PRAAx] lt j N ⟶ rationalLE (diagonalValue w A b x j) C := by
    simpa only [columnCaps, Fm.subst_imp, subst_lt, subst_rationalLE, subst_diagonalValue, Syn.subst_var,
      Syn.inst_zero, Syn.subst_inst_shift] using h.allE j
  exact .impE rule hj

theorem column_caps_of_bit (w : PTm 2) (A b N x C : PTm n)
    (h : Γ ⊢[PRAAx] columnCapsBit w A b N x C ≐ one) :
    Γ ⊢[PRAAx] columnCaps w A b N x C := by
  refine .allI (.impI ?_)
  let A' := Syn.shift A
  let b' := Syn.shift b
  let N' := Syn.shift N
  let x' := Syn.shift x
  let C' := Syn.shift C
  let Δ := lt (var 0) N' :: Γ.map Fm.shift
  have hs : Γ.map Fm.shift ⊢[PRAAx] columnCapsBit w A' b' N' x' C' ≐ one := by
    simpa only [A', b', N', x', C', Fm.shift, Fm.subst_eq, Syn.shift, subst_columnCapsBit, PTm.subst_succ, PTm.subst_zero] using h.shift
  have kept := all_elim (capBody w) hs.wk (Prf.hyp0 : Δ ⊢[PRAAx] lt (var 0) N')
  exact (cap_defect_at w A' b' x' C' (var 0)).eqSymm.eqTrans (valid_of_kept (f := capDefect w) kept)

theorem column_caps_bit_of_caps (w : PTm 2) (A b N x C : PTm n)
    (h : Γ ⊢[PRAAx] columnCaps w A b N x C) :
    Γ ⊢[PRAAx] columnCapsBit w A b N x C ≐ one := by
  refine all_intro (capBody w) (.allI (.impI ?_))
  let A' := Syn.shift A
  let b' := Syn.shift b
  let N' := Syn.shift N
  let x' := Syn.shift x
  let C' := Syn.shift C
  let Δ := lt (var 0) N' :: Γ.map Fm.shift
  have hs : Γ.map Fm.shift ⊢[PRAAx] columnCaps w A' b' N' x' C' := by
    simpa only [A', b', N', x', C', Fm.shift, Syn.shift, subst_columnCaps] using h.shift
  have order := column_caps_at w A' b' N' x' C' (var 0) hs.wk (Prf.hyp0 : Δ ⊢[PRAAx] lt (var 0) N')
  have e := kept_of_valid ((cap_defect_at w A' b' x' C' (var 0)).eqTrans order)
  simpa only [A', b', N', x', C', Δ, capBody, Syn.shift, subst_capData] using e

private theorem column_caps_bit_congr (w : PTm 2) {A B b b' N N' x x' C C' : PTm n}
    (hA : Γ ⊢[PRAAx] A ≐ B) (hb : Γ ⊢[PRAAx] b ≐ b') (hN : Γ ⊢[PRAAx] N ≐ N')
    (hx : Γ ⊢[PRAAx] x ≐ x') (hC : Γ ⊢[PRAAx] C ≐ C') :
    Γ ⊢[PRAAx] columnCapsBit w A b N x C ≐ columnCapsBit w B b' N' x' C' := by
  ipra_congr (columnCapsBit w (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [hA, hb, hN, hx, hC] using [subst_columnCapsBit]

/-- Each actual residual column is bounded by the old cap scaled by the squared pivot. -/
theorem residual_column_caps (w : PTm 2) (A b k x C : PTm n)
    (h : Γ ⊢[PRAAx] columnCaps w A b (succ k) x C) :
    let d := diagonalValue w A b x zero
    Γ ⊢[PRAAx] columnCaps w (residualColumns w A b k x) b k x (multiply (multiply d d) C) := by
  intro d
  refine .allI (.impI ?_)
  let A' := Syn.shift A
  let b' := Syn.shift b
  let k' := Syn.shift k
  let x' := Syn.shift x
  let C' := Syn.shift C
  let d' := diagonalValue w A' b' x' zero
  let Δ := lt (var 0) k' :: Γ.map Fm.shift
  have hs : Γ.map Fm.shift ⊢[PRAAx] columnCaps w A' b' (succ k') x' C' := by
    simpa only [A', b', k', x', C', Fm.shift, Syn.shift, subst_columnCaps, PTm.subst_succ] using h.shift
  have pos : Δ ⊢[PRAAx] rationalLE (natCode zero) d' := diagonal_value_nonnegative w A' b' x' zero
  have sign := nonnegative_of_lower (natCode zero) d' (natCode_nonnegative zero) pos
  have order := column_caps_at w A' b' (succ k') x' C' (succ (var 0)) hs.wk
    (Order.lt_succ_of_le (Prf.hyp0 : Δ ⊢[PRAAx] lt (var 0) k'))
  have residual := residual_diagonal_order w A' b' k' x' (var 0) (Prf.hyp0 : Δ ⊢[PRAAx] lt (var 0) k')
  have scaled := multiply_monotone d' _ _ sign (multiply_monotone d' _ _ sign order)
  have next := transitive residual (rationalLE_congr (multiply_associative _ _ _).eqSymm
    (multiply_associative _ _ _).eqSymm scaled)
  simpa only [A', b', k', x', C', d', d, Δ, Syn.shift, subst_residualColumns, subst_diagonalValue,
    subst_multiply, PTm.subst_zero] using next

private theorem stage_bit_succ (w : PTm 2) (A b N x L j : PTm n) (hj : Γ ⊢[PRAAx] lt j N)
    (h : Γ ⊢[PRAAx] columnCapsBit w (stageTable w A b N x L j) b (monus N j) x (stageCap w A b N x L j) ≐ one) :
    Γ ⊢[PRAAx] columnCapsBit w (stageTable w A b N x L (succ j)) b (monus N (succ j)) x
      (stageCap w A b N x L (succ j)) ≐ one := by
  let B := stageTable w A b N x L j
  let C := stageCap w A b N x L j
  let k := monus N (succ j)
  let d := diagonalValue w B b x zero
  have e := column_caps_bit_congr (Γ := Γ) w (.eqRefl B) (.eqRefl b) (stage_width_succ N j hj)
    (.eqRefl x) (.eqRefl C)
  have current := column_caps_of_bit w B b (succ k) x C (e.eqSymm.eqTrans h)
  have next := column_caps_bit_of_caps w (residualColumns w B b k x) b k x (multiply (multiply d d) C)
    (residual_column_caps w B b k x C current)
  exact (column_caps_bit_congr w (stage_table_succ w A b N x L j) (.eqRefl b) (.eqRefl k) (.eqRefl x)
    (stage_cap_succ w A b N x L j)).eqTrans next

private def capLaw (w : PTm 2) (A b N x L j : PTm n) : Fm PTm n :=
  le j N ⟶ columnCapsBit w (stageTable w A b N x L j) b (monus N j) x (stageCap w A b N x L j) ≐ one

ipra_subst capLaw [subst_le, subst_columnCapsBit, subst_stageTable, subst_stageCap, PTm.subst_monus,
  PTm.subst_succ, PTm.subst_zero]

/-- Quantifier-free induction carries the bounded norm-cap test through all elimination stages. -/
theorem stage_caps_forward (w : PTm 2) (A b N x L j : PTm n)
    (initial : Γ ⊢[PRAAx] columnCaps w A b N x L) (hj : Γ ⊢[PRAAx] le j N) :
    Γ ⊢[PRAAx] columnCaps w (stageTable w A b N x L j) b (monus N j) x (stageCap w A b N x L j) := by
  have every : Γ ⊢[PRAAx] .all
      (capLaw w (Syn.shift A) (Syn.shift b) (Syn.shift N) (Syn.shift x) (Syn.shift L) (var 0)) := by
    ipra_qfind (⟨le_QF _ _, trivial⟩) [subst_capLaw]
    · refine .impI ?_
      have e := column_caps_bit_congr (Γ := Γ) w (stage_table_zero w A b N x L) (.eqRefl b)
        (monus_zero N) (.eqRefl x) (stage_cap_zero w A b N x L)
      exact (e.eqTrans (column_caps_bit_of_caps w A b N x L initial)).wk
    · refine .impI ?_
      let A' := Syn.shift A
      let b' := Syn.shift b
      let N' := Syn.shift N
      let x' := Syn.shift x
      let L' := Syn.shift L
      let IH := capLaw w A' b' N' x' L' (var 0)
      let Δ := le (succ (var 0)) N' :: IH :: Γ.map Fm.shift
      have live : Δ ⊢[PRAAx] lt (var 0) N' := Prf.hyp0
      have ih : Δ ⊢[PRAAx] capLaw w A' b' N' x' L' (var 0) := Prf.hyp0.wk
      exact stage_bit_succ w A' b' N' x' L' (var 0) live (.impE ih (le_of_lt live))
  have result : Γ ⊢[PRAAx] capLaw w A b N x L j := by
    simpa only [subst_capLaw, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using every.allE j
  exact column_caps_of_bit w _ _ _ _ _ (.impE result hj)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowGramHadamardSchedule
