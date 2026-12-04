import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Families.TerminalSourceFamilyBranchLookup
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Families.TerminalSourceFamilyTableBounds
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Bordering.TerminalBorderingRowOrder
import IPRADerivations.Foundations.BoundedSyntaxInduction

/-!
# Uniform global row bounds in the compiled source table

The bounded invariant covers every cell and all live rows of every
computed filling. An emitted word reads an actual child in the
previous table, where inductive row bounds apply.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceFamilyRowBounds

open_ipra exports
open LeanProofs.ConciseIPRA.PTm (succ subst_succ subst_zero)
open LeanProofs.IPRA (lt_zero_absurd quo_zero rem_zero)
open LeanProofs.IPRA.Common (eqb_zero_or_one)
open LeanProofs.IPRA.Foundations.BoundedFormulas (subst_up_shift' )
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula)
open LeanProofs.IPRA.Foundations.BoundedSyntaxInduction (induction_of_formula)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length entry_congr)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit)
open TerminalBorderingColumns (columnCount heightAt shorterHeight shorter_height_at input_column_count input_height_at)
open TerminalBorderingRowOrder (border_filling_row_bound)
open TerminalInterlacingWords (interlacingWords)
open TerminalSourceHeightWords (decodedHeights heightRadix decoded_height_at subst_decodedHeights)
open TerminalSourceFamilyTable (tableSize familyAt familyTable childAddress childAt childTable restoreRows
  columns horizon rowColours columnColours profile subst_tableSize subst_columns subst_horizon
  subst_familyTable family_at_zero seed_cell_length restore_rows_at)
open TerminalSourceFamilyTableBounds (child_address_bounded child_address_height_at)
open TerminalSourceFamilyBranchLookup (memberBranch memberChild family_at_succ_branch_at)

open scoped Fm

set_option autoImplicit false
set_option maxHeartbeats 350000

variable {n : ℕ} {Γ : List (Fm PTm n)}

def tableRowHeight (S c j : PTm n) : PTm n := entry (decodedHeights (horizon S) (columns S) c) j

ipra_subst tableRowHeight [subst_entry, subst_decodedHeights, subst_horizon, subst_columns]

theorem subst_familyAt {k : ℕ} (σ : Fin n → PTm k) (S r c : PTm n) :
    Syn.subst σ (familyAt S r c) = familyAt (Syn.subst σ S) (Syn.subst σ r) (Syn.subst σ c) := by
  simp only [familyAt, subst_entry, subst_familyTable]

def columnRowsBelow (S c P r j : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift (tableRowHeight S c j)) ⟶
    lt (entry (entry (Syn.shift P) (Syn.shift j)) (var 0)) (Syn.shift r))

def wordRowsBelow (S c P r : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift (columns S)) ⟶ columnRowsBelow (Syn.shift S) (Syn.shift c)
    (Syn.shift P) (Syn.shift r) (var 0))

def cellRowsBelow (S r c : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift (length (familyAt S r c))) ⟶
    wordRowsBelow (Syn.shift S) (Syn.shift c) (entry (familyAt (Syn.shift S) (Syn.shift r) (Syn.shift c)) (var 0))
      (Syn.shift r))

/-- Every live row of every word of the table lies below the current
global row count. -/
def tableRowsBelow (S r : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift (tableSize S)) ⟶ cellRowsBelow (Syn.shift S) (Syn.shift r) (var 0))

ipra_subst columnRowsBelow [subst_up_shift', subst_lt, subst_tableRowHeight, subst_entry]
ipra_subst wordRowsBelow [subst_up_shift', subst_lt, subst_columns, subst_columnRowsBelow]
ipra_subst cellRowsBelow [subst_up_shift', subst_lt, subst_length, subst_familyAt, subst_entry,
  subst_wordRowsBelow]
ipra_subst tableRowsBelow [subst_up_shift', subst_lt, subst_tableSize, subst_cellRowsBelow]

private def rowsBelowSyntax (S r : PTm n) : BFm n :=
  let S₁ := Syn.shift S
  let S₂ := Syn.shift S₁
  let S₃ := Syn.shift S₂
  let c₁ := var 0
  let c₂ := Syn.shift c₁
  let c₃ := Syn.shift c₂
  let P₂ := entry (familyAt S₂ (Syn.shift (Syn.shift r)) c₂) (var 0)
  .all (tableSize S) (.all (length (familyAt S₁ (Syn.shift r) c₁))
    (.all (columns S₂) (.all (tableRowHeight S₃ c₃ (var 0))
      (.lt (entry (entry (Syn.shift (Syn.shift P₂)) (var 1)) (var 0)) (Syn.shift (Syn.shift (Syn.shift (Syn.shift r))))))))

private theorem rows_below_formula (S r : PTm n) : formula (rowsBelowSyntax S r) = tableRowsBelow S r := by
  simp only [rowsBelowSyntax, tableRowsBelow, cellRowsBelow, wordRowsBelow, columnRowsBelow, formula, BFm.lt, BFm.le, lt, le,
    subst_length, subst_familyAt, subst_columns, subst_tableRowHeight, Syn.shift, subst_entry, Syn.subst_var]
  rfl

theorem table_rows_below_at (S r c t j a : PTm n) (all : Γ ⊢[PRAAx] tableRowsBelow S r)
    (hc : Γ ⊢[PRAAx] lt c (tableSize S)) (ht : Γ ⊢[PRAAx] lt t (length (familyAt S r c)))
    (hj : Γ ⊢[PRAAx] lt j (columns S)) (ha : Γ ⊢[PRAAx] lt a (tableRowHeight S c j)) :
    Γ ⊢[PRAAx] lt (entry (entry (entry (familyAt S r c) t) j) a) r := by
  unfold tableRowsBelow at all
  have hc' : Γ ⊢[PRAAx] cellRowsBelow S r c :=
    .impE (by ipra_simpa_inst [Fm.subst_imp, subst_lt, subst_cellRowsBelow] using all.allE c) hc
  unfold cellRowsBelow at hc'
  have ht' : Γ ⊢[PRAAx] wordRowsBelow S c (entry (familyAt S r c) t) r :=
    .impE (by ipra_simpa_inst [Fm.subst_imp, subst_lt, subst_wordRowsBelow, subst_entry, subst_familyAt] using hc'.allE t) ht
  unfold wordRowsBelow at ht'
  have hj' : Γ ⊢[PRAAx] columnRowsBelow S c (entry (familyAt S r c) t) r j :=
    .impE (by ipra_simpa_inst [Fm.subst_imp, subst_lt, subst_columnRowsBelow] using ht'.allE j) hj
  unfold columnRowsBelow at hj'
  exact .impE (by ipra_simpa_inst [Fm.subst_imp, subst_lt, subst_entry] using hj'.allE a) ha

/-- The child address supplies the exact shorter height at each live column. -/
theorem table_child_height (S r c w j : PTm n) (hj : Γ ⊢[PRAAx] lt j (columns S)) :
    Γ ⊢[PRAAx] tableRowHeight S (childAddress (profile S r c) w) j ≐ shorterHeight (profile S r c) w j :=
  (child_address_height_at S r c w j hj).eqTrans (shorter_height_at _ _ _
    (lt_congr (.eqRefl _) (input_column_count _ _ _ _ _).eqSymm hj))

private theorem seed_rows_below_at (S c t j a : PTm n)
    (hc : Γ ⊢[PRAAx] lt c (tableSize S)) (ht : Γ ⊢[PRAAx] lt t (length (familyAt S zero c)))
    (hj : Γ ⊢[PRAAx] lt j (columns S)) (ha : Γ ⊢[PRAAx] lt a (tableRowHeight S c j)) :
    Γ ⊢[PRAAx] lt (entry (entry (entry (familyAt S zero c) t) j) a) zero := by
  have seed := lt_congr (.eqRefl _) ((congrFst (family_at_zero S c hc)).eqTrans (seed_cell_length S c)) ht
  refine .orE (eqb_zero_or_one c zero) (lt_zero_absurd _ (lt_congr (.eqRefl _) Prf.hyp0 seed.wk)) ?_
  have emptyDigit : ((eqb c zero ≐ one) :: Γ) ⊢[PRAAx] digit (heightRadix (horizon S)) c j ≐
      digit (heightRadix (horizon S)) zero j := by
    ipra_congr (digit (var 0) (var 1) (var 2) : PTm 3) with
      [.eqRefl (heightRadix (horizon S)), Common.eq_of_eqb Prf.hyp0, .eqRefl j]
  have digitZero : ((eqb c zero ≐ one) :: Γ) ⊢[PRAAx] digit (heightRadix (horizon S)) zero j ≐ zero := by
    unfold digit
    have same : ((eqb c zero ≐ one) :: Γ) ⊢[PRAAx] rem (quo zero (pw (heightRadix (horizon S)) j))
        (heightRadix (horizon S)) ≐ rem zero (heightRadix (horizon S)) := by
      ipra_congr (rem (var 0) (var 1) : PTm 2) with [quo_zero _, .eqRefl (heightRadix (horizon S))]
    exact same.eqTrans (rem_zero _)
  have emptyHeight := (decoded_height_at (horizon S) (columns S) c j hj.wk).eqTrans (emptyDigit.eqTrans digitZero)
  exact lt_zero_absurd _ (lt_congr (.eqRefl _) emptyHeight ha.wk)

private theorem next_rows_below_at (S r c t j a : PTm n) (all : Γ ⊢[PRAAx] tableRowsBelow S r)
    (hc : Γ ⊢[PRAAx] lt c (tableSize S)) (ht : Γ ⊢[PRAAx] lt t (length (familyAt S (succ r) c)))
    (hj : Γ ⊢[PRAAx] lt j (columns S)) (ha : Γ ⊢[PRAAx] lt a (tableRowHeight S c j)) :
    Γ ⊢[PRAAx] lt (entry (entry (entry (familyAt S (succ r) c) t) j) a) (succ r) := by
  let p := profile S r c
  let X := restoreRows S r
  let T := familyTable S r
  let Q := childTable T p
  let b := memberBranch p X Q t
  let i := memberChild p X Q t
  let w := entry (interlacingWords p) b
  let W := entry (childAt T p b) i
  have read := family_at_succ_branch_at S r c t hc ht
  have jp : Γ ⊢[PRAAx] lt j (columnCount p) :=
    lt_congr (.eqRefl _) (input_column_count _ _ _ _ _).eqSymm hj
  have ap : Γ ⊢[PRAAx] lt a (heightAt p j) :=
    lt_congr (.eqRefl _) (input_height_at _ _ _ _ _ _).eqSymm ha
  have bd : Γ ⊢[PRAAx] lt a (shorterHeight p w j) ⟶ lt (entry (entry W j) a) r := by
    refine .impI ?_
    have live : lt a (shorterHeight p w j) :: Γ ⊢[PRAAx]
        lt a (tableRowHeight S (childAddress p w) j) :=
      lt_congr (.eqRefl _) (table_child_height S r c w j hj.wk).eqSymm Prf.hyp0
    exact table_rows_below_at S r (childAddress p w) i j a all.wk
      (child_address_bounded _ _ _ _) read.andE₂.andE₁.wk hj.wk live
  have rowBound := border_filling_row_bound p w X W j a r jp ap (restore_rows_at S r j hj) bd
  have eq := entry_congr (entry_congr read.andE₂.andE₂ (.eqRefl j)) (.eqRefl a)
  exact lt_congr eq.eqSymm (.eqRefl _) rowBound

private abbrev shiftFour (x : PTm n) : PTm (n + 4) := Syn.shift (Syn.shift (Syn.shift (Syn.shift x)))

private def rowSite (Γ : List (Fm PTm n)) (S r : PTm n) : List (Fm PTm (n + 4)) :=
  lt (var 0) (tableRowHeight (shiftFour S) (var 3) (var 1)) ::
  lt (var 1) (columns (shiftFour S)) ::
  lt (var 2) (length (familyAt (shiftFour S) (shiftFour r) (var 3))) ::
  lt (var 3) (tableSize (shiftFour S)) ::
  (((Γ.map Fm.shift).map Fm.shift).map Fm.shift).map Fm.shift

private theorem table_rows_below_intro (S r : PTm n)
    (prove : rowSite Γ S r ⊢[PRAAx]
      lt (entry (entry (entry (familyAt (shiftFour S) (shiftFour r) (var 3)) (var 2)) (var 1)) (var 0))
        (shiftFour r)) :
    Γ ⊢[PRAAx] tableRowsBelow S r := by
  unfold tableRowsBelow cellRowsBelow wordRowsBelow columnRowsBelow
  refine .allI (.impI (.allI (.impI (.allI (.impI (.allI (.impI ?_)))))))
  simp only [List.map_cons, Fm.shift, Syn.shift, subst_lt, subst_entry, subst_length,
    subst_familyAt, subst_tableSize, subst_columns, subst_tableRowHeight, Syn.subst_var]
  exact prove

private theorem seed_rows_below (S : PTm n) : Γ ⊢[PRAAx] tableRowsBelow S zero := by
  refine table_rows_below_intro S zero ?_
  have live : rowSite Γ S zero ⊢[PRAAx]
      lt (var 2) (length (familyAt (shiftFour S) zero (var 3))) := by
    simpa only [rowSite, shiftFour, Syn.shift, subst_zero] using
      (Prf.hyp0.wk.wk : rowSite Γ S zero ⊢[PRAAx]
        lt (var 2) (length (familyAt (shiftFour S) (shiftFour zero) (var 3))))
  have read := seed_rows_below_at (Γ := rowSite Γ S zero) (shiftFour S) (var 3) (var 2) (var 1) (var 0)
    Prf.hyp0.wk.wk.wk live Prf.hyp0.wk Prf.hyp0
  simpa only [rowSite, shiftFour, Syn.shift, subst_zero] using read

private theorem next_rows_below (S r : PTm n) (prev : Γ ⊢[PRAAx] tableRowsBelow S r) :
    Γ ⊢[PRAAx] tableRowsBelow S (succ r) := by
  refine table_rows_below_intro S (succ r) ?_
  have prev' : rowSite Γ S (succ r) ⊢[PRAAx] tableRowsBelow (shiftFour S) (shiftFour r) := by
    have hp : rowSite Γ S (succ r) ⊢[PRAAx] (tableRowsBelow S r).shift.shift.shift.shift :=
      prev.shift.shift.shift.shift.wk.wk.wk.wk
    simpa only [rowSite, shiftFour, Fm.shift, Syn.shift, subst_tableRowsBelow] using hp
  have live : rowSite Γ S (succ r) ⊢[PRAAx]
      lt (var 2) (length (familyAt (shiftFour S) (succ (shiftFour r)) (var 3))) := by
    simpa only [rowSite, shiftFour, Syn.shift, subst_succ] using
      (Prf.hyp0.wk.wk : rowSite Γ S (succ r) ⊢[PRAAx]
        lt (var 2) (length (familyAt (shiftFour S) (shiftFour (succ r)) (var 3))))
  have read := next_rows_below_at (shiftFour S) (shiftFour r) (var 3) (var 2) (var 1) (var 0) prev'
    Prf.hyp0.wk.wk.wk live Prf.hyp0.wk Prf.hyp0
  simpa only [shiftFour, Syn.shift, subst_succ] using read

/-- Uniform iPRA derivation that every emitted row belongs to the
global alphabet at its stage. No source-family model hypothesis is
needed. -/
theorem table_rows_below (S r : PTm n) : Γ ⊢[PRAAx] tableRowsBelow S r := by
  let P := tableRowsBelow (Syn.shift S) (var 0)
  have h0 : Γ ⊢[PRAAx] P.subst (Syn.inst zero) := by
    simpa only [P, subst_tableRowsBelow, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using seed_rows_below S
  have hs : P :: Γ.map Fm.shift ⊢[PRAAx] P.subst (repl (succ (var 0))) := by
    simpa only [P, subst_tableRowsBelow, Syn.subst_var, Syn.repl_zero, subst_repl_shift] using
      next_rows_below (Syn.shift S) (var 0) (show P :: Γ.map Fm.shift ⊢[PRAAx] P from Prf.hyp0)
  have all := induction_of_formula _ (rows_below_formula (Syn.shift S) (var 0)) h0 hs
  rw [rows_below_formula] at all
  simpa only [subst_tableRowsBelow, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using all.allE r

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceFamilyRowBounds
