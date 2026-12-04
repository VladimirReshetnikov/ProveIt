import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Families.TerminalSourceFamilyRowBounds

/-!
# Uniform colour preservation in the compiled source family

Old rows retain their global ordinal and their colour. The restored
row is inserted only in columns of its own colour. The invariant
covers all live rows of the actual emitted words.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceFamilyRowColours

open_ipra exports
open LeanProofs.ConciseIPRA.PTm (succ subst_succ subst_zero)
open LeanProofs.IPRA (lt_zero_absurd succ_ne_zero')
open LeanProofs.IPRA.Foundations.BoundedFormulas (subst_up_shift')
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula)
open LeanProofs.IPRA.Foundations.BoundedSyntaxInduction (induction_of_formula)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length entry_congr)
open TerminalBorderingColumns (columnCount heightAt colourAt activeColour shorterHeight removed
  input_column_count input_height_at input_active_colour input_colour_at shorter_height_balance removed_le_one)
open TerminalBorderingFillings (borderFilling border_filling_last)
open TerminalBorderingRowOrder (border_filling_prefix_below live_slot_after_shorter_eq)
open TerminalInterlacingWords (interlacingWords)
open TerminalSourceFamilyTable (tableSize columns rowColours columnColours familyAt familyTable childAddress childAt childTable
  restoreRows profile restore_rows_at subst_tableSize subst_columns subst_rowColours subst_columnColours)
open TerminalSourceFamilyTableBounds (child_address_bounded)
open TerminalSourceFamilyBranchLookup (memberBranch memberChild family_at_succ_branch_at)
open TerminalSourceFamilyRowBounds (tableRowHeight subst_tableRowHeight subst_familyAt table_rows_below table_rows_below_at
  table_child_height)

open scoped Fm

set_option autoImplicit false
set_option maxHeartbeats 350000

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- An inserted box is in a column of the restored row's colour. -/
theorem colour_of_removed_box (p w j : PTm n) (inserted : Γ ⊢[PRAAx] removed p w j ≐ one) :
    Γ ⊢[PRAAx] colourAt p j ≐ activeColour p := by
  refine .orE (Common.eqb_zero_or_one (colourAt p j) (activeColour p)) ?_ (Common.eq_of_eqb Prf.hyp0)
  have absent : ((eqb (colourAt p j) (activeColour p) ≐ zero) :: Γ) ⊢[PRAAx] removed p w j ≐ zero :=
    mul_eq_zero_of_left (mul_eq_zero_of_right Prf.hyp0)
  exact succ_ne_zero' _ (inserted.wk.eqSymm.eqTrans absent)

private theorem removed_after_shorter (p w j a : PTm n)
    (after : Γ ⊢[PRAAx] le (shorterHeight p w j) a) (live : Γ ⊢[PRAAx] lt a (heightAt p j)) :
    Γ ⊢[PRAAx] removed p w j ≐ one := by
  let k := shorterHeight p w j
  let x := removed p w j
  refine .orE (lt_or_eq_of_le (removed_le_one p w j)) ?_ Prf.hyp0
  have zero : lt x one :: Γ ⊢[PRAAx] x ≐ zero :=
    le_antisymm (Order.le_of_lt_succ Prf.hyp0) (zero_le x)
  have height : lt x one :: Γ ⊢[PRAAx] heightAt p j ≐ k :=
    (shorter_height_balance p w j).wk.eqSymm.eqTrans ((congrAdd (.eqRefl k) zero).eqTrans (add_zero k))
  exact le_lt_absurd _ after.wk (lt_congr (.eqRefl _) height live.wk)

/-- The row at the named live slot has its column's source colour. -/
def rowHasColour (S C j a : PTm n) : Fm PTm n :=
  entry (rowColours S) (entry C a) ≐ entry (columnColours S) j

ipra_subst rowHasColour [subst_rowColours, subst_columnColours, subst_entry]

def columnRowsHaveColour (S c P j : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift (tableRowHeight S c j)) ⟶
    rowHasColour (Syn.shift S) (Syn.shift (entry P j)) (Syn.shift j) (var 0))

def wordRowsHaveColour (S c P : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift (columns S)) ⟶ columnRowsHaveColour (Syn.shift S) (Syn.shift c)
    (Syn.shift P) (var 0))

def cellRowsHaveColour (S r c : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift (length (familyAt S r c))) ⟶
    wordRowsHaveColour (Syn.shift S) (Syn.shift c) (entry (familyAt (Syn.shift S) (Syn.shift r) (Syn.shift c)) (var 0)))

/-- Every live global row of every word has its source column colour. -/
def tableRowsHaveColour (S r : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift (tableSize S)) ⟶ cellRowsHaveColour (Syn.shift S) (Syn.shift r) (var 0))

ipra_subst columnRowsHaveColour [subst_up_shift', subst_lt, subst_tableRowHeight, subst_entry, subst_rowHasColour]
ipra_subst wordRowsHaveColour [subst_up_shift', subst_lt, subst_columns, subst_columnRowsHaveColour]
ipra_subst cellRowsHaveColour [subst_up_shift', subst_lt, subst_length, subst_familyAt, subst_entry, subst_wordRowsHaveColour]
ipra_subst tableRowsHaveColour [subst_up_shift', subst_lt, subst_tableSize, subst_cellRowsHaveColour]

private def colourSyntax (S r : PTm n) : BFm n :=
  let S₁ := Syn.shift S
  let S₂ := Syn.shift S₁
  let S₃ := Syn.shift S₂
  let S₄ := Syn.shift S₃
  let c₁ := var 0
  let c₂ := Syn.shift c₁
  let c₃ := Syn.shift c₂
  let P₂ := entry (familyAt S₂ (Syn.shift (Syn.shift r)) c₂) (var 0)
  let C₄ := Syn.shift (entry (Syn.shift P₂) (var 0))
  .all (tableSize S) (.all (length (familyAt S₁ (Syn.shift r) c₁))
    (.all (columns S₂) (.all (tableRowHeight S₃ c₃ (var 0))
      (.eq (entry (rowColours S₄) (entry C₄ (var 0))) (entry (columnColours S₄) (var 1))))))

private theorem colour_formula (S r : PTm n) : formula (colourSyntax S r) = tableRowsHaveColour S r := by
  simp only [colourSyntax, tableRowsHaveColour, cellRowsHaveColour, wordRowsHaveColour, columnRowsHaveColour,
    rowHasColour, formula, subst_length, subst_familyAt, subst_columns, subst_tableRowHeight, Syn.shift, subst_entry, Syn.subst_var]
  rfl

theorem table_rows_have_colour_at (S r c t j a : PTm n) (all : Γ ⊢[PRAAx] tableRowsHaveColour S r)
    (hc : Γ ⊢[PRAAx] lt c (tableSize S)) (ht : Γ ⊢[PRAAx] lt t (length (familyAt S r c)))
    (hj : Γ ⊢[PRAAx] lt j (columns S)) (ha : Γ ⊢[PRAAx] lt a (tableRowHeight S c j)) :
    Γ ⊢[PRAAx] rowHasColour S (entry (entry (familyAt S r c) t) j) j a := by
  unfold tableRowsHaveColour at all
  have hc' : Γ ⊢[PRAAx] cellRowsHaveColour S r c :=
    .impE (by ipra_simpa_inst [Fm.subst_imp, subst_lt, subst_cellRowsHaveColour] using all.allE c) hc
  unfold cellRowsHaveColour at hc'
  have ht' : Γ ⊢[PRAAx] wordRowsHaveColour S c (entry (familyAt S r c) t) :=
    .impE (by
      ipra_simpa_inst [Fm.subst_imp, subst_lt, subst_wordRowsHaveColour, subst_entry, subst_familyAt] using hc'.allE t) ht
  unfold wordRowsHaveColour at ht'
  have hj' : Γ ⊢[PRAAx] columnRowsHaveColour S c (entry (familyAt S r c) t) j :=
    .impE (by ipra_simpa_inst [Fm.subst_imp, subst_lt, subst_columnRowsHaveColour] using ht'.allE j) hj
  unfold columnRowsHaveColour at hj'
  exact .impE (by ipra_simpa_inst [Fm.subst_imp, subst_lt, subst_rowHasColour] using hj'.allE a) ha

private theorem seed_rows_have_colour_at (S c t j a : PTm n)
    (hc : Γ ⊢[PRAAx] lt c (tableSize S)) (ht : Γ ⊢[PRAAx] lt t (length (familyAt S zero c)))
    (hj : Γ ⊢[PRAAx] lt j (columns S)) (ha : Γ ⊢[PRAAx] lt a (tableRowHeight S c j)) :
    Γ ⊢[PRAAx] rowHasColour S (entry (entry (familyAt S zero c) t) j) j a :=
  lt_zero_absurd _ (table_rows_below_at S zero c t j a (table_rows_below S zero) hc ht hj ha)

private theorem next_rows_have_colour_at (S r c t j a : PTm n) (all : Γ ⊢[PRAAx] tableRowsHaveColour S r)
    (hc : Γ ⊢[PRAAx] lt c (tableSize S)) (ht : Γ ⊢[PRAAx] lt t (length (familyAt S (succ r) c)))
    (hj : Γ ⊢[PRAAx] lt j (columns S)) (ha : Γ ⊢[PRAAx] lt a (tableRowHeight S c j)) :
    Γ ⊢[PRAAx] rowHasColour S (entry (entry (familyAt S (succ r) c) t) j) j a := by
  let p := profile S r c
  let X := restoreRows S r
  let T := familyTable S r
  let Q := childTable T p
  let z := memberBranch p X Q t
  let i := memberChild p X Q t
  let w := entry (interlacingWords p) z
  let W := entry (childAt T p z) i
  let c' := childAddress p w
  let k := shorterHeight p w j
  let N := entry (borderFilling p w X W) j
  have read := family_at_succ_branch_at S r c t hc ht
  have jp : Γ ⊢[PRAAx] lt j (columnCount p) := lt_congr (.eqRefl _) (input_column_count _ _ _ _ _).eqSymm hj
  have ap : Γ ⊢[PRAAx] lt a (heightAt p j) := lt_congr (.eqRefl _) (input_height_at _ _ _ _ _ _).eqSymm ha
  have child : Γ ⊢[PRAAx] lt c' (tableSize S) := child_address_bounded S r c w
  have childIndex : Γ ⊢[PRAAx] lt i (length (familyAt S r c')) := read.andE₂.andE₁
  have childHeight := table_child_height S r c w j hj
  have restored := restore_rows_at S r j hj
  have outColour : Γ ⊢[PRAAx] rowHasColour S N j a := by
    refine .orE (lt_or_le a k) ?_ ?_
    · have live : lt a k :: Γ ⊢[PRAAx] lt a (tableRowHeight S c' j) :=
        lt_congr (.eqRefl _) childHeight.wk.eqSymm Prf.hyp0
      have old := table_rows_have_colour_at S r c' i j a all.wk child.wk childIndex.wk hj.wk live
      have bound := table_rows_below_at S r c' i j a (table_rows_below S r) child.wk childIndex.wk hj.wk live
      have unchanged := border_filling_prefix_below p w X W j a r jp.wk Prf.hyp0 restored.wk bound
      exact (entry_congr (.eqRefl _) unchanged).eqTrans old
    · have inserted := removed_after_shorter p w j a Prf.hyp0 ap.wk
      have last := live_slot_after_shorter_eq p w j a ap.wk Prf.hyp0
      have readLast : le k a :: Γ ⊢[PRAAx] entry N a ≐ r :=
        (entry_congr (.eqRefl _) last).eqTrans ((border_filling_last p w X W j jp.wk
          (lt_of_le_of_lt Prf.hyp0 ap.wk)).eqTrans restored.wk)
      have act : le k a :: Γ ⊢[PRAAx] activeColour p ≐ entry (rowColours S) r :=
        input_active_colour _ _ _ _ _
      have col : le k a :: Γ ⊢[PRAAx] colourAt p j ≐ entry (columnColours S) j :=
        input_colour_at _ _ _ _ _ _
      exact (entry_congr (.eqRefl _) readLast).eqTrans
        (act.eqSymm.eqTrans ((colour_of_removed_box p w j inserted).eqSymm.eqTrans col))
  exact (entry_congr (.eqRefl _) (entry_congr (entry_congr read.andE₂.andE₂ (.eqRefl j)) (.eqRefl a))).eqTrans outColour

private abbrev shiftFour (x : PTm n) : PTm (n+4) := Syn.shift (Syn.shift (Syn.shift (Syn.shift x)))

private def colourSite (Γ : List (Fm PTm n)) (S r : PTm n) : List (Fm PTm (n+4)) :=
  lt (var 0) (tableRowHeight (shiftFour S) (var 3) (var 1)) ::
  lt (var 1) (columns (shiftFour S)) ::
  lt (var 2) (length (familyAt (shiftFour S) (shiftFour r) (var 3))) ::
  lt (var 3) (tableSize (shiftFour S)) ::
  (((Γ.map Fm.shift).map Fm.shift).map Fm.shift).map Fm.shift

private theorem table_rows_have_colour_intro (S r : PTm n)
    (prove : colourSite Γ S r ⊢[PRAAx] rowHasColour (shiftFour S)
      (entry (entry (familyAt (shiftFour S) (shiftFour r) (var 3)) (var 2)) (var 1)) (var 1) (var 0)) :
    Γ ⊢[PRAAx] tableRowsHaveColour S r := by
  unfold tableRowsHaveColour cellRowsHaveColour wordRowsHaveColour columnRowsHaveColour
  refine .allI (.impI (.allI (.impI (.allI (.impI (.allI (.impI ?_)))))))
  simp only [List.map_cons, Fm.shift, Syn.shift, subst_lt, subst_entry, subst_length,
    subst_familyAt, subst_tableSize, subst_columns, subst_tableRowHeight, Syn.subst_var]
  exact prove

private theorem seed_rows_have_colour (S : PTm n) : Γ ⊢[PRAAx] tableRowsHaveColour S zero := by
  refine table_rows_have_colour_intro S zero ?_
  have live : colourSite Γ S zero ⊢[PRAAx] lt (var 2) (length (familyAt (shiftFour S) zero (var 3))) := by
    simpa only [colourSite, shiftFour, Syn.shift, subst_zero] using
      (Prf.hyp0.wk.wk : colourSite Γ S zero ⊢[PRAAx]
        lt (var 2) (length (familyAt (shiftFour S) (shiftFour zero) (var 3))))
  have read := seed_rows_have_colour_at (Γ := colourSite Γ S zero)
    (shiftFour S) (var 3) (var 2) (var 1) (var 0) Prf.hyp0.wk.wk.wk live Prf.hyp0.wk Prf.hyp0
  simpa only [colourSite, shiftFour, Syn.shift, subst_zero] using read

private theorem next_rows_have_colour (S r : PTm n) (prev : Γ ⊢[PRAAx] tableRowsHaveColour S r) :
    Γ ⊢[PRAAx] tableRowsHaveColour S (succ r) := by
  refine table_rows_have_colour_intro S (succ r) ?_
  have prev' : colourSite Γ S (succ r) ⊢[PRAAx] tableRowsHaveColour (shiftFour S) (shiftFour r) := by
    have h : colourSite Γ S (succ r) ⊢[PRAAx] (tableRowsHaveColour S r).shift.shift.shift.shift :=
      prev.shift.shift.shift.shift.wk.wk.wk.wk
    simpa only [colourSite, shiftFour, Fm.shift, Syn.shift, subst_tableRowsHaveColour] using h
  have live : colourSite Γ S (succ r) ⊢[PRAAx]
      lt (var 2) (length (familyAt (shiftFour S) (succ (shiftFour r)) (var 3))) := by
    simpa only [colourSite, shiftFour, Syn.shift, subst_succ] using
      (Prf.hyp0.wk.wk : colourSite Γ S (succ r) ⊢[PRAAx]
        lt (var 2) (length (familyAt (shiftFour S) (shiftFour (succ r)) (var 3))))
  have read := next_rows_have_colour_at (shiftFour S) (shiftFour r) (var 3) (var 2) (var 1) (var 0) prev'
    Prf.hyp0.wk.wk.wk live Prf.hyp0.wk Prf.hyp0
  simpa only [shiftFour, Syn.shift, subst_succ] using read

/-- Uniform object-theory colour preservation for the actual table. -/
theorem table_rows_have_colour (S r : PTm n) : Γ ⊢[PRAAx] tableRowsHaveColour S r := by
  let P := tableRowsHaveColour (Syn.shift S) (var 0)
  have h0 : Γ ⊢[PRAAx] P.subst (Syn.inst zero) := by
    simpa only [P, subst_tableRowsHaveColour, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using seed_rows_have_colour S
  have hs : P :: Γ.map Fm.shift ⊢[PRAAx] P.subst (repl (succ (var 0))) := by
    simpa only [P, subst_tableRowsHaveColour, Syn.subst_var, Syn.repl_zero, subst_repl_shift] using
      next_rows_have_colour (Syn.shift S) (var 0) (show P :: Γ.map Fm.shift ⊢[PRAAx] P from Prf.hyp0)
  have all := induction_of_formula _ (colour_formula (Syn.shift S) (var 0)) h0 hs
  rw [colour_formula] at all
  simpa only [subst_tableRowsHaveColour, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using all.allE r

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceFamilyRowColours
