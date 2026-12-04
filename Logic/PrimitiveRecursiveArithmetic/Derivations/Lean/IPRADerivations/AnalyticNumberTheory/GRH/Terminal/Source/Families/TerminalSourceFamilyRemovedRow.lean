import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Families.TerminalSourceFamilyRowBounds
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Filling.TerminalFillingRowProjection

/-!
# The removed row in the actual compiled source family

For every live emitted filling, decode its branch and child directly.
The shared restored ordinal is absent from unchanged columns and is
the last entry of columns to which the branch adds a box.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceFamilyRemovedRow

open_ipra exports
open LeanProofs.ConciseIPRA.PTm (succ)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (entriesEqual subst_entriesEqual entries_at)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length entry_congr)
open TerminalBorderingColumns (columnCount heightAt shorterHeight removed shorter_height_balance subst_heightAt subst_shorterHeight)
open TerminalBorderingFillings (borderFilling border_filling_last subst_borderFilling)
open TerminalBorderingRowOrder (border_filling_prefix_below)
open TerminalFillingRowProjection (rowAbsent subst_rowAbsent)
open TerminalInterlacingWords (interlacingWords)
open TerminalSourceFamilyTable (tableSize familyAt familyTable childAddress childAt childTable restoreRows columns
  profile restore_rows_at subst_columns)
open TerminalSourceFamilyTableBounds (child_address_bounded)
open TerminalSourceFamilyBranchLookup (memberBranch memberChild family_at_succ_branch_at)
open TerminalSourceFamilyRowBounds (tableRowHeight subst_tableRowHeight subst_familyAt
  table_rows_below table_rows_below_at table_child_height)

open scoped Fm

set_option autoImplicit false
set_option maxHeartbeats 320000

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Transfer the removed-row clauses across exact equality at all live
positions. The shortened slot is live whenever a row was inserted. -/
theorem removed_row_of_equal_entries (R Q p w j u : PTm n)
    (same : Γ ⊢[PRAAx] entriesEqual R Q (heightAt p j))
    (raw : Γ ⊢[PRAAx] (((removed p w j ≐ zero) ⟶ rowAbsent Q (heightAt p j) u) ⋏
      ((removed p w j ≐ one) ⟶ entry Q (shorterHeight p w j) ≐ u))) :
    Γ ⊢[PRAAx] (((removed p w j ≐ zero) ⟶ rowAbsent R (heightAt p j) u) ⋏
      ((removed p w j ≐ one) ⟶ entry R (shorterHeight p w j) ≐ u)) := by
  let H := heightAt p j
  let K := shorterHeight p w j
  refine .andI (.impI ?_) (.impI ?_)
  · have abs : (removed p w j ≐ zero) :: Γ ⊢[PRAAx] rowAbsent Q H u := .impE raw.andE₁.wk Prf.hyp0
    unfold rowAbsent
    refine .allI (.impI ?_)
    let a : PTm (n+1) := var 0
    let Δ := lt a (Syn.shift H) :: ((removed p w j ≐ zero) :: Γ).map Fm.shift
    have eqs : Δ ⊢[PRAAx] entriesEqual (Syn.shift R) (Syn.shift Q) (Syn.shift H) := by
      have shifted : Δ ⊢[PRAAx] (entriesEqual R Q H).shift := same.wk.shift.wk
      simpa only [Fm.shift, Syn.shift, subst_entriesEqual] using shifted
    have abs' : Δ ⊢[PRAAx] rowAbsent (Syn.shift Q) (Syn.shift H) (Syn.shift u) := by
      have shifted : Δ ⊢[PRAAx] (rowAbsent Q H u).shift := abs.shift.wk
      simpa only [Fm.shift, Syn.shift, subst_rowAbsent] using shifted
    have gate : Δ ⊢[PRAAx] lt a (Syn.shift H) ⟶ neg (entry (Syn.shift Q) a ≐ Syn.shift u) := by
      unfold rowAbsent at abs'
      ipra_simpa_inst [Fm.subst_imp, Fm.subst_eq, subst_neg, subst_lt, subst_entry] using abs'.allE a
    have absent := Prf.impE gate Prf.hyp0
    have eq := entries_at (Syn.shift R) (Syn.shift Q) (Syn.shift H) a eqs Prf.hyp0
    exact .impI (.impE absent.wk (eq.wk.eqSymm.eqTrans Prf.hyp0))
  · have atLast : (removed p w j ≐ one) :: Γ ⊢[PRAAx] lt K H := by
      have height : (removed p w j ≐ one) :: Γ ⊢[PRAAx] H ≐ succ K :=
        (shorter_height_balance p w j).wk.eqSymm.eqTrans ((congrAdd (.eqRefl K) Prf.hyp0).eqTrans
          ((add_succ K zero).eqTrans (congrSucc (add_zero K))))
      exact lt_congr (.eqRefl _) height.eqSymm (Order.lt_succ_of_le (le_refl _))
    exact (entries_at R Q H K same.wk atLast).eqTrans (.impE raw.andE₂.wk Prf.hyp0)

/-- The actual branch gives the fixed shared row's membership in every
column of a live successor-family word, uniformly in the table inputs. -/
theorem family_at_succ_removed_row (S r c t j : PTm n)
    (hc : Γ ⊢[PRAAx] lt c (tableSize S)) (ht : Γ ⊢[PRAAx] lt t (length (familyAt S (succ r) c)))
    (hj : Γ ⊢[PRAAx] lt j (columns S)) :
    let p := profile S r c
    let T := familyTable S r
    let X := restoreRows S r
    let b := memberBranch p X (childTable T p) t
    let w := entry (interlacingWords p) b
    let R := entry (entry (familyAt S (succ r) c) t) j
    Γ ⊢[PRAAx] (((removed p w j ≐ zero) ⟶ rowAbsent R (heightAt p j) r) ⋏
      ((removed p w j ≐ one) ⟶ entry R (shorterHeight p w j) ≐ r)) := by
  intro p T X b w R
  let i := memberChild p X (childTable T p) t
  let W := entry (childAt T p b) i
  let d := childAddress p w
  let k := shorterHeight p w j
  let H := heightAt p j
  let U := entry (borderFilling p w X W) j
  have read := family_at_succ_branch_at S r c t hc ht
  have col : Γ ⊢[PRAAx] R ≐ U := entry_congr read.andE₂.andE₂ (.eqRefl j)
  have jp : Γ ⊢[PRAAx] lt j (columnCount p) :=
    lt_congr (.eqRefl _) (TerminalBorderingColumns.input_column_count _ _ _ _ _).eqSymm hj
  have restored : Γ ⊢[PRAAx] entry X j ≐ r := restore_rows_at S r j hj
  have cw : Γ ⊢[PRAAx] lt i (length (familyAt S r d)) := read.andE₂.andE₁
  have h := table_child_height S r c w j hj
  have cb : Γ ⊢[PRAAx] lt d (tableSize S) := child_address_bounded S r c w
  have balance : Γ ⊢[PRAAx] k + removed p w j ≐ H := shorter_height_balance p w j
  refine .andI (.impI ?_) (.impI ?_)
  · have height : (removed p w j ≐ zero) :: Γ ⊢[PRAAx] H ≐ k :=
      balance.wk.eqSymm.eqTrans ((congrAdd (.eqRefl k) Prf.hyp0).eqTrans (add_zero k))
    unfold rowAbsent
    refine .allI (.impI ?_)
    let a : PTm (n+1) := var 0
    let S' := Syn.shift S
    let r' := Syn.shift r
    let p' := Syn.shift p
    let w' := Syn.shift w
    let X' := Syn.shift X
    let W' := Syn.shift W
    let j' := Syn.shift j
    let d' := Syn.shift d
    let i' := Syn.shift i
    let k' := shorterHeight p' w' j'
    let Δ := lt a (Syn.shift H) :: ((removed p w j ≐ zero) :: Γ).map Fm.shift
    have hj' : Δ ⊢[PRAAx] lt j' (columns S') := by
      have value : Δ ⊢[PRAAx] (lt j (columns S)).shift := hj.wk.shift.wk
      simpa only [S', j', Fm.shift, Syn.shift, subst_lt, subst_columns] using value
    have jp' : Δ ⊢[PRAAx] lt j' (columnCount p') := by
      have value : Δ ⊢[PRAAx] (lt j (columnCount p)).shift := jp.wk.shift.wk
      simpa only [p', j', Fm.shift, Syn.shift, subst_lt, TerminalBorderingColumns.subst_columnCount] using value
    have short : Δ ⊢[PRAAx] lt a k' := by
      have read : Δ ⊢[PRAAx] Syn.shift H ≐ Syn.shift k := (Order.shift_eq height).wk
      simpa only [k', p', w', j', k, Syn.shift, subst_shorterHeight] using
        (lt_congr (.eqRefl a) read Prf.hyp0)
    have h' : Δ ⊢[PRAAx] tableRowHeight S' d' j' ≐ k' := by
      have value : Δ ⊢[PRAAx] Syn.shift (tableRowHeight S d j) ≐ Syn.shift k := (Order.shift_eq h.wk).wk
      simpa only [S', d', j', k', k, p', w', Syn.shift, subst_tableRowHeight, subst_shorterHeight] using value
    have cb' : Δ ⊢[PRAAx] lt d' (tableSize S') := by
      have value : Δ ⊢[PRAAx] (lt d (tableSize S)).shift := cb.wk.shift.wk
      simpa only [S', d', Fm.shift, Syn.shift, subst_lt, TerminalSourceFamilyTable.subst_tableSize] using value
    have cw' : Δ ⊢[PRAAx] lt i' (length (familyAt S' r' d')) := by
      have value : Δ ⊢[PRAAx] (lt i (length (familyAt S r d))).shift := cw.wk.shift.wk
      simpa only [S', r', d', i', Fm.shift, Syn.shift, subst_lt, subst_length, subst_familyAt] using value
    have bound := table_rows_below_at S' r' d' i' j' a (table_rows_below S' r')
      cb' cw' hj' (lt_congr (.eqRefl _) h'.eqSymm short)
    have W_read : Syn.shift (entry (familyAt S r d) i) = entry (familyAt S' r' d') i' := by
      simp only [S', r', d', i', Syn.shift, subst_entry, subst_familyAt]
    have oldBound : Δ ⊢[PRAAx] lt (entry (entry W' j') a) r' := by
      rw [show W' = Syn.shift (entry (familyAt S r d) i) from rfl, W_read]
      exact bound
    have restored' : Δ ⊢[PRAAx] entry X' j' ≐ r' := by
      have value : Δ ⊢[PRAAx] Syn.shift (entry X j) ≐ Syn.shift r := (Order.shift_eq restored.wk).wk
      simpa only [X', j', r', Syn.shift, subst_entry] using value
    have col' : Δ ⊢[PRAAx] Syn.shift R ≐ entry (borderFilling p' w' X' W') j' := by
      have value : Δ ⊢[PRAAx] Syn.shift R ≐ Syn.shift U := (Order.shift_eq col.wk).wk
      simpa only [U, p', w', X', W', j', Syn.shift, subst_entry, subst_borderFilling] using value
    have same := (entry_congr col' (.eqRefl a)).eqTrans
      (border_filling_prefix_below p' w' X' W' j' a r' jp' short restored' oldBound)
    have live : Δ ⊢[PRAAx] lt (entry (Syn.shift R) a) r' := lt_congr same.eqSymm (.eqRefl _) oldBound
    exact .impI (lt_irrefl _ _ (lt_congr (.eqRefl _) Prf.hyp0.eqSymm live.wk))
  · have height : (removed p w j ≐ one) :: Γ ⊢[PRAAx] H ≐ succ k :=
      balance.wk.eqSymm.eqTrans ((congrAdd (.eqRefl k) Prf.hyp0).eqTrans
        ((add_succ k zero).eqTrans (congrSucc (add_zero k))))
    have last : (removed p w j ≐ one) :: Γ ⊢[PRAAx] lt k H :=
      lt_congr (.eqRefl _) height.eqSymm (Order.lt_succ_of_le (le_refl _))
    exact (entry_congr col.wk (.eqRefl k)).eqTrans
      ((border_filling_last p w X W j jp.wk last).eqTrans restored.wk)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceFamilyRemovedRow
