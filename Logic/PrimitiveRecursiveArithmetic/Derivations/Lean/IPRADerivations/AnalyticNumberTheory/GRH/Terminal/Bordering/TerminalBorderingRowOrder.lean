import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Bordering.TerminalBorderingFillings

/-!
# Row bounds and row order for a bordered source filling

When the restored global row lies above every old row, the old
ordinals are unchanged. The restored ordinal appears only in the
last slot of each column that gains it.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalBorderingRowOrder

open_ipra exports
open LeanProofs.ConciseIPRA.PTm (succ)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Signum (sg sg_zero)
open TerminalBorderingColumns (columnCount heightAt shorterHeight removed removed_le_one shorter_height_balance)
open TerminalBorderingFillings (borderFilling border_filling_prefix border_filling_last restoreLocal activeColumn)

open scoped Fm

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem restore_local_of_lt (A x a : PTm n) (h : Γ ⊢[PRAAx] lt a x) :
    Γ ⊢[PRAAx] restoreLocal A x a ≐ a := by
  unfold restoreLocal
  have cut : Γ ⊢[PRAAx] sg (monus (succ a) x) ≐ sg (zero : PTm n) := by
    ipra_congr (sg (var 0) : PTm 1) with [h]
  have quiet := cut.eqTrans sg_zero
  exact (congrAdd (.eqRefl a) ((congrMul (.eqRefl A) quiet).eqTrans (mul_zero A))).eqTrans (add_zero a)

theorem border_filling_prefix_below (p w X P j a r : PTm n)
    (hj : Γ ⊢[PRAAx] lt j (columnCount p)) (ha : Γ ⊢[PRAAx] lt a (shorterHeight p w j))
    (restored : Γ ⊢[PRAAx] entry X j ≐ r) (old : Γ ⊢[PRAAx] lt (entry (entry P j) a) r) :
    Γ ⊢[PRAAx] entry (entry (borderFilling p w X P) j) a ≐ entry (entry P j) a :=
  (border_filling_prefix p w X P j a hj ha).eqTrans
    (restore_local_of_lt _ _ _ (lt_congr (.eqRefl _) restored.eqSymm old))

/-- There is at most one live slot outside the shortened prefix. -/
theorem live_slot_after_shorter_eq (p w j a : PTm n)
    (live : Γ ⊢[PRAAx] lt a (heightAt p j)) (after : Γ ⊢[PRAAx] le (shorterHeight p w j) a) :
    Γ ⊢[PRAAx] a ≐ shorterHeight p w j := by
  let k := shorterHeight p w j
  have h := add_le_add_left k (removed_le_one (Γ := Γ) p w j)
  have lastBound : Γ ⊢[PRAAx] k + one ≐ succ k :=
    (add_succ k zero).eqTrans (congrSucc (add_zero k))
  have heightBound : Γ ⊢[PRAAx] le (heightAt p j) (succ k) :=
    le_congr (shorter_height_balance p w j) lastBound h
  exact le_antisymm (Order.le_of_lt_succ (lt_of_lt_of_le live heightBound)) after

private theorem border_filling_after_shorter (p w X P j a r : PTm n)
    (hj : Γ ⊢[PRAAx] lt j (columnCount p)) (ha : Γ ⊢[PRAAx] lt a (heightAt p j))
    (after : Γ ⊢[PRAAx] le (shorterHeight p w j) a) (restored : Γ ⊢[PRAAx] entry X j ≐ r) :
    Γ ⊢[PRAAx] entry (entry (borderFilling p w X P) j) a ≐ r :=
  (entry_congr (.eqRefl _) (live_slot_after_shorter_eq p w j a ha after)).eqTrans
    ((border_filling_last p w X P j hj (lt_of_le_of_lt after ha)).eqTrans restored)

/-- Each live output row is below the successor height of the global alphabet. -/
theorem border_filling_row_bound (p w X P j a r : PTm n)
    (hj : Γ ⊢[PRAAx] lt j (columnCount p)) (ha : Γ ⊢[PRAAx] lt a (heightAt p j))
    (restored : Γ ⊢[PRAAx] entry X j ≐ r)
    (old : Γ ⊢[PRAAx] lt a (shorterHeight p w j) ⟶ lt (entry (entry P j) a) r) :
    Γ ⊢[PRAAx] lt (entry (entry (borderFilling p w X P) j) a) (succ r) := by
  refine .orE (lt_or_le a (shorterHeight p w j)) ?_ ?_
  · have oldBound := Prf.impE old.wk Prf.hyp0
    have read := border_filling_prefix_below p w X P j a r hj.wk Prf.hyp0 restored.wk oldBound
    exact lt_congr read.eqSymm (.eqRefl _) (Order.lt_succ_of_le (le_of_lt oldBound))
  · have read := border_filling_after_shorter p w X P j a r hj.wk ha.wk Prf.hyp0 restored.wk
    exact lt_congr read.eqSymm (.eqRefl _) (Order.lt_succ_of_le (le_refl r))

/-- The old strict row order persists in the bordered column. -/
theorem border_filling_row_order (p w X P j a b r : PTm n)
    (hj : Γ ⊢[PRAAx] lt j (columnCount p)) (ab : Γ ⊢[PRAAx] lt a b)
    (hb : Γ ⊢[PRAAx] lt b (heightAt p j)) (restored : Γ ⊢[PRAAx] entry X j ≐ r)
    (oldA : Γ ⊢[PRAAx] lt a (shorterHeight p w j) ⟶ lt (entry (entry P j) a) r)
    (oldB : Γ ⊢[PRAAx] lt b (shorterHeight p w j) ⟶ lt (entry (entry P j) b) r)
    (oldOrder : Γ ⊢[PRAAx] lt b (shorterHeight p w j) ⟶
      lt (entry (entry P j) a) (entry (entry P j) b)) :
    Γ ⊢[PRAAx] lt (entry (entry (borderFilling p w X P) j) a) (entry (entry (borderFilling p w X P) j) b) := by
  let k := shorterHeight p w j
  refine .orE (lt_or_le b k) ?_ ?_
  · have ha : lt b k :: Γ ⊢[PRAAx] lt a k :=
      lt_of_lt_of_le ab.wk (le_of_lt Prf.hyp0)
    have left := border_filling_prefix_below p w X P j a r hj.wk ha restored.wk (Prf.impE oldA.wk ha)
    have right := border_filling_prefix_below p w X P j b r hj.wk Prf.hyp0 restored.wk
      (Prf.impE oldB.wk Prf.hyp0)
    exact lt_congr left.eqSymm right.eqSymm (Prf.impE oldOrder.wk Prf.hyp0)
  · have bLast := live_slot_after_shorter_eq p w j b hb.wk Prf.hyp0
    have ha := lt_congr (.eqRefl _) bLast ab.wk
    have old := Prf.impE oldA.wk ha
    have left := border_filling_prefix_below p w X P j a r hj.wk ha restored.wk old
    have right := border_filling_after_shorter p w X P j b r hj.wk hb.wk Prf.hyp0 restored.wk
    exact lt_congr left.eqSymm right.eqSymm old

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalBorderingRowOrder
