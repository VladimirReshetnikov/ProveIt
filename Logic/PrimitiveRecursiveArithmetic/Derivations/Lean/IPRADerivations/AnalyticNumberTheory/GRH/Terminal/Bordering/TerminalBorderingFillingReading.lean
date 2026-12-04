import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Bordering.TerminalBorderingFillings
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Bordering.TerminalBorderingReading

/-!
# Read the source row restoration and its inverse

The deleted row's position may vary with the choice of enumeration in
each colour fibre. The surviving entries are translated through the same
increasing inclusion in both directions.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalBorderingFillingReading

open_ipra exports
open LeanProofs.ConciseIPRA.PTm (succ)
open LeanProofs.IPRA.Signum (sg)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms_sound)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open StandardArithmetic (eval_succ eval_zero eval_add eval_mul eval_monus holds_lt)
open StandardGaussianFiniteFolds (eval_numeral)
open RuntimeDeterminantPermutationReading (eval_entry)
open TerminalBorderingColumns (activeColour columnCount heightAt shorterHeight removed
  shorter_height_balance removed_le_one)
open TerminalBorderingFillings
  (restoreLocal deleteLocal activeColumn borderFilling unborderFilling
  border_filling_prefix border_filling_last unborder_filling_entry)
open TerminalBorderingReading (colourValue read_sg read_eqb)

open scoped Fm

set_option autoImplicit false
set_option maxHeartbeats 300000

variable {k : ℕ}

theorem read_restoreLocal (a x r : PTm k) (e : Fin k → ℕ) :
    termValue (restoreLocal a x r) e =
      termValue r e + if termValue x e ≤ termValue r e then termValue a e else 0 := by
  unfold restoreLocal
  rw [eval_add, eval_mul, read_sg, eval_monus, eval_succ]
  split <;> split <;> simp_all
  omega

theorem read_deleteLocal (a x r : PTm k) (e : Fin k → ℕ) :
    termValue (deleteLocal a x r) e =
      termValue r e - if termValue x e < termValue r e then termValue a e else 0 := by
  unfold deleteLocal
  rw [eval_monus, eval_mul, read_sg, eval_monus]
  split <;> split <;> simp_all
  omega

theorem read_activeColumn (p : PTm k) (e : Fin k → ℕ) (j : ℕ) :
    termValue (activeColumn p (num j)) e =
      if colourValue p e j = termValue (activeColour p) e then 1 else 0 :=
  read_eqb _ _ e

/-- In an active fibre the restored ordinal is exactly the original row in
the finite enumeration with its deleted point put back. -/
theorem restoreLocal_succAbove {d : ℕ} (x : Fin (d + 1)) (r : Fin d) (e : Fin k → ℕ) :
    termValue (restoreLocal one (num x.val) (num r.val)) e = (x.succAbove r).val := by
  rw [read_restoreLocal, eval_numeral, eval_numeral]
  simp only [one, eval_succ, eval_zero]
  by_cases hr : r.castSucc < x
  · rw [Fin.succAbove_of_castSucc_lt _ _ hr]
    have h : ¬x.val ≤ r.val := Nat.not_le_of_gt hr
    simp [h]
  · have hg : x ≤ r.castSucc := le_of_not_gt hr
    rw [Fin.succAbove_of_le_castSucc _ _ hg]
    have h : x.val ≤ r.val := hg
    simp [h]

private theorem read_of_two_lt {a b c d s t : PTm k} (e : Fin k → ℕ)
    (q : [lt a b, lt c d] ⊢[PRAAx] s ≐ t)
    (hab : termValue a e < termValue b e) (hcd : termValue c e < termValue d e) :
    termValue s e = termValue t e :=
  naturalTerms_sound q e (by
    intro F hF
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
    rcases hF with rfl | rfl
    · exact (holds_lt _ _ e).2 hab
    · exact (holds_lt _ _ e).2 hcd)

/-- The restored prefix reads from the original ordered fibre. -/
theorem read_border_prefix (p w X P : PTm k) (e : Fin k → ℕ) {j i : ℕ}
    (hj : j < termValue (columnCount p) e)
    (hi : i < termValue (shorterHeight p w (num j)) e) :
    termValue (entry (entry (borderFilling p w X P) (num j)) (num i)) e =
      termValue (restoreLocal (activeColumn p (num j)) (entry X (num j))
        (entry (entry P (num j)) (num i))) e := by
  exact read_of_two_lt e (border_filling_prefix p w X P (num j) (num i) Prf.hyp0 Prf.hyp1)
    (by simpa only [eval_numeral] using hj) (by simpa only [eval_numeral] using hi)

/-- An active prefix keeps the same source row after passing from the
reduced fibre enumeration to the original one. -/
theorem read_border_active_prefix (p w X P : PTm k) (e : Fin k → ℕ) {j i d : ℕ}
    (hj : j < termValue (columnCount p) e)
    (hi : i < termValue (shorterHeight p w (num j)) e)
    (active : colourValue p e j = termValue (activeColour p) e)
    (x : Fin (d + 1)) (r : Fin d)
    (deleted : termValue (entry X (num j)) e = x.val)
    (old : termValue (entry (entry P (num j)) (num i)) e = r.val) :
    termValue (entry (entry (borderFilling p w X P) (num j)) (num i)) e =
      (x.succAbove r).val := by
  rw [read_border_prefix p w X P e hj hi, read_restoreLocal, read_activeColumn,
    if_pos active, deleted, old]
  simpa only [read_restoreLocal, eval_numeral, one, eval_succ, eval_zero] using
    restoreLocal_succAbove x r e

/-- Outside the active colour, the source row ordinal is unchanged. -/
theorem read_border_inactive_prefix (p w X P : PTm k) (e : Fin k → ℕ) {j i : ℕ}
    (hj : j < termValue (columnCount p) e)
    (hi : i < termValue (shorterHeight p w (num j)) e)
    (inactive : colourValue p e j ≠ termValue (activeColour p) e) :
    termValue (entry (entry (borderFilling p w X P) (num j)) (num i)) e =
      termValue (entry (entry P (num j)) (num i)) e := by
  rw [read_border_prefix p w X P e hj hi, read_restoreLocal, read_activeColumn, if_neg inactive]
  split <;> simp

/-- A restored last position reads as the eliminated row's original ordinal. -/
theorem read_border_last (p w X P : PTm k) (e : Fin k → ℕ) {j : ℕ}
    (hj : j < termValue (columnCount p) e)
    (hi : termValue (shorterHeight p w (num j)) e < termValue (heightAt p (num j)) e) :
    termValue (entry (entry (borderFilling p w X P) (num j))
      (num (termValue (shorterHeight p w (num j)) e))) e = termValue (entry X (num j)) e := by
  rw [eval_entry, eval_numeral, ← eval_entry]
  exact read_of_two_lt e (border_filling_last p w X P (num j) Prf.hyp0 Prf.hyp1)
    (by simpa only [eval_numeral] using hj) hi

theorem read_unborder_entry (p w X P : PTm k) (e : Fin k → ℕ) {j i : ℕ}
    (hj : j < termValue (columnCount p) e)
    (hi : i < termValue (shorterHeight p w (num j)) e) :
    termValue (entry (entry (unborderFilling p w X P) (num j)) (num i)) e =
      termValue (deleteLocal (activeColumn p (num j)) (entry X (num j))
        (entry (entry P (num j)) (num i))) e := by
  exact read_of_two_lt e (unborder_filling_entry p w X P (num j) (num i) Prf.hyp0 Prf.hyp1)
    (by simpa only [eval_numeral] using hj) (by simpa only [eval_numeral] using hi)

/-- Deleting the restored border recovers every entry in the short filling. -/
theorem read_unborder_border (p w X P : PTm k) (e : Fin k → ℕ) {j i : ℕ}
    (hj : j < termValue (columnCount p) e)
    (hi : i < termValue (shorterHeight p w (num j)) e) :
    termValue (entry (entry (unborderFilling p w X (borderFilling p w X P)) (num j)) (num i)) e =
      termValue (entry (entry P (num j)) (num i)) e := by
  rw [read_unborder_entry p w X _ e hj hi, read_deleteLocal, read_border_prefix p w X P e hj hi,
    read_restoreLocal, read_activeColumn]
  by_cases active : colourValue p e j = termValue (activeColour p) e
  · simp only [active, if_true]
    split <;> split <;> omega
  · simp [active]

/-- Restoring the prescribed border is inverse to deletion on every live
entry when the prefix avoids the eliminated row and the added position
was that row. -/
theorem read_border_unborder (p w X P : PTm k) (e : Fin k → ℕ) {j i : ℕ}
    (hj : j < termValue (columnCount p) e)
    (hi : i < termValue (heightAt p (num j)) e)
    (avoids : i < termValue (shorterHeight p w (num j)) e →
      colourValue p e j = termValue (activeColour p) e →
      termValue (entry (entry P (num j)) (num i)) e ≠ termValue (entry X (num j)) e)
    (prescribed : i = termValue (shorterHeight p w (num j)) e →
      termValue (entry (entry P (num j)) (num i)) e = termValue (entry X (num j)) e) :
    termValue (entry (entry (borderFilling p w X (unborderFilling p w X P)) (num j)) (num i)) e =
      termValue (entry (entry P (num j)) (num i)) e := by
  by_cases hp : i < termValue (shorterHeight p w (num j)) e
  · rw [read_border_prefix p w X _ e hj hp, read_restoreLocal, read_unborder_entry p w X P e hj hp,
      read_deleteLocal, read_activeColumn]
    by_cases active : colourValue p e j = termValue (activeColour p) e
    · have different := avoids hp active
      simp only [active, if_true]
      split <;> split <;> omega
    · simp [active]
  · have balance := StandardArithmetic.eval_eq e (shorter_height_balance p w (num j))
    have bit := (StandardArithmetic.holds_le _ _ e).1
      (naturalTerms_sound (removed_le_one (Γ := []) p w (num j)) e (by simp))
    simp only [eval_add] at balance
    simp only [one, eval_succ, eval_zero] at bit
    have atLast : i = termValue (shorterHeight p w (num j)) e := by omega
    rw [atLast, read_border_last p w X _ e hj (by omega)]
    exact (prescribed atLast).symm.trans (by rw [atLast])

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalBorderingFillingReading
