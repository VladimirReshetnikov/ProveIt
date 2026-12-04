import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Bordering.TerminalBorderingExponentReading
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Bordering.TerminalBorderingFillingReading

/-! # The leading coefficient of the product from the actual bordered word -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalBorderingDecodedProduct

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA
  (termValue naturalTerms_sound)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open TerminalBorderingColumns (columnCount heightAt shorterHeight removed
  shorter_height_balance removed_le_one)
open TerminalBorderingFillings (borderFilling restoreLocal activeColumn)
open TerminalBorderingFillingReading (read_border_prefix read_border_last)
open TerminalBorderingLeadingTerm (HasLeadingTerm rowExpansion prefixMinor borderedRows)
open TerminalBorderingExponentReading (borderExponent border_product_coefficient)
open TerminalBorderingReading (heightValue)
open StandardArithmetic (eval_eq eval_add eval_zero eval_succ holds_le)
open LeanProofs.ConciseIPRA.PTm (succ)

open scoped BigOperators Fm

set_option autoImplicit false

variable {k : ℕ} {Row R : Type} [CommRing R]

private theorem prefixMinor_cast {h H : ℕ} (hH : h = H) (T : Fin H → Row) :
    prefixMinor R (fun i : Fin h => T (i.cast hH)) = prefixMinor R T := by
  cases hH
  rfl

/-- Use the original fibre enumeration to read the restored word. Each
retained row must denote its original source variable and the new final
entry must denote the eliminated row. The decoded product then has the
original source leading coefficient. -/
theorem decoded_border_product_coefficient [DecidableEq Row]
    (p w X P : PTm k) (e : Fin k → ℕ) (x : Row)
    (row : Fin (termValue (columnCount p) e) → ℕ → Row)
    (T : ∀ j : Fin (termValue (columnCount p) e),
      Fin (termValue (shorterHeight p w (num j.val)) e) → {a : Row // a ≠ x})
    (kept : ∀ (j : Fin (termValue (columnCount p) e))
      (i : Fin (termValue (shorterHeight p w (num j.val)) e)),
      row j (termValue (restoreLocal (activeColumn p (num j.val)) (entry X (num j.val))
        (entry (entry P (num j.val)) (num i.val))) e) = (T j i).val)
    (last : ∀ (j : Fin (termValue (columnCount p) e)),
      termValue (shorterHeight p w (num j.val)) e < heightValue p e j.val →
      row j (termValue (entry X (num j.val)) e) = x) :
    HasLeadingTerm
      (rowExpansion x (∏ j : Fin (termValue (columnCount p) e),
        prefixMinor R (fun i : Fin (heightValue p e j.val) =>
          row j (termValue (entry (entry (borderFilling p w X P) (num j.val)) (num i.val)) e))))
      (borderExponent p w e)
      (∏ j : Fin (termValue (columnCount p) e), prefixMinor R (T j)) := by
  classical
  have products :
      (∏ j : Fin (termValue (columnCount p) e),
        prefixMinor R (borderedRows (b := termValue (removed p w (num j.val)) e) x (T j))) =
      ∏ j : Fin (termValue (columnCount p) e),
        prefixMinor R (fun i : Fin (heightValue p e j.val) =>
          row j (termValue (entry (entry (borderFilling p w X P) (num j.val)) (num i.val)) e)) := by
    apply Finset.prod_congr rfl
    intro j _
    let short := termValue (shorterHeight p w (num j.val)) e
    let bit := termValue (removed p w (num j.val)) e
    let h := heightValue p e j.val
    let read (i : Fin h) :=
      row j (termValue (entry (entry (borderFilling p w X P) (num j.val)) (num i.val)) e)
    have shape : short + bit = h := by
      simpa only [short, bit, h, heightValue, eval_add] using
        StandardArithmetic.eval_eq e (shorter_height_balance p w (num j.val))
    have bit_le : bit ≤ 1 := by
      have hb := (holds_le _ _ e).1 (naturalTerms_sound
        (removed_le_one (Γ := []) p w (num j.val)) e (by simp))
      simpa only [one, eval_succ, eval_zero] using hb
    calc
      _ = prefixMinor R (fun i : Fin (short + bit) => read (i.cast shape)) := by
        congr 1
        funext i
        by_cases hi : i.val < short
        · unfold borderedRows read
          rw [dif_pos hi, Fin.val_cast, read_border_prefix p w X P e j.isLt hi]
          exact (kept j ⟨i.val, hi⟩).symm
        · have i_lt : i.val < h := i.isLt.trans_eq shape
          have atLast : i.val = short := by omega
          have gained : short < h := by omega
          unfold borderedRows read
          rw [dif_neg hi, Fin.val_cast, atLast, read_border_last p w X P e j.isLt gained]
          exact (last j gained).symm
      _ = _ := prefixMinor_cast shape read
  rw [← products]
  exact border_product_coefficient p w e x T

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalBorderingDecodedProduct
