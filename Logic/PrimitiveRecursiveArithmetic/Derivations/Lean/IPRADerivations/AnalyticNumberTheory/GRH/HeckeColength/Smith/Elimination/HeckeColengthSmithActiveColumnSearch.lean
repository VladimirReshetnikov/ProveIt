import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Projection.HeckeColengthSmithSourceColumns
import IPRADerivations.Foundations.BooleanizationCorollaries

/-! Locate an original column among the active slots, and transport the
bounded membership test through the exact Smith deletion. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithActiveColumnSearch

open_ipra exports
open LeanProofs.IPRA.Foundations.BooleanizationCorollaries (first first_found inst2_nf nf)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.RuntimePermutationDeletion
  (slot slot_bound slot_before slot_after after_index)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthSmithBasisPrefix (smithBasisPivotColumn)
open HeckeColengthSmithElimination (smithStateField)
open HeckeColengthSmithSourceColumns (smithColumnAdvance smith_column_advance_at)

set_option autoImplicit false
set_option maxHeartbeats 770000

variable {k : ℕ} {Γ : List (Fm PTm k)}

private def matchBody : PTm 2 := eqb (entry (fstT (var 1)) (var 0)) (sndT (var 1))

/-- Return the first active slot holding an original address, or the
current width on failure. -/
def activeColumnIndex (columns n original : PTm k) : PTm k :=
  first matchBody n (pairT columns original)
ipra_subst activeColumnIndex [first, Search.mu, subst_ap2, subst_pairT]

private theorem match_body_at (columns original i : PTm k) :
    Γ ⊢[PRAAx] inst2 matchBody i (pairT columns original) ≐ eqb (entry columns i) original := by
  simp only [matchBody, inst2, subst_eqb, subst_entry, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_congr (eqb (entry (var 0) (var 1)) (var 2) : PTm 3)
    with [fst_pair columns original, .eqRefl i, snd_pair columns original]

/-- A successful bounded lookup reads the exact original column address. -/
theorem active_column_found (columns n original : PTm k)
    (live : Γ ⊢[PRAAx] lt (activeColumnIndex columns n original) n) :
    Γ ⊢[PRAAx] entry columns (activeColumnIndex columns n original) ≐ original := by
  let i := activeColumnIndex columns n original
  have code := match_body_at (Γ := Γ) columns original i
  have cases := Common.eqb_zero_or_one (Γ := Γ) (entry columns i) original
  have chosen := first_found matchBody
    (.orE cases (.orI₁ (code.wk.eqTrans Prf.hyp0)) (.orI₂ (code.wk.eqTrans Prf.hyp0))) live
  exact eq_of_eqb (code.eqSymm.eqTrans chosen)

/-- A known active slot supplies a success for the bounded lookup. -/
theorem active_column_of_address (columns n original i : PTm k)
    (live : Γ ⊢[PRAAx] lt i n) (address : Γ ⊢[PRAAx] entry columns i ≐ original) :
    Γ ⊢[PRAAx] lt (activeColumnIndex columns n original) n := by
  have hit := (match_body_at columns original i).eqTrans (eqb_of_eq address)
  have tag : Γ ⊢[PRAAx] inst2 (nf matchBody) i (pairT columns original) ≐ zero := by
    rw [inst2_nf]
    exact (congrMonus (.eqRefl one) hit).eqTrans (monus_self one)
  exact (Search.search_found tag live).andE₁

/-- An address that survives deletion was present before the same
actual source choice. -/
theorem active_column_before_delete (P p H state columns original : PTm k)
    (live : Γ ⊢[PRAAx] lt (activeColumnIndex (smithColumnAdvance P p H state columns)
      (pred (smithStateField state 1)) original) (pred (smithStateField state 1)))
    (width : Γ ⊢[PRAAx] smithStateField state 1 ≐ succ (pred (smithStateField state 1))) :
    Γ ⊢[PRAAx] lt (activeColumnIndex columns (smithStateField state 1) original) (smithStateField state 1) := by
  let m := pred (smithStateField state 1)
  let c := smithBasisPivotColumn P p H state
  let after := smithColumnAdvance P p H state columns
  let i := activeColumnIndex after m original
  have found := active_column_found after m original live
  have read := smith_column_advance_at P p H state columns i live
  have range := lt_congr (.eqRefl (slot c i)) width.eqSymm (slot_bound m c i live)
  exact active_column_of_address columns (smithStateField state 1) original (slot c i) range
    (read.eqSymm.eqTrans found)

/-- A retained old slot distinct from the selected column supplies an
actual retained address in the next computed tape. -/
theorem active_column_after_other_delete (P p H state columns original k₀ : PTm k)
    (width : Γ ⊢[PRAAx] smithStateField state 1 ≐ succ (pred (smithStateField state 1)))
    (pivotLive : Γ ⊢[PRAAx] lt (smithBasisPivotColumn P p H state) (smithStateField state 1))
    (oldLive : Γ ⊢[PRAAx] lt k₀ (smithStateField state 1))
    (hne : Γ ⊢[PRAAx] neg (k₀ ≐ smithBasisPivotColumn P p H state))
    (address : Γ ⊢[PRAAx] entry columns k₀ ≐ original) :
    Γ ⊢[PRAAx] lt (activeColumnIndex (smithColumnAdvance P p H state columns)
      (pred (smithStateField state 1)) original) (pred (smithStateField state 1)) := by
  let c := smithBasisPivotColumn P p H state
  let m := pred (smithStateField state 1)
  let after := smithColumnAdvance P p H state columns
  have pc := lt_congr (.eqRefl c) width pivotLive
  have kc := lt_congr (.eqRefl k₀) width oldLive
  refine .orE (lt_or_le k₀ c) ?_ ?_
  · let Δ := lt k₀ c :: Γ
    have before : Δ ⊢[PRAAx] lt k₀ c := Prf.hyp0
    have live := lt_of_lt_of_le before (Order.le_of_lt_succ pc.wk)
    have read := (smith_column_advance_at P p H state columns k₀ live).eqTrans
      ((entry_congr (.eqRefl columns) (slot_before c k₀ before)).eqTrans address.wk)
    exact active_column_of_address after m original k₀ live read
  · let Δ := le c k₀ :: Γ
    have later : Δ ⊢[PRAAx] lt c k₀ := .orE (lt_or_eq_of_le Prf.hyp0) Prf.hyp0
      (.botE _ (.impE (Order.ne_symm hne.wk.wk) Prf.hyp0))
    have pos := after_index m c k₀ later kc.wk
    have key := (slot_after c (pred k₀) pos.andE₂.andE₁).eqTrans pos.andE₂.andE₂
    have read := (smith_column_advance_at P p H state columns (pred k₀) pos.andE₁).eqTrans
      ((entry_congr (.eqRefl columns) key).eqTrans address.wk)
    exact active_column_of_address after m original (pred k₀) pos.andE₁ read

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithActiveColumnSearch
