import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Bordering.TerminalBorderingColumns
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Totient.Totatives

/-!
# Restore and delete a row in column filling words

For each column in the eliminated row's colour, the reduced local row
order is the original order with that row deleted. Restore its local
ordinal at the end of each shortened column and transport every earlier
entry through the order-preserving inclusion.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalBorderingFillings

open_ipra exports
open LeanProofs.ConciseIPRA.PTm (succ)
open LeanProofs.IPRA.Signum (sg)
open LeanProofs.IPRA.AnalyticNumberTheory.Totatives (sg_lt sg_le)
open LeanProofs.IPRA.Foundations.MasterCertificate
  (entry entry_congr sequence sequence_length sequence_decode subst_entry subst_sequence)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open TerminalBorderingColumns
  (colourAt heightAt activeColour columnCount shorterHeight
    subst_colourAt subst_heightAt subst_activeColour subst_columnCount subst_shorterHeight)

open scoped Fm

set_option autoImplicit false
set_option maxHeartbeats 300000

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Include a reduced row ordinal, skipping the deleted position in an active fibre. -/
def restoreLocal (active x a : PTm n) : PTm n :=
  a + active * sg (monus (succ a) x)

/-- Compress a surviving original row ordinal back into the reduced fibre. -/
def deleteLocal (active x a : PTm n) : PTm n :=
  monus a (active * sg (monus a x))

ipra_subst restoreLocal [ConciseIPRA.PTm.subst_succ]
ipra_subst deleteLocal

def activeColumn (p j : PTm n) : PTm n := eqb (colourAt p j) (activeColour p)

ipra_subst activeColumn [subst_colourAt, subst_activeColour]

private def borderEntry (k active x C i : PTm n) : PTm n :=
  let b := sg (monus k i)
  b * restoreLocal active x (entry C i) + monus one b * x

ipra_subst borderEntry [subst_restoreLocal, subst_entry]

private def borderBody : PTm 2 :=
  borderEntry (fstT (var 1)) (fstT (sndT (var 1))) (fstT (sndT (sndT (var 1))))
    (sndT (sndT (sndT (var 1)))) (var 0)

/-- Lift a column by keeping its shorter prefix and restoring the eliminated row if needed. -/
def borderColumn (p w X C j : PTm n) : PTm n :=
  sequence borderBody (heightAt p j)
    (pairT (shorterHeight p w j) (pairT (activeColumn p j) (pairT (entry X j) C)))

ipra_subst borderColumn
  [subst_sequence, subst_heightAt, subst_shorterHeight, subst_activeColumn, subst_entry]

private theorem border_entry_at (p w X C j i : PTm n) (hi : Γ ⊢[PRAAx] lt i (heightAt p j)) :
    Γ ⊢[PRAAx] entry (borderColumn p w X C j) i ≐
      borderEntry (shorterHeight p w j) (activeColumn p j) (entry X j) C i := by
  let k := shorterHeight p w j
  let a := activeColumn p j
  let x := entry X j
  let pack := pairT k (pairT a (pairT x C))
  refine (sequence_decode borderBody hi (x := pack)).eqTrans ?_
  simp only [borderBody, inst2, subst_borderEntry, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  have t := snd_pair (Γ := Γ) k (pairT a (pairT x C))
  ipra_congr (borderEntry (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [fst_pair k (pairT a (pairT x C)), t.fstE, t.sndE.fstE, t.sndE.sndE, .eqRefl i]

theorem border_column_length (p w X C j : PTm n) :
    Γ ⊢[PRAAx] length (borderColumn p w X C j) ≐ heightAt p j :=
  sequence_length _ _ _

/-- Below the shortened height, the lifted word uses the original ordinal of the old row. -/
theorem border_column_prefix (p w X C j i : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (shorterHeight p w j)) :
    Γ ⊢[PRAAx] entry (borderColumn p w X C j) i ≐
      restoreLocal (activeColumn p j) (entry X j) (entry C i) := by
  have bound := le_congr (Γ := Γ) (.eqRefl _) (TerminalBorderingColumns.shorter_height_balance p w j)
    (le_add_right (shorterHeight p w j) (TerminalBorderingColumns.removed p w j))
  refine (border_entry_at p w X C j i (lt_of_lt_of_le hi bound)).eqTrans ?_
  unfold borderEntry
  have cut := sg_lt hi
  ipra_lc 𝔞(restoreLocal (activeColumn p j) (entry X j) (entry C i)) * natEq cut +
    𝔞(entry X j) * natEq ((congrMonus (.eqRefl one) cut).eqTrans (monus_self one))

/-- If the column gained a box, its last position contains the eliminated row. -/
theorem border_column_last (p w X C j : PTm n)
    (hi : Γ ⊢[PRAAx] lt (shorterHeight p w j) (heightAt p j)) :
    Γ ⊢[PRAAx] entry (borderColumn p w X C j) (shorterHeight p w j) ≐ entry X j := by
  refine (border_entry_at p w X C j (shorterHeight p w j) hi).eqTrans ?_
  unfold borderEntry
  have cut := sg_le (le_refl (Γ := Γ) (shorterHeight p w j))
  ipra_lc 𝔞(restoreLocal (activeColumn p j) (entry X j) (entry C (shorterHeight p w j))) * natEq cut +
    𝔞(entry X j) * natEq ((congrMonus (.eqRefl one) cut).eqTrans (monus_zero one))

private def unborderBody : PTm 2 :=
  deleteLocal (fstT (var 1)) (fstT (sndT (var 1)))
    (entry (sndT (sndT (var 1))) (var 0))

/-- Drop the last box if restored, and compress the ordinals of the surviving prefix. -/
def unborderColumn (p w X C j : PTm n) : PTm n :=
  sequence unborderBody (shorterHeight p w j) (pairT (activeColumn p j) (pairT (entry X j) C))

ipra_subst unborderColumn [subst_sequence, subst_shorterHeight, subst_activeColumn, subst_entry]

theorem unborder_column_length (p w X C j : PTm n) :
    Γ ⊢[PRAAx] length (unborderColumn p w X C j) ≐ shorterHeight p w j :=
  sequence_length _ _ _

theorem unborder_column_at (p w X C j i : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (shorterHeight p w j)) :
    Γ ⊢[PRAAx] entry (unborderColumn p w X C j) i ≐
      deleteLocal (activeColumn p j) (entry X j) (entry C i) := by
  let a := activeColumn p j
  let x := entry X j
  refine (sequence_decode unborderBody hi (x := pairT a (pairT x C))).eqTrans ?_
  simp only [unborderBody, inst2, subst_deleteLocal, subst_entry, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  have t := snd_pair (Γ := Γ) a (pairT x C)
  ipra_congr (deleteLocal (var 0) (var 1) (entry (var 2) (var 3)) : PTm 4)
    with [fst_pair a (pairT x C), t.fstE, t.sndE, .eqRefl i]

private def borderWordBody : PTm 2 :=
  borderColumn (fstT (var 1)) (fstT (sndT (var 1))) (fstT (sndT (sndT (var 1))))
    (entry (sndT (sndT (sndT (var 1)))) (var 0)) (var 0)

private def unborderWordBody : PTm 2 :=
  unborderColumn (fstT (var 1)) (fstT (sndT (var 1))) (fstT (sndT (sndT (var 1))))
    (entry (sndT (sndT (sndT (var 1)))) (var 0)) (var 0)

/-- Lift a complete sequence of reduced filling columns. -/
def borderFilling (p w X P : PTm n) : PTm n :=
  sequence borderWordBody (columnCount p) (pairT p (pairT w (pairT X P)))

/-- Recover the reduced columns of an original filling with the prescribed border. -/
def unborderFilling (p w X P : PTm n) : PTm n :=
  sequence unborderWordBody (columnCount p) (pairT p (pairT w (pairT X P)))

ipra_subst borderFilling [subst_sequence, subst_columnCount]
ipra_subst unborderFilling [subst_sequence, subst_columnCount]

theorem border_filling_at (p w X P j : PTm n) (hj : Γ ⊢[PRAAx] lt j (columnCount p)) :
    Γ ⊢[PRAAx] entry (borderFilling p w X P) j ≐ borderColumn p w X (entry P j) j := by
  refine (sequence_decode borderWordBody hj (x := pairT p (pairT w (pairT X P)))).eqTrans ?_
  simp only [borderWordBody, inst2, subst_borderColumn, subst_entry, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  have t := snd_pair (Γ := Γ) p (pairT w (pairT X P))
  ipra_congr (borderColumn (var 0) (var 1) (var 2) (entry (var 3) (var 4)) (var 4) : PTm 5)
    with [fst_pair p (pairT w (pairT X P)), t.fstE, t.sndE.fstE, t.sndE.sndE, .eqRefl j]

theorem unborder_filling_at (p w X P j : PTm n) (hj : Γ ⊢[PRAAx] lt j (columnCount p)) :
    Γ ⊢[PRAAx] entry (unborderFilling p w X P) j ≐ unborderColumn p w X (entry P j) j := by
  refine (sequence_decode unborderWordBody hj (x := pairT p (pairT w (pairT X P)))).eqTrans ?_
  simp only [unborderWordBody, inst2, subst_unborderColumn, subst_entry, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  have t := snd_pair (Γ := Γ) p (pairT w (pairT X P))
  ipra_congr (unborderColumn (var 0) (var 1) (var 2) (entry (var 3) (var 4)) (var 4) : PTm 5)
    with [fst_pair p (pairT w (pairT X P)), t.fstE, t.sndE.fstE, t.sndE.sndE, .eqRefl j]

theorem border_filling_prefix (p w X P j i : PTm n)
    (hj : Γ ⊢[PRAAx] lt j (columnCount p)) (hi : Γ ⊢[PRAAx] lt i (shorterHeight p w j)) :
    Γ ⊢[PRAAx] entry (entry (borderFilling p w X P) j) i ≐
      restoreLocal (activeColumn p j) (entry X j) (entry (entry P j) i) :=
  (entry_congr (border_filling_at p w X P j hj) (.eqRefl _)).eqTrans
    (border_column_prefix p w X (entry P j) j i hi)

theorem border_filling_last (p w X P j : PTm n)
    (hj : Γ ⊢[PRAAx] lt j (columnCount p)) (hi : Γ ⊢[PRAAx] lt (shorterHeight p w j) (heightAt p j)) :
    Γ ⊢[PRAAx] entry (entry (borderFilling p w X P) j) (shorterHeight p w j) ≐ entry X j :=
  (entry_congr (border_filling_at p w X P j hj) (.eqRefl _)).eqTrans
    (border_column_last p w X (entry P j) j hi)

theorem unborder_filling_entry (p w X P j i : PTm n)
    (hj : Γ ⊢[PRAAx] lt j (columnCount p)) (hi : Γ ⊢[PRAAx] lt i (shorterHeight p w j)) :
    Γ ⊢[PRAAx] entry (entry (unborderFilling p w X P) j) i ≐
      deleteLocal (activeColumn p j) (entry X j) (entry (entry P j) i) :=
  (entry_congr (unborder_filling_at p w X P j hj) (.eqRefl _)).eqTrans
    (unborder_column_at p w X (entry P j) j i hi)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalBorderingFillings
