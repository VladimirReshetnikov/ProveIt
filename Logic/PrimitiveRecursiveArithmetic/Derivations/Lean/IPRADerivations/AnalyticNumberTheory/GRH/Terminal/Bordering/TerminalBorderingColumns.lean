import IPRADerivations.Foundations.RuntimePermutationWords

/-!
# Shorten the source columns for one bordering exponent

For every positive height, count the columns of the eliminated row's
colour. Shorten the first prescribed number of those columns in their
original order. The old height equals the returned height plus its
single removal bit.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalBorderingColumns

open_ipra exports
open LeanProofs.ConciseIPRA.PTm (succ)
open LeanProofs.IPRA.Signum (sg sg_zero)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry entry_congr sequence sequence_decode sequence_length subst_entry subst_sequence)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)

open scoped Fm

set_option autoImplicit false
set_option maxHeartbeats 180000

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Column colours and heights, the active colour, and the two ordinal bounds. -/
def inputs (C H t N L : PTm n) : PTm n :=
  pairT (pairT C H) (pairT t (pairT N L))

def colourAt (p j : PTm n) : PTm n := entry (fstT (fstT p)) j
def heightAt (p j : PTm n) : PTm n := entry (sndT (fstT p)) j
def activeColour (p : PTm n) : PTm n := fstT (sndT p)
def columnCount (p : PTm n) : PTm n := fstT (sndT (sndT p))
def heightBound (p : PTm n) : PTm n := sndT (sndT (sndT p))

/-- Exponents have digits at most the number of columns. -/
def exponentRadix (p : PTm n) : PTm n := succ (succ (columnCount p))
def exponentDigit (p w i : PTm n) : PTm n := digit (exponentRadix p) w i

ipra_subst inputs
ipra_subst colourAt [subst_entry, subst_fstT]
ipra_subst heightAt [subst_entry, subst_sndT, subst_fstT]
ipra_subst activeColour [subst_fstT, subst_sndT]
ipra_subst columnCount [subst_fstT, subst_sndT]
ipra_subst heightBound [subst_sndT]
ipra_subst exponentRadix [subst_columnCount, ConciseIPRA.PTm.subst_succ]
ipra_subst exponentDigit [subst_digit, subst_exponentRadix]

private theorem head_at (C H t N L : PTm n) :
    Γ ⊢[PRAAx] fstT (inputs C H t N L) ≐ pairT C H :=
  fst_pair _ _

private theorem tail_at (C H t N L : PTm n) :
    Γ ⊢[PRAAx] sndT (inputs C H t N L) ≐ pairT t (pairT N L) :=
  snd_pair _ _

theorem input_colour_at (C H t N L j : PTm n) :
    Γ ⊢[PRAAx] colourAt (inputs C H t N L) j ≐ entry C j :=
  entry_congr (head_at C H t N L).fstE (.eqRefl _)

theorem input_height_at (C H t N L j : PTm n) :
    Γ ⊢[PRAAx] heightAt (inputs C H t N L) j ≐ entry H j :=
  entry_congr (head_at C H t N L).sndE (.eqRefl _)

theorem input_active_colour (C H t N L : PTm n) :
    Γ ⊢[PRAAx] activeColour (inputs C H t N L) ≐ t :=
  (tail_at C H t N L).fstE

theorem input_column_count (C H t N L : PTm n) :
    Γ ⊢[PRAAx] columnCount (inputs C H t N L) ≐ N :=
  (tail_at C H t N L).sndE.fstE

theorem input_height_bound (C H t N L : PTm n) :
    Γ ⊢[PRAAx] heightBound (inputs C H t N L) ≐ L :=
  (tail_at C H t N L).sndE.sndE

/-- A hit is a column of the active colour at exactly the requested height. -/
def heightHit (p h j : PTm n) : PTm n :=
  eqb (colourAt p j) (activeColour p) * eqb (heightAt p j) h

private def heightHitBody : PTm 2 :=
  heightHit (fstT (var 1)) (sndT (var 1)) (var 0)

/-- Count the hits among the first `j` columns. -/
def heightCount (p h j : PTm n) : PTm n := ap2 (sumF heightHitBody) j (pairT p h)

ipra_subst heightHit [subst_colourAt, subst_activeColour, subst_heightAt]
ipra_subst heightCount [subst_ap2, subst_pairT]

theorem height_hit_body_at (p h j : PTm n) :
    Γ ⊢[PRAAx] inst2 heightHitBody j (pairT p h) ≐ heightHit p h j := by
  simp only [heightHitBody, inst2, subst_heightHit, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_congr (heightHit (var 0) (var 1) (var 2) : PTm 3)
    with [fst_pair p h, snd_pair p h, .eqRefl j]

theorem height_count_zero (p h : PTm n) :
    Γ ⊢[PRAAx] heightCount p h zero ≐ zero :=
  sum_zero _ _

theorem height_count_succ (p h j : PTm n) :
    Γ ⊢[PRAAx] heightCount p h (succ j) ≐ heightCount p h j + heightHit p h j :=
  (sum_succ' heightHitBody j (pairT p h)).eqTrans
    (congrAdd (.eqRefl _) (height_hit_body_at p h j))

/-- At each positive height choose the first prescribed number of matching columns. -/
def removed (p w j : PTm n) : PTm n :=
  let h := heightAt p j
  (sg h * eqb (colourAt p j) (activeColour p)) *
    sg (monus (exponentDigit p w (monus h one)) (heightCount p h j))

def shorterHeight (p w j : PTm n) : PTm n := monus (heightAt p j) (removed p w j)

ipra_subst removed [subst_heightAt, subst_colourAt, subst_activeColour, subst_exponentDigit, subst_heightCount]
ipra_subst shorterHeight [subst_heightAt, subst_removed]

theorem removed_le_one (p w j : PTm n) : Γ ⊢[PRAAx] le (removed p w j) one := by
  unfold removed
  exact le_congr (.eqRefl _) ((congrMul (one_mul one) (.eqRefl _)).eqTrans (one_mul one))
    (Common.mul_le_mul
      (Common.mul_le_mul (Common.sg_le_one _) (Common.eqb_le_one _ _)) (Common.sg_le_one _))

theorem removed_le_height (p w j : PTm n) : Γ ⊢[PRAAx] le (removed p w j) (heightAt p j) := by
  refine .orE (zero_or_succ (heightAt p j)) ?_ ?_
  · have hz : ((heightAt p j ≐ zero) :: Γ) ⊢[PRAAx] removed p w j ≐ zero :=
      mul_eq_zero_of_left (mul_eq_zero_of_left
      ((Common.congrSg Prf.hyp0).eqTrans sg_zero))
    exact le_congr hz.eqSymm Prf.hyp0.eqSymm (le_refl zero)
  · exact le_trans (removed_le_one p w j)
      (le_congr (.eqRefl _) Prf.hyp0.eqSymm (Common.one_le_succ _))

/-- The literal arithmetic preserves the column height apart from its one removed box. -/
theorem shorter_height_balance (p w j : PTm n) :
    Γ ⊢[PRAAx] shorterHeight p w j + removed p w j ≐ heightAt p j :=
  (add_comm _ _).eqTrans (eq_add_of_le (removed_le_height p w j)).eqSymm

private def shorterBody : PTm 2 :=
  shorterHeight (fstT (var 1)) (sndT (var 1)) (var 0)

/-- The shortened height profile, in exactly the original column order. -/
def shorterHeights (p w : PTm n) : PTm n :=
  sequence shorterBody (columnCount p) (pairT p w)

ipra_subst shorterHeights [subst_sequence, subst_columnCount, subst_pairT]

/-- A shortened height profile has the canonical sequence form at the
specified column count. -/
theorem shorter_heights_sequence (p w N : PTm n) (hN : Γ ⊢[PRAAx] columnCount p ≐ N) :
    ∃ F : PTm 2, ∃ x : PTm n, Γ ⊢[PRAAx] shorterHeights p w ≐ sequence F N x := by
  refine ⟨shorterBody, pairT p w, ?_⟩
  unfold shorterHeights
  ipra_congr (sequence shorterBody (var 0) (var 1) : PTm 2) with [hN, .eqRefl _]

theorem shorter_heights_length (p w : PTm n) :
    Γ ⊢[PRAAx] length (shorterHeights p w) ≐ columnCount p :=
  sequence_length _ _ _

theorem shorter_height_at (p w j : PTm n) (hj : Γ ⊢[PRAAx] lt j (columnCount p)) :
    Γ ⊢[PRAAx] entry (shorterHeights p w) j ≐ shorterHeight p w j := by
  refine (sequence_decode shorterBody (x := pairT p w) hj).eqTrans ?_
  simp only [shorterBody, inst2, subst_shorterHeight, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_congr (shorterHeight (var 0) (var 1) (var 2) : PTm 3)
    with [fst_pair p w, snd_pair p w, .eqRefl j]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalBorderingColumns
