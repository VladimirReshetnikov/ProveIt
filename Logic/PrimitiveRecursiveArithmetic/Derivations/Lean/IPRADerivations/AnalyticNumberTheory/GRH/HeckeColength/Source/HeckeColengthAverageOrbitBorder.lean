import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Source.HeckeColengthAverageOrbitRankSearch
import IPRADerivations.Foundations.RuntimeWordAppend

/-! Append one original tensor row and one original orbit column to a
literal selected minor, preserving the order of its prior coordinates. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthAverageOrbitBorder

open_ipra exports
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Foundations.RuntimeWordAppend (append power_positive positive_form divide_spec divide_unique
  append_bound digit_before digit_new)
open HeckeColengthAverageMomentWeight (momentProfile)
open HeckeColengthAverageOrbitMinorSearch (orbitMinorRows orbitMinorColumns orbitMinorSearchBound orbitMinorCandidateDet)
open HeckeColengthAverageOrbitRankSearch (orbitRank orbit_minor_zero_above_computed_rank)
open HeckeColengthExponentWords (exponentCount)
open HeckeColengthSelectedDeterminant (residueWordVector residue_word_vector_at)
open TerminalRowMultiplicity (subst_digitRows)

set_option autoImplicit false
set_option maxHeartbeats 480000

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- The old row and column words are retained as the low digits and the
new source addresses are appended at their next radix places. -/
def orbitBorderWord (K d n w i j : PTm k) : PTm k :=
  let s := pw K d
  let u := s*exponentCount (momentProfile K d)
  let q := pw s n
  pw s (succ n) * append u n (quo w q) j + append s n (rem w q) i

/-- Read the actual two sections of the new candidate and prove it is
within the existing search horizon for the next dimension. -/
theorem orbit_border_word_layout (K d n w i j : PTm k)
    (hw : Γ ⊢[PRAAx] lt w (orbitMinorSearchBound K d n))
    (hi : Γ ⊢[PRAAx] lt i (pw K d))
    (hj : Γ ⊢[PRAAx] lt j (pw K d * exponentCount (momentProfile K d))) :
    let s := pw K d
    let u := s*exponentCount (momentProfile K d)
    let q := pw s n
    let w' := orbitBorderWord K d n w i j
    Γ ⊢[PRAAx] (lt w' (orbitMinorSearchBound K d (succ n))) ⋏
      (orbitMinorRows K d (succ n) w' ≐ residueWordVector s (succ n) (append s n (rem w q) i)) ⋏
      (orbitMinorColumns K d (succ n) w' ≐ residueWordVector u (succ n) (append u n (quo w q) j)) := by
  intro s u q w'
  let oldRows := rem w q
  let oldCols := quo w q
  let rows := append s n oldRows i
  let cols := append u n oldCols j
  let q' := pw s (succ n)
  have hs : Γ ⊢[PRAAx] le one s := le_trans (Order.succ_le_succ (zero_le i)) hi
  have hq := power_positive s n hs
  have hq' := power_positive s (succ n) hs
  have rowBound : Γ ⊢[PRAAx] lt oldRows (pw s n) := (divide_spec q w hq).andE₂
  have colBound : Γ ⊢[PRAAx] lt oldCols (pw u n) := Division.quo_lt_of_lt_mul (positive_form q hq) hw
  have newRowBound := append_bound s n oldRows i rowBound hi
  have newColBound := append_bound u n oldCols j colBound hj
  have addr : Γ ⊢[PRAAx] cols*q'+rows ≐ w' := congrAdd (mul_comm _ _) (.eqRefl rows)
  have live := lt_congr addr (.eqRefl (pw u (succ n)*q')) (Order.mul_add_lt_mul newColBound newRowBound)
  have bound : Γ ⊢[PRAAx] lt w' (orbitMinorSearchBound K d (succ n)) :=
    lt_congr (.eqRefl w') (mul_comm _ _) live
  have read := divide_unique q' w' cols rows hq' (.eqRefl w') newRowBound
  have readRows : Γ ⊢[PRAAx] orbitMinorRows K d (succ n) w' ≐ residueWordVector s (succ n) rows := by
    change Γ ⊢[PRAAx] residueWordVector s (succ n) (rem w' q') ≐ residueWordVector s (succ n) rows
    ipra_congr (residueWordVector (var 0) (var 1) (var 2) : PTm 3)
      with [.eqRefl s, .eqRefl (succ n), read.andE₂]
      using [residueWordVector, subst_digitRows]
  have readCols : Γ ⊢[PRAAx] orbitMinorColumns K d (succ n) w' ≐ residueWordVector u (succ n) cols := by
    change Γ ⊢[PRAAx] residueWordVector u (succ n) (quo w' q') ≐ residueWordVector u (succ n) cols
    ipra_congr (residueWordVector (var 0) (var 1) (var 2) : PTm 3)
      with [.eqRefl u, .eqRefl (succ n), read.andE₁]
      using [residueWordVector, subst_digitRows]
  exact .andI bound (.andI readRows readCols)

/-- All original row and column addresses are unchanged in the actual
inflated candidate, in their original positions. -/
theorem orbit_border_prefix_at (K d n w i j l : PTm k)
    (hw : Γ ⊢[PRAAx] lt w (orbitMinorSearchBound K d n))
    (hi : Γ ⊢[PRAAx] lt i (pw K d))
    (hj : Γ ⊢[PRAAx] lt j (pw K d * exponentCount (momentProfile K d)))
    (hl : Γ ⊢[PRAAx] lt l n) :
    let w' := orbitBorderWord K d n w i j
    Γ ⊢[PRAAx] (entry (orbitMinorRows K d (succ n) w') l ≐ entry (orbitMinorRows K d n w) l) ⋏
      (entry (orbitMinorColumns K d (succ n) w') l ≐ entry (orbitMinorColumns K d n w) l) := by
  intro w'
  let s := pw K d
  let u := s*exponentCount (momentProfile K d)
  let q := pw s n
  have read := orbit_border_word_layout K d n w i j hw hi hj
  have live := lt_of_lt_of_le hl (le_succ_self n)
  have hs : Γ ⊢[PRAAx] le one s := le_trans (Order.succ_le_succ (zero_le i)) hi
  have hu : Γ ⊢[PRAAx] le one u := le_trans (Order.succ_le_succ (zero_le j)) hj
  refine .andI ((entry_congr read.andE₂.andE₁ (.eqRefl l)).eqTrans ?_)
    ((entry_congr read.andE₂.andE₂ (.eqRefl l)).eqTrans ?_)
  · exact (residue_word_vector_at s (succ n) (append s n (rem w q) i) l live).eqTrans
      ((digit_before s n (rem w q) i l hs hl).eqTrans (residue_word_vector_at s n (rem w q) l hl).eqSymm)
  · exact (residue_word_vector_at u (succ n) (append u n (quo w q) j) l live).eqTrans
      ((digit_before u n (quo w q) j l hu hl).eqTrans (residue_word_vector_at u n (quo w q) l hl).eqSymm)

/-- The final row and column decode to precisely the appended source
addresses. -/
theorem orbit_border_last_at (K d n w i j : PTm k)
    (hw : Γ ⊢[PRAAx] lt w (orbitMinorSearchBound K d n))
    (hi : Γ ⊢[PRAAx] lt i (pw K d))
    (hj : Γ ⊢[PRAAx] lt j (pw K d * exponentCount (momentProfile K d))) :
    let w' := orbitBorderWord K d n w i j
    Γ ⊢[PRAAx] (entry (orbitMinorRows K d (succ n) w') n ≐ i) ⋏
      (entry (orbitMinorColumns K d (succ n) w') n ≐ j) := by
  intro w'
  let s := pw K d
  let u := s*exponentCount (momentProfile K d)
  let q := pw s n
  have read := orbit_border_word_layout K d n w i j hw hi hj
  have live : Γ ⊢[PRAAx] lt n (succ n) := Order.lt_succ_of_le (le_refl n)
  have hs : Γ ⊢[PRAAx] le one s := le_trans (Order.succ_le_succ (zero_le i)) hi
  have hu : Γ ⊢[PRAAx] le one u := le_trans (Order.succ_le_succ (zero_le j)) hj
  have hq := power_positive s n hs
  have rowBound : Γ ⊢[PRAAx] lt (rem w q) (pw s n) := (divide_spec q w hq).andE₂
  have colBound : Γ ⊢[PRAAx] lt (quo w q) (pw u n) := Division.quo_lt_of_lt_mul (positive_form q hq) hw
  refine .andI ((entry_congr read.andE₂.andE₁ (.eqRefl n)).eqTrans ?_)
    ((entry_congr read.andE₂.andE₂ (.eqRefl n)).eqTrans ?_)
  · exact (residue_word_vector_at s (succ n) (append s n (rem w q) i) n live).eqTrans
      (digit_new s n (rem w q) i hs rowBound hi)
  · exact (residue_word_vector_at u (succ n) (append u n (quo w q) j) n live).eqTrans
      (digit_new u n (quo w q) j hu colBound hj)

/-- Below the ambient dimension the added border of the actual
rank-selected orbit minor has zero determinant at its working precision. -/
theorem orbit_border_determinant_zero (R T K d a r t B w i j : PTm k)
    (hi : Γ ⊢[PRAAx] lt i (pw K d))
    (hj : Γ ⊢[PRAAx] lt j (pw K d * exponentCount (momentProfile K d))) :
    let n := orbitRank R T K d a r t B
    (Γ ⊢[PRAAx] lt w (orbitMinorSearchBound K d n)) → (Γ ⊢[PRAAx] lt n B) →
    (Γ ⊢[PRAAx] orbitMinorCandidateDet R T K d a r t (succ n) (orbitBorderWord K d n w i j) ≐ zero) := by
  intro n hw hn
  exact orbit_minor_zero_above_computed_rank R T K d a r t B (succ n) (orbitBorderWord K d n w i j)
    (Order.lt_succ_of_le (le_refl n)) hn (orbit_border_word_layout K d n w i j hw hi hj).andE₁

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthAverageOrbitBorder
