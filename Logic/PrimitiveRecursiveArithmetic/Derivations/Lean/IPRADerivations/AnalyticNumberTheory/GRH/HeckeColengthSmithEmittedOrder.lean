import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColengthSmithExponentWord
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColengthSmithEliminationCanonical

/-! The original ordered deletion retains the previous minimum as a
common factor, so successive emitted Smith exponents are ordered. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithEmittedOrder

open_ipra exports
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthResidueOrderedMinor (orderedResidueMinor)
open HeckeColengthSmithCanonicalBit (smithCanonicalBit smith_canonical_bit_reflect)
open HeckeColengthSmithClearing (smithCrossClear)
open HeckeColengthSmithElimination (smithAdvance smithElimination smithStateField subst_smithStateField
  smith_state_field_at smith_elimination_succ)
open HeckeColengthSmithEliminationCanonical (stateCanonicalBit smith_elimination_canonical)
open HeckeColengthSmithEliminationWidth (smith_elimination_width)
open HeckeColengthSmithExponentWord (smithEmittedExponent smithExponentWord smith_exponent_word_at)
open HeckeColengthSmithMatrixMinimum (smithMatrixCells smithMatrixMinimum)
open HeckeColengthSmithNextMinimum (smith_next_matrix_minimum_ge)
open HeckeColengthSourceMinimum (minimumValuationPosition)

set_option autoImplicit false
set_option maxHeartbeats 820000

variable {k : ℕ} {Γ : List (Fm PTm k)}

private theorem state_field_congr {X Y : PTm k} (i : Fin 4) (eq : Γ ⊢[PRAAx] X ≐ Y) :
    Γ ⊢[PRAAx] smithStateField X i ≐ smithStateField Y i := by
  ipra_congr (smithStateField (var 0) i : PTm 1) with [eq] using [subst_smithStateField]

/-- The exact emitted minima are nondecreasing at successive live
positions in the original canonical matrix. -/
theorem smith_emitted_exponent_le_next (P C p H A n U i : PTm k)
    (hp : Γ ⊢[PRAAx] le one p) (hD : Γ ⊢[PRAAx] le one (width P))
    (precision : Γ ⊢[PRAAx] modulus P ≐ pw p H) (nextLive : Γ ⊢[PRAAx] lt (succ i) n)
    (reduced : Γ ⊢[PRAAx] smithCanonicalBit (modulus P) (width P) A n ≐ one) :
    Γ ⊢[PRAAx] le (entry (smithExponentWord P C p H A n U) i)
      (entry (smithExponentWord P C p H A n U) (succ i)) := by
  let state := smithElimination P C p H A n U i
  let M := smithStateField state 0
  let w := smithStateField state 1
  let m := pred w
  let e := smithStateField state 2
  let V := smithStateField state 3
  let Q := modulus P
  let d := width P
  let w' := succ m
  let s := minimumValuationPosition p H d (smithMatrixCells M w') (w'*w')
  let a := quo s d
  let r := quo a w'
  let c := rem a w'
  let X := smithCrossClear P C M r c w'
  let R := orderedResidueMinor X m r c
  let next := smithAdvance P C p H M m e V
  let actual := smithElimination P C p H A n U (succ i)
  have currentLive : Γ ⊢[PRAAx] lt i n := lt_of_lt_of_le (Order.lt_succ_of_le (le_refl i)) (le_of_lt nextLive)
  have size := smith_elimination_width (Γ := Γ) P C p H A n U i
  have sizeM := (congrPred size).eqTrans (monus_succ n i).eqSymm
  have positive : Γ ⊢[PRAAx] le one w :=
    le_congr (.eqRefl one) (size.eqTrans (Common.monus_succ_of_lt currentLive)).eqSymm
      (Order.succ_le_succ (zero_le (monus n (succ i))))
  have mh : Γ ⊢[PRAAx] le one m :=
    le_congr (.eqRefl one) (sizeM.eqTrans (Common.monus_succ_of_lt nextLive)).eqSymm
      (Order.succ_le_succ (zero_le (monus n (succ (succ i)))))
  have expand := Common.pos_of_one_le positive
  have canon := smith_elimination_canonical P C p H A n U i hp hD precision (le_of_lt currentLive) reduced
  have larger : Γ ⊢[PRAAx] stateCanonicalBit P state ≐ smithCanonicalBit Q d M w' := by
    unfold stateCanonicalBit
    ipra_congr (smithCanonicalBit (var 0) (var 1) (var 2) (var 3) : PTm 4)
      with [.eqRefl Q, .eqRefl d, .eqRefl M, expand]
  have report := (smith_canonical_bit_reflect Q d M w').iffMp (larger.eqSymm.eqTrans canon)
  have ordered := smith_next_matrix_minimum_ge P C p H M m hp hD precision mh report
  have advance := smith_elimination_succ (Γ := Γ) P C p H A n U i
  have mat : Γ ⊢[PRAAx] smithStateField actual 0 ≐ R :=
    (state_field_congr 0 advance).eqTrans (smith_state_field_at R m _ _ 0)
  have len : Γ ⊢[PRAAx] smithStateField actual 1 ≐ m :=
    (state_field_congr 1 advance).eqTrans (smith_state_field_at R m _ _ 1)
  have first : Γ ⊢[PRAAx] smithEmittedExponent P C p H A n U i ≐ smithMatrixMinimum p H d M w' := by
    change Γ ⊢[PRAAx] smithMatrixMinimum p H d M w ≐ smithMatrixMinimum p H d M w'
    ipra_congr (smithMatrixMinimum (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
      with [.eqRefl p, .eqRefl H, .eqRefl d, .eqRefl M, expand]
  have second : Γ ⊢[PRAAx] smithEmittedExponent P C p H A n U (succ i) ≐ smithMatrixMinimum p H d R m := by
    change Γ ⊢[PRAAx] smithMatrixMinimum p H d (smithStateField actual 0) (smithStateField actual 1) ≐
      smithMatrixMinimum p H d R m
    ipra_congr (smithMatrixMinimum (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
      with [.eqRefl p, .eqRefl H, .eqRefl d, mat, len]
  exact le_congr ((smith_exponent_word_at P C p H A n U i currentLive).eqTrans first).eqSymm
    ((smith_exponent_word_at P C p H A n U (succ i) nextLive).eqTrans second).eqSymm ordered

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithEmittedOrder
