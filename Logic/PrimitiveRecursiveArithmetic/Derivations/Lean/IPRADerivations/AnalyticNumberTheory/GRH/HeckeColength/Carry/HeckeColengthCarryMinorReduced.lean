import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Carry.HeckeColengthCarryMinor
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Carry.HeckeColengthPrescribedPivot

/-!
# Reduced coordinates of the carried Hecke minor

The ordered deletion uses only nonpivot rows. Their final shear entries
are reduced by the residue sum itself, so the next pivot can use them
without any bounds on the input matrix.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthCarryMinorReduced

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open PacketLanguage (primeCode)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Foundations.RuntimePermutationDeletion (slot slot_bound slot_different)
open HeckeColengthCarryPrefixCells (carry_shear_nonpivot_cell_at)
open HeckeColengthCarryScale (scaledCarryTable subst_scaledCarryTable scaled_carry_nonpivot_at)
open HeckeColengthIrreducibleSearch (firstMonicIrreducibleWord)
open HeckeColengthMonicTensor (monicProductWord)
open HeckeColengthMonicWordLift (prescribedMonicWord)
open HeckeColengthNormalizedColumn (divisibleSourceColumn)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable)
open HeckeColengthPivotMatrix (sourceColumn subst_sourceColumn source_column_at)
open HeckeColengthPivotSelection (choosePivot subst_choosePivot carryColumn)
open HeckeColengthPrescribedPivot (monic_prescribed_source_pivot_live)
open HeckeColengthRawPivotUnitReading (raw_packet_modulus_positive)
open HeckeColengthResidueAdd (sum_vector_at)
open HeckeColengthResidueAlgebra (productVector)
open HeckeColengthResidueOrderedMinor (orderedResidueMinor subst_orderedResidueMinor ordered_residue_minor_cell_at)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor)

set_option autoImplicit false
set_option maxHeartbeats 500000

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- Every live digit of the actual ordered carried minor is a canonical
residue, irrespective of the coordinates of the matrix before the carry. -/
theorem ordered_carry_minor_coordinate_reduced (P C A a m c i j l : PTm k)
    (hq : Γ ⊢[PRAAx] le one (modulus P))
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) (hl : Γ ⊢[PRAAx] lt l (width P)) :
    let n := succ m
    let p := choosePivot P C (sourceColumn A n c) n
    let B := scaledCarryTable P C A a n c
    (Γ ⊢[PRAAx] lt p n) →
    (Γ ⊢[PRAAx] lt (entry (cell (orderedResidueMinor B m p c) i j) l) (modulus P)) := by
  intro n p B hp
  let r := slot p i
  let s := slot c j
  have hr := slot_bound m p i hi
  have hs := slot_bound m c j hj
  have away := slot_different (Γ := Γ) p i
  have deleted := ordered_residue_minor_cell_at B m p c i j hi hj
  have scale := scaled_carry_nonpivot_at P C A a n c r s hr hs away
  have shear := carry_shear_nonpivot_cell_at P C A a n c r s hp hr hs away
  have digitEq := entry_congr (deleted.eqTrans (scale.eqTrans shear)) (.eqRefl l)
  let K := cell (carryColumn P C A a n c) r p
  let Y := productVector (modulus P) (productTable P C) (width P) K (cell A p s)
  have reduced := sum_vector_at (modulus P) (width P) (cell A r s) Y l hl
  exact lt_congr (digitEq.eqTrans reduced).eqSymm (.eqRefl _) (rem_lt _ _ hq)

/-- In any surviving column, the exact carried minor satisfies the
normalized pivot search's reduced-coordinate requirement. -/
theorem ordered_carry_source_column_reduced (P C A a m c j : PTm k)
    (hq : Γ ⊢[PRAAx] le one (modulus P)) (hj : Γ ⊢[PRAAx] lt j m) :
    let n := succ m
    let p := choosePivot P C (sourceColumn A n c) n
    let B := scaledCarryTable P C A a n c
    let M := orderedResidueMinor B m p c
    (Γ ⊢[PRAAx] lt p n) →
    (Γ ⊢[PRAAx] divisibleSourceColumn (modulus P) (width P) one (sourceColumn M m j) m) := by
  intro n p B M hp
  refine .allI (.impI (.allI (.impI ?_)))
  let P' := Syn.shift (Syn.shift P)
  let C' := Syn.shift (Syn.shift C)
  let A' := Syn.shift (Syn.shift A)
  let a' := Syn.shift (Syn.shift a)
  let m' := Syn.shift (Syn.shift m)
  let c' := Syn.shift (Syn.shift c)
  let j' := Syn.shift (Syn.shift j)
  let n' := succ m'
  let p' := choosePivot P' C' (sourceColumn A' n' c') n'
  let B' := scaledCarryTable P' C' A' a' n' c'
  let M' := orderedResidueMinor B' m' p' c'
  let i : PTm (k+2) := var 1
  let l : PTm (k+2) := var 0
  let Δ := lt l (Syn.shift (Syn.shift (width P))) :: (lt (var 0) (Syn.shift m) :: Γ.map Fm.shift).map Fm.shift
  have hi : Δ ⊢[PRAAx] lt i m' := by
    have raw : Δ ⊢[PRAAx] (lt (var 0) (Syn.shift m)).shift := Prf.hyp0.wk
    simpa only [i, m', Fm.shift, Syn.shift, subst_lt, Syn.subst_var, Fin.succ_zero_eq_one] using raw
  have hl : Δ ⊢[PRAAx] lt l (width P') := by
    simpa only [Δ, l, P', Syn.shift, width, subst_fstT, subst_sndT] using
      (Prf.hyp0 : Δ ⊢[PRAAx] lt l (Syn.shift (Syn.shift (width P))))
  have hj' : Δ ⊢[PRAAx] lt j' m' := by
    simpa only [Δ, List.map_cons, j', m'] using (Order.shift_lt (Order.shift_lt hj)).wk.wk
  have hq' : Δ ⊢[PRAAx] le one (modulus P') := by
    simpa only [Δ, List.map_cons, P', Syn.shift, modulus, subst_fstT, subst_sndT] using
      (Order.shift_one_le (Order.shift_one_le hq)).wk.wk
  have hp' : Δ ⊢[PRAAx] lt p' n' := by
    simpa only [Δ, List.map_cons, n', p', P', C', A', m', c', p, n, Syn.shift, subst_choosePivot,
      subst_sourceColumn, ConciseIPRA.PTm.subst_succ] using (Order.shift_lt (Order.shift_lt hp)).wk.wk
  let X := entry (entry (sourceColumn M' m' j') i) l
  have read : Δ ⊢[PRAAx] X ≐ entry (cell M' i j') l :=
    entry_congr (source_column_at M' m' j' i hi) (.eqRefl l)
  have bound := lt_congr read.eqSymm (.eqRefl _)
    (ordered_carry_minor_coordinate_reduced P' C' A' a' m' c' i j' l hq' hi hj' hl hp')
  simpa only [Δ, X, i, l, P', C', A', a', m', c', j', n', p', B', M', n, p, B, M, Syn.shift,
    subst_entry, subst_sourceColumn, subst_scaledCarryTable, subst_orderedResidueMinor, subst_choosePivot,
    modulus, width, subst_fstT, subst_sndT, Syn.subst_var, Fin.succ_zero_eq_one, one,
    ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] using
      Prf.andI bound (rem_one X)

/-- The preserved residue coordinates allow the original pivot search
at the next stage on the literal smaller determinant. -/
theorem monic_prescribed_ordered_carry_pivot_live (p D S A a m c j H : PTm k)
    (hpc : Γ ⊢[PRAAx] le one (ap1 primeCode p)) (hD : Γ ⊢[PRAAx] le one D)
    (found : Γ ⊢[PRAAx] lt (firstMonicIrreducibleWord p D) (pw p D)) (hj : Γ ⊢[PRAAx] lt j m) :
    let q := pw p (succ H)
    let C := monicProductWord q D (prescribedMonicWord p (succ H) D)
    let P := rawPacketFromTensor q D C S
    let n := succ m
    let r := choosePivot P C (sourceColumn A n c) n
    let B := scaledCarryTable P C A a n c
    let M := orderedResidueMinor B m r c
    (Γ ⊢[PRAAx] lt r n) →
    (Γ ⊢[PRAAx] lt (choosePivot P C (sourceColumn M m j) m) m) := by
  intro q C P n r B M live
  have hp : Γ ⊢[PRAAx] le two p := (prime_of_test hpc).andE₁
  have qPos : Γ ⊢[PRAAx] le one q := pw_one_le (le_trans le_one_two hp) (succ H)
  have hq := raw_packet_modulus_positive q D C S qPos
  have hm : Γ ⊢[PRAAx] le one m := le_trans (Order.succ_le_succ (zero_le j)) hj
  exact monic_prescribed_source_pivot_live p D S M j m H hpc hD hm found
    (ordered_carry_source_column_reduced P C A a m c j hq hj live)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthCarryMinorReduced
