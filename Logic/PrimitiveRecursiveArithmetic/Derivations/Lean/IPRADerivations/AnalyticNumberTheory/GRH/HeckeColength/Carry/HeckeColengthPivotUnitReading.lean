import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Carry.HeckeColengthPivotIdentity
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueUnitLaws

/-!
# The pivot determinant at the checked residue unit

The pivot identity uses three multiplication steps involving the packed
unit and its scaled copy. The elementary-vector certificate supplies
both left steps. Pulling the scalar through the residue contraction
supplies the remaining step.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthPivotUnitReading

open_ipra exports
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit)
open HeckeColengthPackedMinor
  (modulus width order unitWord augmentedCell subst_augmentedCell augmented_cell_at
    augmented_coordinate_identity identityCoordinate)
open HeckeColengthPackedProducts (productTable subst_productTable)
open HeckeColengthPivotIdentity (pivot_determinant_coordinate)
open HeckeColengthPivotMatrix (unitVector pivotMatrix)
open HeckeColengthQuotientWitness (scaledUnit)
open HeckeColengthResidueAlgebra
  (productVector subst_productVector product_vector_at packed_vectors_eq_of_entries)
open HeckeColengthResidueDeterminant (residueDeterminant)
open HeckeColengthResidueUnitLaws (certified_left_unit_at)
open HeckeColengthResidueUnitSearch
  (unitBit subst_unitBit residueUnitWord residue_unit_word_accepted)
open HeckeColengthSelectedDeterminant (residueWordVector residue_word_vector_at)
open TerminalJetResidueProducts (product_coordinate_scale_left scaledCoordinates)

set_option autoImplicit false
set_option maxHeartbeats 560000

variable {k : ℕ} {Γ : List (Fm PTm k)}

private theorem scaled_unit_at (P a l : PTm k) (hl : Γ ⊢[PRAAx] lt l (width P)) :
    Γ ⊢[PRAAx] entry (scaledUnit P a) l ≐ rem (a * entry (unitVector P) l) (modulus P) := by
  refine (augmented_cell_at P a zero (order P) l hl).eqTrans
    ((augmented_coordinate_identity P a zero (order P) l (le_refl _)).eqTrans ?_)
  unfold identityCoordinate
  have bit : Γ ⊢[PRAAx] eqb zero (monus (order P) (order P)) ≐ one :=
    eqb_of_eq (monus_self (order P)).eqSymm
  apply congrAp2 remF _ (.eqRefl _)
  exact congrMul ((congrMul bit (.eqRefl a)).eqTrans (one_mul a))
    (residue_word_vector_at (modulus P) (width P) (unitWord P) l hl).eqSymm

private theorem unit_at (P l : PTm k) (hl : Γ ⊢[PRAAx] lt l (width P)) :
    Γ ⊢[PRAAx] entry (unitVector P) l ≐ rem (quo (unitWord P) (pw (modulus P) l)) (modulus P) :=
  residue_word_vector_at (modulus P) (width P) (unitWord P) l hl

private theorem rem_canonical {a b q : PTm k} (hq : Γ ⊢[PRAAx] le one q)
    (h : Γ ⊢[PRAAx] a ≐ rem b q) : Γ ⊢[PRAAx] rem a q ≐ a :=
  (rem_eq_of_eq_rem (Common.pos_of_one_le hq) h).eqTrans h.eqSymm

private theorem left_fixed (P C B : PTm k) (hq : Γ ⊢[PRAAx] le one (modulus P))
    (h : Γ ⊢[PRAAx] unitBit P C (unitWord P) ≐ one)
    (hB : ∃ (g : PTm 2) (y : PTm k), B = sequence g (width P) y)
    (hRem : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift (width P)) ⟶
      rem (entry (Syn.shift B) (var 0)) (Syn.shift (modulus P)) ≐ entry (Syn.shift B) (var 0))) :
    Γ ⊢[PRAAx] productVector (modulus P) (productTable P C) (width P) (unitVector P) B ≐ B := by
  refine packed_vectors_eq_of_entries (width P) _ B ⟨_, _, rfl⟩ hB (.allI (.impI ?_))
  let Δ := lt (var 0) (Syn.shift (width P)) :: Γ.map Fm.shift
  let P' := Syn.shift P
  let C' := Syn.shift C
  let B' := Syn.shift B
  have hq' : Δ ⊢[PRAAx] le one (modulus P') := by
    simpa [Δ, P', Fm.shift, Syn.shift] using hq.shift.wk
  have h' : Δ ⊢[PRAAx] unitBit P' C' (unitWord P') ≐ one := by
    simpa only [Δ, P', C', Fm.shift, Fm.subst_eq, Syn.shift, subst_unitBit, subst_sndT,
      ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] using h.shift.wk
  have live : Δ ⊢[PRAAx] lt (var 0) (width P') := by
    simpa only [Δ, P', Syn.shift, subst_fstT, subst_sndT] using
      (Prf.hyp0 : Δ ⊢[PRAAx] lt (var 0) (Syn.shift (width P)))
  have hRem' : Δ ⊢[PRAAx] rem (entry B' (var 0)) (modulus P') ≐ entry B' (var 0) := by
    simpa only [Δ, B', P', Syn.shift, subst_fstT] using hRem.allOpen.wk.impE Prf.hyp0
  have eq := (certified_left_unit_at P' C' (unitWord P') B' (var 0) hq' h' live).eqTrans hRem'
  simpa only [Δ, P', C', B', Syn.shift, subst_productVector, subst_productTable, subst_fstT,
    subst_sndT, residueWordVector, TerminalRowMultiplicity.subst_digitRows] using eq

/-- The packed word accepted by the certificate squares to itself
under the program that multiplies two complete residue vectors. -/
theorem unit_product (P C : PTm k) (hq : Γ ⊢[PRAAx] le one (modulus P))
    (h : Γ ⊢[PRAAx] unitBit P C (unitWord P) ≐ one) :
    Γ ⊢[PRAAx] productVector (modulus P) (productTable P C) (width P)
      (unitVector P) (unitVector P) ≐ unitVector P := by
  refine left_fixed P C (unitVector P) hq h ⟨_, _, rfl⟩ (.allI (.impI ?_))
  let Δ := lt (var 0) (Syn.shift (width P)) :: Γ.map Fm.shift
  let P' := Syn.shift P
  have hq' : Δ ⊢[PRAAx] le one (modulus P') := by
    simpa [Δ, P', Fm.shift, Syn.shift] using hq.shift.wk
  have live : Δ ⊢[PRAAx] lt (var 0) (width P') := by
    simpa only [Δ, P', Syn.shift, subst_fstT, subst_sndT] using
      (Prf.hyp0 : Δ ⊢[PRAAx] lt (var 0) (Syn.shift (width P)))
  simpa only [Δ, P', unitVector, Syn.shift, subst_fstT, subst_sndT, residueWordVector,
    TerminalRowMultiplicity.subst_digitRows] using rem_canonical hq' (unit_at P' (var 0) live)

/-- The actual unit fixes the actual scaled identity column on the left. -/
theorem unit_scaled_product (P C a : PTm k) (hq : Γ ⊢[PRAAx] le one (modulus P))
    (h : Γ ⊢[PRAAx] unitBit P C (unitWord P) ≐ one) :
    Γ ⊢[PRAAx] productVector (modulus P) (productTable P C) (width P)
      (unitVector P) (scaledUnit P a) ≐ scaledUnit P a := by
  refine left_fixed P C (scaledUnit P a) hq h ⟨_, _, rfl⟩ (.allI (.impI ?_))
  let Δ := lt (var 0) (Syn.shift (width P)) :: Γ.map Fm.shift
  let P' := Syn.shift P
  let a' := Syn.shift a
  have hq' : Δ ⊢[PRAAx] le one (modulus P') := by
    simpa [Δ, P', Fm.shift, Syn.shift] using hq.shift.wk
  have live : Δ ⊢[PRAAx] lt (var 0) (width P') := by
    simpa only [Δ, P', Syn.shift, subst_fstT, subst_sndT] using
      (Prf.hyp0 : Δ ⊢[PRAAx] lt (var 0) (Syn.shift (width P)))
  simpa only [Δ, P', a', scaledUnit, Syn.shift, subst_fstT, subst_sndT, subst_augmentedCell,
    ConciseIPRA.PTm.subst_zero] using rem_canonical hq' (scaled_unit_at P' a' (var 0) live)

private theorem scaled_unit_coordinates (P a : PTm k) :
    Γ ⊢[PRAAx] scaledCoordinates (modulus P) (width P) a (unitVector P) (scaledUnit P a) := by
  refine .allI (.impI ?_)
  let Δ := lt (var 0) (Syn.shift (width P)) :: Γ.map Fm.shift
  let P' := Syn.shift P
  let a' := Syn.shift a
  have live : Δ ⊢[PRAAx] lt (var 0) (width P') := by
    simpa only [Δ, P', Syn.shift, subst_fstT, subst_sndT] using
      (Prf.hyp0 : Δ ⊢[PRAAx] lt (var 0) (Syn.shift (width P)))
  simpa only [Δ, P', a', scaledUnit, unitVector, Syn.shift, subst_fstT, subst_sndT, subst_augmentedCell,
    residueWordVector, TerminalRowMultiplicity.subst_digitRows, ConciseIPRA.PTm.subst_zero] using
    scaled_unit_at P' a' (var 0) live

/-- The actual scaled unit multiplies any vector by its scalar,
at every live coordinate of the same residue tensor. -/
theorem scaled_unit_times_vector_at (P C a B l : PTm k)
    (hq : Γ ⊢[PRAAx] le one (modulus P))
    (h : Γ ⊢[PRAAx] unitBit P C (unitWord P) ≐ one) (hl : Γ ⊢[PRAAx] lt l (width P)) :
    Γ ⊢[PRAAx] entry (productVector (modulus P) (productTable P C) (width P) (scaledUnit P a) B) l ≐
      rem (a * entry B l) (modulus P) := by
  let q := modulus P
  let D := width P
  let T := productTable P C
  let U := unitVector P
  let S := scaledUnit P a
  have hM := Common.pos_of_one_le hq
  have fixed := (product_vector_at q T D U B l hl).eqSymm.eqTrans
    (certified_left_unit_at P C (unitWord P) B l hq h hl)
  exact (product_vector_at q T D S B l hl).eqTrans
    ((product_coordinate_scale_left q T D U S B a l hq (scaled_unit_coordinates P a)).eqTrans
      (rem_mul_congr hM (.eqRefl (rem a q)) (rem_eq_of_eq_rem hM fixed)))

/-- The actual unit fixes the actual scaled identity column on the right.
The calculation uses left scalar linearity of the same tensor program. -/
theorem scaled_unit_product (P C a : PTm k) (hq : Γ ⊢[PRAAx] le one (modulus P))
    (h : Γ ⊢[PRAAx] unitBit P C (unitWord P) ≐ one) :
    Γ ⊢[PRAAx] productVector (modulus P) (productTable P C) (width P)
      (scaledUnit P a) (unitVector P) ≐ scaledUnit P a := by
  have hUU := unit_product P C hq h
  refine packed_vectors_eq_of_entries (width P) _ _ ⟨_, _, rfl⟩ ⟨_, _, rfl⟩ (.allI (.impI ?_))
  let Δ := lt (var 0) (Syn.shift (width P)) :: Γ.map Fm.shift
  let P' := Syn.shift P
  let C' := Syn.shift C
  let a' := Syn.shift a
  let q := modulus P'
  let D := width P'
  let T := productTable P' C'
  let U := unitVector P'
  let S := scaledUnit P' a'
  let l : PTm (k+1) := var 0
  have hq' : Δ ⊢[PRAAx] le one q := by simpa [Δ, q, P', Fm.shift, Syn.shift] using hq.shift.wk
  have live : Δ ⊢[PRAAx] lt l D := by
    simpa only [Δ, D, P', l, Syn.shift, subst_fstT, subst_sndT] using
      (Prf.hyp0 : Δ ⊢[PRAAx] lt (var 0) (Syn.shift (width P)))
  have hUU' : Δ ⊢[PRAAx] productVector q T D U U ≐ U := by
    simpa only [Δ, q, T, D, U, P', C', Fm.shift, Fm.subst_eq, Syn.shift, subst_productVector,
      subst_productTable, subst_fstT, subst_sndT, unitVector, residueWordVector,
      TerminalRowMultiplicity.subst_digitRows] using hUU.shift.wk
  have hAt := (product_vector_at q T D U U l live).eqSymm.eqTrans
    (entry_congr hUU' (.eqRefl l))
  have eq := (product_vector_at q T D S U l live).eqTrans
    ((product_coordinate_scale_left q T D U S U a' l hq' (scaled_unit_coordinates P' a')).eqTrans
      ((congrAp2 remF (congrMul (.eqRefl a') hAt) (.eqRefl q)).eqTrans
        (scaled_unit_at P' a' l live).eqSymm))
  simpa only [Δ, q, T, D, U, S, P', C', a', l, Syn.shift, subst_productVector, subst_productTable,
    subst_fstT, subst_sndT, unitVector, residueWordVector, TerminalRowMultiplicity.subst_digitRows,
    scaledUnit, subst_augmentedCell, ConciseIPRA.PTm.subst_zero] using eq

/-- The literal pivot determinant is the scaled unit when the packet
word passes the bounded elementary-vector certificate. -/
theorem pivot_determinant_with_certified_unit (P C F a p m l : PTm k)
    (hp : Γ ⊢[PRAAx] lt p m) (hl : Γ ⊢[PRAAx] lt l (width P)) (hq : Γ ⊢[PRAAx] le one (modulus P))
    (h : Γ ⊢[PRAAx] unitBit P C (unitWord P) ≐ one) :
    Γ ⊢[PRAAx] entry (residueDeterminant (modulus P) (productTable P C) (width P) (unitVector P)
      (pivotMatrix P C F a p m) m) l ≐ entry (scaledUnit P a) l :=
  pivot_determinant_coordinate P C F a p m l hp hl hq
    (unit_product P C hq h) (unit_scaled_product P C a hq h) (scaled_unit_product P C a hq h)

/-- Use the successful bounded unit search as the certificate for the
actual unit word carried in the pivot packet. -/
theorem pivot_determinant_with_searched_unit (P C F a p m l : PTm k)
    (hp : Γ ⊢[PRAAx] lt p m) (hl : Γ ⊢[PRAAx] lt l (width P)) (hq : Γ ⊢[PRAAx] le one (modulus P))
    (hWord : Γ ⊢[PRAAx] unitWord P ≐ residueUnitWord P C)
    (hFound : Γ ⊢[PRAAx] lt (residueUnitWord P C) (pw (modulus P) (width P))) :
    Γ ⊢[PRAAx] entry (residueDeterminant (modulus P) (productTable P C) (width P) (unitVector P)
      (pivotMatrix P C F a p m) m) l ≐ entry (scaledUnit P a) l := by
  have checked : Γ ⊢[PRAAx] unitBit P C (unitWord P) ≐ unitBit P C (residueUnitWord P C) := by
    ipra_congr (unitBit (var 0) (var 1) (var 2) : PTm 3) with [.eqRefl P, .eqRefl C, hWord]
  exact pivot_determinant_with_certified_unit P C F a p m l hp hl hq
    (checked.eqTrans (residue_unit_word_accepted P C hFound))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthPivotUnitReading
