import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueUnitSearch
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Comparison.TerminalJetResidueProducts

/-!
# Multiplication by a certified Hecke residue unit

The bounded unit check tests elementary vectors. The literal tensor
contraction extends those tests to arbitrary right inputs in iPRA.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueUnitLaws

open_ipra exports
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable subst_productTable product_table_dimensions)
open HeckeColengthQuotientWitness (vectorAgreementBit subst_vectorAgreementBit)
open HeckeColengthResidueAlgebra (productVector subst_productVector product_vector_at)
open HeckeColengthSelectedDeterminant (residueWordVector)
open HeckeColengthResidueUnitSearch
open TerminalJetResidueProducts

set_option autoImplicit false
set_option maxHeartbeats 360000

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- The same word accepted by the elementary-vector checks acts as a
left unit at every live coordinate, with the right entry reduced modulo
the packet modulus. -/
theorem certified_left_unit_at (P C W B l : PTm k)
    (hq : Γ ⊢[PRAAx] le one (modulus P))
    (hU : Γ ⊢[PRAAx] unitBit P C W ≐ one)
    (hl : Γ ⊢[PRAAx] lt l (width P)) :
    Γ ⊢[PRAAx] entry (productVector (modulus P) (productTable P C) (width P)
      (residueWordVector (modulus P) (width P) W) B) l ≐ rem (entry B l) (modulus P) := by
  refine (product_vector_at _ _ _ _ _ _ hl).eqTrans (product_coordinate_left_unit _ _ _ _ _ _ hq hl ?_)
  refine .allI (.impI ?_)
  let Δ := lt (var 0) (Syn.shift (width P)) :: Γ.map Fm.shift
  let P' := Syn.shift P
  let C' := Syn.shift C
  let W' := Syn.shift W
  let l' := Syn.shift l
  let i : PTm (k+1) := var 0
  let q := modulus P'
  let D := width P'
  let T := productTable P' C'
  let U := residueWordVector q D W'
  let E := coordinateVector D i
  have hU' : Δ ⊢[PRAAx] unitBit P' C' W' ≐ one := by
    simpa only [Δ, P', C', W', Fm.shift, Fm.subst_eq, Syn.shift, subst_unitBit,
      ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] using hU.shift.wk
  have hl' : Δ ⊢[PRAAx] lt l' D := by
    simpa only [Δ, l', D, P', Fm.shift, Syn.shift, subst_lt, subst_fstT, subst_sndT] using hl.shift.wk
  have hi : Δ ⊢[PRAAx] lt i D := by
    simpa only [Δ, i, D, P', Syn.shift, subst_fstT, subst_sndT] using
      (Prf.hyp0 : Δ ⊢[PRAAx] lt (var 0) (Syn.shift (width P)))
  have hE : Δ ⊢[PRAAx] .all (lt (var 0) (Syn.shift D) ⟶
      entry (Syn.shift E) (var 0) ≐ eqb (var 0) (Syn.shift i)) := by
    refine .allI (.impI ?_)
    simpa only [E, Syn.shift, subst_coordinateVector] using
      coordinate_vector_at (Syn.shift D) (Syn.shift i) (var 0) Prf.hyp0
  have read := (product_vector_at q T D U E l' hl').eqTrans
    (product_coordinate_elementary_right q T D U E i l' hi hE)
  have eq := read.eqSymm.eqTrans (unit_bit_coordinate_at P' C' W' i l' hU' hi hl')
  simpa only [Δ, P', C', W', l', i, q, D, T, U, Syn.shift, subst_productTable,
    residueWordVector, TerminalRowMultiplicity.subst_digitRows, subst_fstT, subst_sndT] using eq

private theorem unit_check_dimensions (P Q C W i : PTm k)
    (hq : Γ ⊢[PRAAx] modulus P ≐ modulus Q) (hd : Γ ⊢[PRAAx] width P ≐ width Q) :
    Γ ⊢[PRAAx] unitCheck P C W i ≐ unitCheck Q C W i := by
  have wordEq : Γ ⊢[PRAAx] residueWordVector (modulus P) (width P) W ≐
      residueWordVector (modulus Q) (width Q) W := by
    ipra_congr (residueWordVector (var 0) (var 1) (var 2) : PTm 3) with [hq, hd, .eqRefl W]
  have elemEq : Γ ⊢[PRAAx] coordinateVector (width P) i ≐ coordinateVector (width Q) i := by
    ipra_congr (coordinateVector (var 0) (var 1) : PTm 2) with [hd, .eqRefl i]
  have productEq : Γ ⊢[PRAAx] unitProduct P C W i ≐ unitProduct Q C W i := by
    unfold unitProduct
    ipra_congr (productVector (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
      with [hq, product_table_dimensions P Q C hq hd, hd, wordEq, elemEq]
  unfold unitCheck
  ipra_congr (vectorAgreementBit (var 0) (var 1) (var 2) : PTm 3) with [productEq, elemEq, hd]

/-- The same successful unit-word check transfers between packets
with the same residue modulus and basis width. -/
theorem unit_certificate_dimensions (P Q C W : PTm k)
    (hq : Γ ⊢[PRAAx] modulus P ≐ modulus Q) (hd : Γ ⊢[PRAAx] width P ≐ width Q)
    (h : Γ ⊢[PRAAx] unitBit P C W ≐ one) :
    Γ ⊢[PRAAx] unitBit Q C W ≐ one := by
  refine (unit_bit_reflect Q C W).iffMpr ?_
  change Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift (width Q)) ⟶
    unitCheck (Syn.shift Q) (Syn.shift C) (Syn.shift W) (var 0) ≐ one)
  refine .allI (.impI ?_)
  let Δ := lt (var 0) (Syn.shift (width Q)) :: Γ.map Fm.shift
  let P' := Syn.shift P
  let Q' := Syn.shift Q
  let C' := Syn.shift C
  let W' := Syn.shift W
  let i : PTm (k+1) := var 0
  have hq' : Δ ⊢[PRAAx] modulus P' ≐ modulus Q' := by
    simpa only [Δ, P', Q', Fm.shift, Fm.subst_eq, Syn.shift, subst_fstT] using hq.shift.wk
  have hd' : Δ ⊢[PRAAx] width P' ≐ width Q' := by
    simpa only [Δ, P', Q', Fm.shift, Fm.subst_eq, Syn.shift, subst_fstT, subst_sndT] using hd.shift.wk
  have h' : Δ ⊢[PRAAx] unitBit P' C' W' ≐ one := by
    simpa only [Δ, P', C', W', Fm.shift, Fm.subst_eq, Syn.shift, subst_unitBit,
      ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] using h.shift.wk
  have live : Δ ⊢[PRAAx] lt i (width Q') := by
    simpa only [Δ, i, Q', Syn.shift, subst_fstT, subst_sndT] using
      (Prf.hyp0 : Δ ⊢[PRAAx] lt (var 0) (Syn.shift (width Q)))
  exact (unit_check_dimensions P' Q' C' W' i hq' hd').eqSymm.eqTrans
    (unit_bit_check_at P' C' W' i h' (lt_congr (.eqRefl i) hd'.eqSymm live))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueUnitLaws
