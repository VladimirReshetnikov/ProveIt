import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueMatrixProduct
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueZeroFold
import IPRADerivations.Core.Fubini

/-! The literal identity matrix for the prescribed monic residue packet. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueMatrixIdentity

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Analysis.GaussianRationalFiberVandermonde (table table_lookup subst_table)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_one sel_zero)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthCarryCoefficientSum (dotBody dotData subst_dotData dot_body_at)
open HeckeColengthMonicTensor (monicProductWord)
open HeckeColengthMonicUnitReading (monic_tensor_unit_search_succeeds)
open HeckeColengthPackedMinor (modulus width unitWord)
open HeckeColengthPackedProducts (productTable)
open HeckeColengthPivotMatrix (unitVector zeroVector)
open HeckeColengthRawPivotUnitReading (raw_packet_modulus_positive raw_packet_tensor_unit_certified)
open HeckeColengthResidueAlgebra (productVector subst_productVector)
open HeckeColengthResidueMatrixProduct (residueMatrixProductDims residue_matrix_product_dims_at residueMatrixProduct)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor)
open HeckeColengthResidueUnitLaws (certified_left_unit_at)
open HeckeColengthResidueUnitSearch (unitBit)
open HeckeColengthResidueZeroFold (packed_zero_coordinates product_vector_zero)
open HeckeColengthSelectedDeterminant (residueWordVector)
open TerminalJetResidueProducts (zero_coordinates_at zero_coordinates_congr)
open TerminalRowMultiplicity (subst_digitRows)

set_option autoImplicit false
set_option maxHeartbeats 590000

variable {k : ℕ} {Γ : List (Fm PTm k)}

private def identityBody : PTm 3 := sel (eqb (var 0) (var 1)) (fstT (var 2)) (sndT (var 2))

/-- The original packet's unit on the diagonal and zero elsewhere. -/
def residueIdentity (P n : PTm k) : PTm k := table identityBody n n (pairT (unitVector P) (zeroVector P))
ipra_subst residueIdentity [subst_table, subst_pairT, residueWordVector, subst_digitRows, modulus, width, unitWord,
  subst_fstT, subst_sndT]

/-- Read the ordinary packed identity entry at its original addresses. -/
theorem residue_identity_cell_at (P n i j : PTm k)
    (hi : Γ ⊢[PRAAx] lt i n) (hj : Γ ⊢[PRAAx] lt j n) :
    Γ ⊢[PRAAx] cell (residueIdentity P n) i j ≐ sel (eqb i j) (unitVector P) (zeroVector P) := by
  refine (table_lookup identityBody n n (pairT (unitVector P) (zeroVector P)) i j hi hj).eqTrans ?_
  simp only [identityBody, sel, PTm.subst_add, PTm.subst_mul, PTm.subst_monus, subst_eqb, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, one, ConciseIPRA.PTm.subst_succ,
    ConciseIPRA.PTm.subst_zero]
  exact congrAdd (congrMul (.eqRefl _) (fst_pair _ _)) (congrMul (.eqRefl _) (snd_pair _ _))

private theorem identity_dot_at (P C A n i j s l : PTm k)
    (hq : Γ ⊢[PRAAx] le one (modulus P)) (unit : Γ ⊢[PRAAx] unitBit P C (unitWord P) ≐ one)
    (hi : Γ ⊢[PRAAx] lt i n) (hs : Γ ⊢[PRAAx] lt s n) (hl : Γ ⊢[PRAAx] lt l (width P)) :
    let I := residueIdentity P n
    let y := rem (entry (cell A i j) l) (modulus P)
    Γ ⊢[PRAAx] inst2 dotBody s (dotData P C I A i j l) ≐ eqb i s * y := by
  intro I y
  let q := modulus P
  let d := width P
  let T := productTable P C
  let Z := zeroVector P
  let U := unitVector P
  let V := cell A s j
  let prod := productVector q T d (cell I i s) V
  refine (dot_body_at P C I A i j s l).eqTrans ?_
  have identity := residue_identity_cell_at P n i s hi hs
  refine .orE (eq_or_ne i s) ?_ ?_
  · let Δ := (i ≐ s) :: Γ
    have same : Δ ⊢[PRAAx] i ≐ s := Prf.hyp0
    have coeff : Δ ⊢[PRAAx] cell I i s ≐ U := identity.wk.eqTrans (sel_one (eqb_of_eq same))
    have atRow : Δ ⊢[PRAAx] V ≐ cell A i j := entry_congr (entry_congr (.eqRefl A) same.eqSymm) (.eqRefl j)
    have prodEq : Δ ⊢[PRAAx] prod ≐ productVector q T d U (cell A i j) := by
      unfold prod
      ipra_congr (productVector (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
        with [.eqRefl q, .eqRefl T, .eqRefl d, coeff, atRow]
    have value := (entry_congr prodEq (.eqRefl l)).eqTrans (certified_left_unit_at P C (unitWord P) (cell A i j) l hq.wk unit.wk hl.wk)
    exact value.eqTrans (((congrMul (eqb_of_eq same) (.eqRefl y)).eqTrans (one_mul y)).eqSymm)
  · let Δ := neg (i ≐ s) :: Γ
    have away : Δ ⊢[PRAAx] neg (i ≐ s) := Prf.hyp0
    have coeff : Δ ⊢[PRAAx] cell I i s ≐ Z := identity.wk.eqTrans (sel_zero (eqb_of_ne away))
    have zeros := zero_coordinates_congr d coeff.eqSymm (packed_zero_coordinates q d)
    have value := zero_coordinates_at prod d l (product_vector_zero q T d (cell I i s) V (.orI₁ zeros)) hl.wk
    exact value.eqTrans (((congrMul (eqb_of_ne away) (.eqRefl y)).eqTrans (zero_mul y)).eqSymm)

private theorem delta_at (i s y : PTm k) :
    Γ ⊢[PRAAx] inst2 (dB (var 1 : PTm 2)) s (pairT i y) ≐ eqb i s*y := by
  rw [inst2_dB]
  exact congrMul (Common.congrEqb (fst_pair i y) (.eqRefl _))
    (by change Γ ⊢[PRAAx] sndT (pairT i y) ≐ y; exact snd_pair i y)

/-- The literal identity acts on every matrix over the certified packet,
with each surviving entry reduced in the same basis. -/
theorem residue_identity_left_dims_at (P C A n cols i j l : PTm k)
    (hq : Γ ⊢[PRAAx] le one (modulus P)) (unit : Γ ⊢[PRAAx] unitBit P C (unitWord P) ≐ one)
    (hi : Γ ⊢[PRAAx] lt i n) (hj : Γ ⊢[PRAAx] lt j cols) (hl : Γ ⊢[PRAAx] lt l (width P)) :
    Γ ⊢[PRAAx] entry (cell (residueMatrixProductDims P C (residueIdentity P n) A n n cols) i j) l ≐
      rem (entry (cell A i j) l) (modulus P) := by
  let I := residueIdentity P n
  let y := rem (entry (cell A i j) l) (modulus P)
  let g := dB (var 1 : PTm 2)
  have diagonal : Γ ⊢[PRAAx] ap2 (sumF g) n (pairT i y) ≐ y := sum_delta (var 1 : PTm 2) (x := y) hi
  refine (residue_matrix_product_dims_at P C I A n n cols i j l hi hj hl).eqTrans
    (Prf.eqTrans ?_ ((congrAp2 remF diagonal (.eqRefl _)).eqTrans (rem_rem' _ (Common.pos_of_one_le hq))))
  refine congrAp2 remF (sum_congr_bounded dotBody g (dotData P C I A i j l) (pairT i y) n (.allI (.impI ?_))) (.eqRefl _)
  let s : PTm (k+1) := var 0
  let n' := Syn.shift n
  let Δ := lt s n' :: Γ.map Fm.shift
  let P' := Syn.shift P
  let C' := Syn.shift C
  let A' := Syn.shift A
  let i' := Syn.shift i
  let j' := Syn.shift j
  let l' := Syn.shift l
  let y' := rem (entry (cell A' i' j') l') (modulus P')
  have hq' : Δ ⊢[PRAAx] le one (modulus P') := by
    simpa only [Δ, P', Syn.shift, modulus, subst_fstT, subst_sndT] using (Order.shift_one_le hq).wk
  have unit' : Δ ⊢[PRAAx] unitBit P' C' (unitWord P') ≐ one := by
    simpa only [Δ, P', C', Syn.shift, Fm.shift, Fm.subst_eq, HeckeColengthResidueUnitSearch.subst_unitBit,
      unitWord, subst_sndT, one, ConciseIPRA.PTm.subst_zero, ConciseIPRA.PTm.subst_succ] using unit.shift.wk
  have hl' : Δ ⊢[PRAAx] lt l' (width P') := by
    simpa only [Δ, l', P', Syn.shift, width, subst_fstT, subst_sndT] using (Order.shift_lt hl).wk
  have left := identity_dot_at (Γ := Δ) P' C' A' n' i' j' s l' hq' unit' (Order.shift_lt hi).wk Prf.hyp0 hl'
  simpa only [Δ, s, n', P', C', A', i', j', l', I, y, y', g, Syn.shift, subst_residueIdentity,
    subst_dotData, subst_pairT, rem, subst_ap2, subst_entry, subst_cell, modulus, subst_fstT, subst_sndT] using
      left.eqTrans (delta_at i' s y').eqSymm

/-- Square specialization of the literal identity product. -/
theorem residue_identity_left_at (P C A n i j l : PTm k)
    (hq : Γ ⊢[PRAAx] le one (modulus P)) (unit : Γ ⊢[PRAAx] unitBit P C (unitWord P) ≐ one)
    (hi : Γ ⊢[PRAAx] lt i n) (hj : Γ ⊢[PRAAx] lt j n) (hl : Γ ⊢[PRAAx] lt l (width P)) :
    Γ ⊢[PRAAx] entry (cell (residueMatrixProduct P C (residueIdentity P n) A n) i j) l ≐
      rem (entry (cell A i j) l) (modulus P) :=
  residue_identity_left_dims_at P C A n n i j l hq unit hi hj hl

/-- The actual monic packet supplies the identity certificate without an
extra unit premise. -/
theorem monic_residue_identity_left_dims_at (q D F S A n cols i j l : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] lt F (pw q D))
    (hi : Γ ⊢[PRAAx] lt i n) (hj : Γ ⊢[PRAAx] lt j cols) :
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    (Γ ⊢[PRAAx] lt l (width P)) →
    (Γ ⊢[PRAAx] entry (cell (residueMatrixProductDims P C (residueIdentity P n) A n n cols) i j) l ≐
      rem (entry (cell A i j) l) (modulus P)) := by
  intro C P hl
  have pos := raw_packet_modulus_positive q D C S (le_trans le_one_two hq)
  have unit := raw_packet_tensor_unit_certified q D C S (monic_tensor_unit_search_succeeds q D F hq hD hF)
  exact residue_identity_left_dims_at P C A n cols i j l pos unit hi hj hl

/-- The actual monic packet supplies the square identity product. -/
theorem monic_residue_identity_left_at (q D F S A n i j l : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] lt F (pw q D))
    (hi : Γ ⊢[PRAAx] lt i n) (hj : Γ ⊢[PRAAx] lt j n) :
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    (Γ ⊢[PRAAx] lt l (width P)) →
    (Γ ⊢[PRAAx] entry (cell (residueMatrixProduct P C (residueIdentity P n) A n) i j) l ≐
      rem (entry (cell A i j) l) (modulus P)) :=
  monic_residue_identity_left_dims_at q D F S A n n i j l hq hD hF hi hj

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueMatrixIdentity
