import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.LocalArithmetic.HeckeColengthMonicResidueRepack
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.LocalArithmetic.HeckeColengthMonicCommutative
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.LocalArithmetic.HeckeColengthMonicUnitReading

/-! Actual inverse vectors multiply in reverse order in the same
primitive-recursive monic quotient used by the determinant. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueProductUnits

open_ipra exports
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open HeckeColengthMonicCommutative (monic_raw_product_vector_comm)
open HeckeColengthMonicResidueRepack (monic_raw_residue_tensor_assoc)
open HeckeColengthMonicTensor (monicProductWord subst_monicProductWord)
open HeckeColengthMonicUnitReading (monic_tensor_unit_search_succeeds)
open HeckeColengthPackedMinor (modulus width unitWord)
open HeckeColengthPackedProducts (productTable subst_productTable)
open HeckeColengthPivotMatrix (unitVector)
open HeckeColengthRawPivotUnitReading (raw_packet_modulus_positive raw_packet_tensor_unit_certified)
open HeckeColengthResidueAlgebra (productVector subst_productVector packed_vectors_eq_of_entries)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor subst_rawPacketFromTensor)
open HeckeColengthResidueUnitLaws (certified_left_unit_at)
open HeckeColengthSelectedDeterminant (residueWordVector residue_word_vector_at)
open TerminalRowMultiplicity (subst_digitRows)

set_option autoImplicit false
set_option maxHeartbeats 790000

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- The exact searched unit in the finite monic algebra squares to itself
as a packed vector, with the matching positive modulus. -/
theorem monic_residue_unit_square (q D F S : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] lt F (pw q D)) :
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    let U := unitVector P
    Γ ⊢[PRAAx] productVector (modulus P) (productTable P C) (width P) U U ≐ U := by
  intro C P U
  let d := width P
  refine packed_vectors_eq_of_entries d _ _ ⟨_, _, rfl⟩ ⟨_, _, rfl⟩ (.allI (.impI ?_))
  let q' := Syn.shift q
  let D' := Syn.shift D
  let F' := Syn.shift F
  let S' := Syn.shift S
  let C' := monicProductWord q' D' F'
  let P' := rawPacketFromTensor q' D' C' S'
  let d' := width P'
  let Q' := modulus P'
  let U' := unitVector P'
  let l : PTm (k+1) := var 0
  let Δ := lt l (Syn.shift d) :: Γ.map Fm.shift
  have qPos : Δ ⊢[PRAAx] le two q' := by
    simpa only [q', Fm.shift, Syn.shift, subst_le, two,
      ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] using (Order.shift_le hq).wk
  have deg : Δ ⊢[PRAAx] le one D' := (Order.shift_one_le hD).wk
  have fit : Δ ⊢[PRAAx] lt F' (pw q' D') := by
    simpa only [F', q', D', Syn.shift, pw, subst_ap2] using (Order.shift_lt hF).wk
  have hl : Δ ⊢[PRAAx] lt l d' := by
    simpa only [Δ, l, d, P, C, P', C', d', q', D', F', S', Syn.shift, width, subst_fstT, subst_sndT,
      subst_rawPacketFromTensor, subst_monicProductWord] using (Prf.hyp0 : Δ ⊢[PRAAx] lt l (Syn.shift d))
  have pos := raw_packet_modulus_positive q' D' C' S' (le_trans le_one_two qPos)
  have cert := raw_packet_tensor_unit_certified q' D' C' S' (monic_tensor_unit_search_succeeds q' D' F' qPos deg fit)
  have identity := certified_left_unit_at P' C' (unitWord P') U' l pos cert hl
  have reduced := residue_word_vector_at Q' d' (unitWord P') l hl
  have restore := (rem_eq_of_eq_rem (Common.pos_of_one_le pos) reduced).eqTrans reduced.eqSymm
  simpa only [Δ, l, q', D', F', S', C', P', d', d, Q', U', U, P, C, Syn.shift, subst_productVector, subst_entry,
    subst_productTable, modulus, width, subst_fstT, subst_sndT, unitWord, unitVector, residueWordVector,
    subst_digitRows, subst_rawPacketFromTensor, subst_monicProductWord, ConciseIPRA.PTm.subst_zero,
    ConciseIPRA.PTm.subst_succ] using identity.eqTrans restore

private theorem product_congr_packed (Q T d : PTm k) {A B A' B' : PTm k}
    (left : Γ ⊢[PRAAx] A ≐ A') (right : Γ ⊢[PRAAx] B ≐ B') :
    Γ ⊢[PRAAx] productVector Q T d A B ≐ productVector Q T d A' B' := by
  ipra_congr (productVector (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [.eqRefl Q, .eqRefl T, .eqRefl d, left, right]

/-- The product of two given units has the explicit product of the
two given inverse vectors in reverse order. -/
theorem monic_residue_inverse_product (q D F S A B X Y : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] lt F (pw q D)) :
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    let U := unitVector P
    let mul := productVector (modulus P) (productTable P C) (width P)
    (Γ ⊢[PRAAx] mul A X ≐ U) →
    (Γ ⊢[PRAAx] mul B Y ≐ U) →
    (Γ ⊢[PRAAx] mul (mul A B) (mul Y X) ≐ U) := by
  intro C P U mul inverseA inverseB
  let Q := modulus P
  let T := productTable P C
  let d := width P
  have assoc (a b c : PTm k) : Γ ⊢[PRAAx] mul (mul a b) c ≐ mul a (mul b c) :=
    monic_raw_residue_tensor_assoc q D F S a b c hq hD hF
  have first : Γ ⊢[PRAAx] mul (mul A B) (mul Y X) ≐ mul A (mul (mul B Y) X) :=
    (assoc A B (mul Y X)).eqTrans (product_congr_packed Q T d (.eqRefl A) (assoc B Y X).eqSymm)
  have consume : Γ ⊢[PRAAx] mul A (mul (mul B Y) X) ≐ mul A (mul U X) :=
    product_congr_packed Q T d (.eqRefl A) (product_congr_packed Q T d inverseB (.eqRefl X))
  have flip := monic_raw_product_vector_comm q D F S A U (le_trans le_one_two hq) hD
  have regroup : Γ ⊢[PRAAx] mul A (mul U X) ≐ mul U (mul A X) :=
    (assoc A U X).eqSymm.eqTrans ((product_congr_packed Q T d flip (.eqRefl X)).eqTrans (assoc U A X))
  exact first.eqTrans (consume.eqTrans (regroup.eqTrans
    ((product_congr_packed Q T d (.eqRefl U) inverseA).eqTrans (monic_residue_unit_square q D F S hq hD hF))))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueProductUnits
