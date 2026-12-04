import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.LocalArithmetic.HeckeColengthMonicResidueReadback
import IPRADerivations.Foundations.FiniteSetExponential

/-!
# Associativity on arbitrary input codes for the generated monic tensor

Each input is re-encoded as a bounded word using the residues of its
live entries. The exact tensor product gives the same result after
that re-encoding, so the word-level associativity proof applies to
the actual vector inputs.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthMonicResidueRepack

open_ipra exports
open LeanProofs.IPRA.Foundations.FiniteSetExponential (code code_lt ev_curry)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit)
open HeckeColengthMonicTensor (monicProductWord)
open HeckeColengthMonicResidueReadback (monic_raw_residue_product_assoc)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable)
open HeckeColengthRawPivotUnitReading (raw_packet_tensor_unit_fields)
open HeckeColengthResidueAlgebra
  (productVector subst_productVector product_vector_at packed_vectors_eq_of_entries)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor)
open HeckeColengthSelectedDeterminant (residueWordVector residue_word_vector_at)
open TerminalJetResidueProducts (equalResidues subst_equalResidues product_coordinate_congr_residues)

set_option autoImplicit false
set_option maxHeartbeats 420000

variable {k : ℕ} {Γ : List (Fm PTm k)}

private def entryBody : PTm 2 := entry (var 1) (var 0)

/-- Pack the residues of the live entries as a single base-`q` word. -/
def packResidueVector (q D A : PTm k) : PTm k := code entryBody D q A

ipra_subst packResidueVector [code, subst_ap2, subst_pairT]

theorem pack_residue_vector_lt (q D A : PTm k) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] lt (packResidueVector q D A) (pw q D) :=
  code_lt entryBody (Common.pos_of_one_le hq) D A

theorem pack_residue_vector_at (q D A l : PTm k)
    (hq : Γ ⊢[PRAAx] le one q) (hl : Γ ⊢[PRAAx] lt l D) :
    Γ ⊢[PRAAx] digit q (packResidueVector q D A) l ≐ rem (entry A l) q := by
  simpa only [packResidueVector, digit, Probability.ProductPower.dg, entryBody, inst2, subst_entry,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one] using
    ev_curry entryBody (Common.pos_of_one_le hq) hl A

theorem decoded_pack_equal_residues (q D A : PTm k) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] equalResidues q D A (residueWordVector q D (packResidueVector q D A)) := by
  refine .allI (.impI ?_)
  let Δ := lt (var 0) (Syn.shift D) :: Γ.map Fm.shift
  let q' := Syn.shift q
  let D' := Syn.shift D
  let A' := Syn.shift A
  let W := packResidueVector q' D' A'
  let l : PTm (k+1) := var 0
  have live : Δ ⊢[PRAAx] lt l D' := Prf.hyp0
  have hq' : Δ ⊢[PRAAx] le one q' := (Order.shift_one_le hq).wk
  have read := (residue_word_vector_at q' D' W l live).eqTrans (pack_residue_vector_at q' D' A' l hq' live)
  simpa only [Δ, q', D', A', W, l, Syn.shift, residueWordVector, TerminalRowMultiplicity.subst_digitRows,
    subst_packResidueVector] using (rem_eq_of_eq_rem (Common.pos_of_one_le hq') read).eqSymm

private theorem equal_residues_refl (q D A : PTm k) : Γ ⊢[PRAAx] equalResidues q D A A :=
  .allI (.impI (.eqRefl _))

/-- Equal input residues give identical complete product codes. -/
theorem product_vector_congr_residues (q T D A B A₀ B₀ : PTm k)
    (hq : Γ ⊢[PRAAx] le one q)
    (ha : Γ ⊢[PRAAx] equalResidues q D A A₀) (hb : Γ ⊢[PRAAx] equalResidues q D B B₀) :
    Γ ⊢[PRAAx] productVector q T D A B ≐ productVector q T D A₀ B₀ := by
  refine packed_vectors_eq_of_entries D _ _ ⟨_, _, rfl⟩ ⟨_, _, rfl⟩ (.allI (.impI ?_))
  let Δ := lt (var 0) (Syn.shift D) :: Γ.map Fm.shift
  let q' := Syn.shift q
  let T' := Syn.shift T
  let D' := Syn.shift D
  let A' := Syn.shift A
  let B' := Syn.shift B
  let A₀' := Syn.shift A₀
  let B₀' := Syn.shift B₀
  let l : PTm (k+1) := var 0
  have live : Δ ⊢[PRAAx] lt l D' := Prf.hyp0
  have hq' : Δ ⊢[PRAAx] le one q' := (Order.shift_one_le hq).wk
  have ha' : Δ ⊢[PRAAx] equalResidues q' D' A' A₀' := by
    simpa only [Δ, q', D', A', A₀', Fm.shift, Syn.shift, subst_equalResidues] using ha.shift.wk
  have hb' : Δ ⊢[PRAAx] equalResidues q' D' B' B₀' := by
    simpa only [Δ, q', D', B', B₀', Fm.shift, Syn.shift, subst_equalResidues] using hb.shift.wk
  have result := (product_vector_at q' T' D' A' B' l live).eqTrans
    ((product_coordinate_congr_residues q' T' D' A' B' A₀' B₀' l hq' ha' hb').eqTrans
      (product_vector_at q' T' D' A₀' B₀' l live).eqSymm)
  simpa only [Δ, q', T', D', A', B', A₀', B₀', l, Syn.shift, subst_productVector] using result

/-- The generated monic tensor product is associative on arbitrary
open vector codes at the original residue width. -/
theorem monic_raw_residue_tensor_assoc (q D F S A B C : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] lt F (pw q D)) :
    let tensor := monicProductWord q D F
    let P := rawPacketFromTensor q D tensor S
    let mul := productVector (modulus P) (productTable P tensor) (width P)
    Γ ⊢[PRAAx] mul (mul A B) C ≐ mul A (mul B C) := by
  let tensor := monicProductWord q D F
  let P := rawPacketFromTensor q D tensor S
  let q' := modulus P
  let D' := width P
  let T := productTable P tensor
  let mul := productVector q' T D'
  let W := packResidueVector q' D'
  let V := residueWordVector q' D'
  have fields := raw_packet_tensor_unit_fields (Γ := Γ) q D tensor S
  have hp : Γ ⊢[PRAAx] le one q' := le_congr (.eqRefl one) fields.andE₁.eqSymm (le_trans le_one_two hq)
  have interval : Γ ⊢[PRAAx] pw q' D' ≐ pw q D := congrAp2 powF fields.andE₂.andE₁ fields.andE₁
  have fits (X : PTm k) : Γ ⊢[PRAAx] lt (W X) (pw q D) :=
    lt_congr (.eqRefl _) interval (pack_residue_vector_lt q' D' X hp)
  have changeMul (X Y : PTm k) : Γ ⊢[PRAAx] mul X Y ≐ mul (V (W X)) (V (W Y)) :=
    product_vector_congr_residues q' T D' X Y _ _ hp
      (decoded_pack_equal_residues q' D' X hp) (decoded_pack_equal_residues q' D' Y hp)
  have source := monic_raw_residue_product_assoc q D F S (W A) (W B) (W C) hq hD hF
    (fits A) (fits B) (fits C)
  have left : Γ ⊢[PRAAx] mul (mul A B) C ≐ mul (mul (V (W A)) (V (W B))) (V (W C)) := by
    refine (product_vector_congr_residues q' T D' (mul A B) C (mul A B) (V (W C)) hp
      (equal_residues_refl q' D' (mul A B)) (decoded_pack_equal_residues q' D' C hp)).eqTrans ?_
    ipra_congr (productVector (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
      with [.eqRefl q', .eqRefl T, .eqRefl D', changeMul A B, .eqRefl (V (W C))]
  have right : Γ ⊢[PRAAx] mul A (mul B C) ≐ mul (V (W A)) (mul (V (W B)) (V (W C))) := by
    refine (product_vector_congr_residues q' T D' A (mul B C) (V (W A)) (mul B C) hp
      (decoded_pack_equal_residues q' D' A hp) (equal_residues_refl q' D' (mul B C))).eqTrans ?_
    ipra_congr (productVector (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
      with [.eqRefl q', .eqRefl T, .eqRefl D', .eqRefl (V (W A)), changeMul B C]
  exact left.eqTrans (source.eqTrans right.eqSymm)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthMonicResidueRepack
