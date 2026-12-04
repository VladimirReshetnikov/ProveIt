import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueSums
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.LocalArithmetic.HeckeColengthMonicCommutative

/-!
# Scalar factors in the actual Hecke residue vector product

The packed scalar action uses the same modulus, width, and tensor
as the determinant and quotient programs.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueScalar

open_ipra exports
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthMonicCommutative (monic_raw_product_vector_comm)
open HeckeColengthMonicTensor (monicProductWord)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable)
open HeckeColengthRawPivotUnitReading (raw_packet_modulus_positive)
open HeckeColengthResidueAlgebra (productVector subst_productVector product_vector_at packed_vectors_eq_of_entries)
open HeckeColengthResidueSums (scalarVector subst_scalarVector scalar_vector_at scalar_vector_coordinates)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor)
open TerminalJetResidueProducts (product_coordinate_scale_left scaledCoordinates subst_scaledCoordinates zeroCoordinates)

set_option autoImplicit false
set_option maxHeartbeats 450000

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- A scalar on the left input can be read on the complete product. -/
theorem product_vector_scale_left_of_coordinates (q T D a A S B : PTm k) (hq : Γ ⊢[PRAAx] le one q)
    (scaled : Γ ⊢[PRAAx] scaledCoordinates q D a A S) :
    Γ ⊢[PRAAx] productVector q T D S B ≐
      scalarVector q D a (productVector q T D A B) := by
  refine packed_vectors_eq_of_entries D _ _ ⟨_, _, rfl⟩ ⟨_, _, rfl⟩ (.allI (.impI ?_))
  let q' := Syn.shift q
  let T' := Syn.shift T
  let D' := Syn.shift D
  let a' := Syn.shift a
  let A' := Syn.shift A
  let B' := Syn.shift B
  let l : PTm (k+1) := var 0
  let Δ := lt l D' :: Γ.map Fm.shift
  let S' := Syn.shift S
  have live : Δ ⊢[PRAAx] lt l D' := Prf.hyp0
  have positive : Δ ⊢[PRAAx] le one q' := (Order.shift_one_le hq).wk
  have scaled' : Δ ⊢[PRAAx] scaledCoordinates q' D' a' A' S' := by
    simpa only [q', D', a', A', S', Fm.shift, Syn.shift, subst_scaledCoordinates] using scaled.shift.wk
  have lhs := (product_vector_at q' T' D' S' B' l live).eqTrans
    (product_coordinate_scale_left q' T' D' A' S' B' a' l positive scaled')
  have rhs := (scalar_vector_at q' D' a' (productVector q' T' D' A' B') l live).eqTrans
    (congrAp2 remF (congrMul (.eqRefl a') (product_vector_at q' T' D' A' B' l live)) (.eqRefl q'))
  simpa only [Δ, q', T', D', a', A', B', S', l, Syn.shift, subst_scalarVector, subst_productVector] using
    lhs.eqTrans rhs.eqSymm

/-- A coded scalar on the left input is a scalar on the complete product. -/
theorem product_vector_scale_left (q T D a A B : PTm k) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] productVector q T D (scalarVector q D a A) B ≐
      scalarVector q D a (productVector q T D A B) :=
  product_vector_scale_left_of_coordinates q T D a A (scalarVector q D a A) B hq (scalar_vector_coordinates q D a A)

/-- Scalar multiplication composes at the same packet precision. -/
theorem scalar_vector_multiply (q D a b A : PTm k) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] scalarVector q D a (scalarVector q D b A) ≐ scalarVector q D (a*b) A := by
  refine packed_vectors_eq_of_entries D _ _ ⟨_, _, rfl⟩ ⟨_, _, rfl⟩ (.allI (.impI ?_))
  let q' := Syn.shift q
  let D' := Syn.shift D
  let a' := Syn.shift a
  let b' := Syn.shift b
  let A' := Syn.shift A
  let l : PTm (k+1) := var 0
  let Δ := lt l D' :: Γ.map Fm.shift
  have live : Δ ⊢[PRAAx] lt l D' := Prf.hyp0
  have pos := Common.pos_of_one_le ((Order.shift_one_le hq).wk : Δ ⊢[PRAAx] le one q')
  have inner := scalar_vector_at q' D' b' A' l live
  have lhs := (scalar_vector_at q' D' a' (scalarVector q' D' b' A') l live).eqTrans
    (rem_mul_congr pos (.eqRefl (rem a' q')) (rem_eq_of_eq_rem pos inner))
  have rhs := (scalar_vector_at q' D' (a'*b') A' l live).eqTrans
    (congrAp2 remF (mul_assoc a' b' (entry A' l)) (.eqRefl q'))
  simpa only [Δ, q', D', a', b', A', l, Syn.shift, subst_scalarVector, PTm.subst_mul] using lhs.eqTrans rhs.eqSymm

/-- A scalar equal to the packet modulus kills all live entries. -/
theorem scalar_vector_modulus_zero (q D A : PTm k) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] zeroCoordinates (scalarVector q D q A) D := by
  refine .allI (.impI ?_)
  let q' := Syn.shift q
  let D' := Syn.shift D
  let A' := Syn.shift A
  let l : PTm (k+1) := var 0
  let Δ := lt l D' :: Γ.map Fm.shift
  have live : Δ ⊢[PRAAx] lt l D' := Prf.hyp0
  have pos := Common.pos_of_one_le ((Order.shift_one_le hq).wk : Δ ⊢[PRAAx] le one q')
  have remZero : Δ ⊢[PRAAx] rem (q' * entry A' l) q' ≐ zero :=
    (congrAp2 remF (zero_add _).eqSymm (.eqRefl q')).eqTrans ((rem_add_mul' pos).eqTrans (rem_zero q'))
  simpa only [Δ, q', D', A', l, Syn.shift, subst_scalarVector] using
    (scalar_vector_at q' D' q' A' l live).eqTrans remZero

/-- The actual monic tensor also pulls a scalar out of its right input. -/
theorem monic_product_vector_scale_right (q D F S a A B : PTm k)
    (hq : Γ ⊢[PRAAx] le one q) (hD : Γ ⊢[PRAAx] le one D) :
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    let Q := modulus P
    let d := width P
    let T := productTable P C
    Γ ⊢[PRAAx] productVector Q T d A (scalarVector Q d a B) ≐
      scalarVector Q d a (productVector Q T d A B) := by
  let C := monicProductWord q D F
  let P := rawPacketFromTensor q D C S
  let Q := modulus P
  let d := width P
  let T := productTable P C
  let B₁ := scalarVector Q d a B
  have positive : Γ ⊢[PRAAx] le one Q := raw_packet_modulus_positive q D C S hq
  refine (monic_raw_product_vector_comm q D F S A B₁ hq hD).eqTrans
    ((product_vector_scale_left Q T d a B A positive).eqTrans ?_)
  ipra_congr (scalarVector (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [.eqRefl Q, .eqRefl d, .eqRefl a, monic_raw_product_vector_comm q D F S B A hq hD]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueScalar
