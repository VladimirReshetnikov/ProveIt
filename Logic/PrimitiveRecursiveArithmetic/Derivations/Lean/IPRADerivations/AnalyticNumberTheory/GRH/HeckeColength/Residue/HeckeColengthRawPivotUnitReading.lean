import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Source.HeckeColengthMixedRadixRawMinor
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Carry.HeckeColengthPivotUnitReading
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueUnitDeterminant

/-!
# The checked pivot determinant of the generated raw packet

The tensor unit search runs before the original matrix entries are
generated. The generated packet keeps its modulus, basis width, and
exact selected word. The same certificate therefore supplies the unit
laws for the actual pivot matrix.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthRawPivotUnitReading

open_ipra exports
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open HeckeColengthMixedRadixRawMinor (mixed_radix_raw_packet_fields)
open HeckeColengthPackedMinor (modulus width unitWord residuePacket)
open HeckeColengthPackedProducts (productTable)
open HeckeColengthPivotMatrix (unitVector pivotMatrix)
open HeckeColengthPivotUnitReading (pivot_determinant_with_certified_unit)
open HeckeColengthQuotientWitness (scaledUnit)
open HeckeColengthResidueDeterminant (residueDeterminant)
open HeckeColengthResidueUnitDeterminant (residueDimensions rawPacketFromTensor)
open HeckeColengthResidueUnitLaws (unit_certificate_dimensions)
open HeckeColengthResidueUnitSearch (unitBit subst_unitBit residueUnitWord residue_unit_word_accepted)

set_option autoImplicit false
set_option maxHeartbeats 430000

variable {k : ℕ} {Γ : List (Fm PTm k)}

private theorem seed_fields (q D U : PTm k) :
    let P := residuePacket q D zero zero U
    Γ ⊢[PRAAx] (modulus P ≐ q) ⋏ (width P ≐ D) ⋏ (unitWord P ≐ U) := by
  have readDims := fst_pair (Γ := Γ) (pairT q D) (pairT zero (pairT zero U))
  have readTail := snd_pair (Γ := Γ) (pairT q D) (pairT zero (pairT zero U))
  have readWord := (congrSnd ((congrSnd readTail).eqTrans (snd_pair zero (pairT zero U)))).eqTrans
    (snd_pair zero U)
  exact .andI ((congrFst readDims).eqTrans (fst_pair q D))
    (.andI ((congrSnd readDims).eqTrans (snd_pair q D)) readWord)

/-- The generated raw matrix retains the exact unit word from its
dimension-only search and the same two tensor dimensions. -/
theorem raw_packet_tensor_unit_fields (q D C S : PTm k) :
    let P := rawPacketFromTensor q D C S
    Γ ⊢[PRAAx] (modulus P ≐ q) ⋏ (width P ≐ D) ⋏
      (unitWord P ≐ residueUnitWord (residueDimensions q D) C) := by
  let U := residueUnitWord (residueDimensions q D) C
  let seed := residuePacket q D zero zero U
  have fields := mixed_radix_raw_packet_fields (Γ := Γ) seed C S
  have base := seed_fields (Γ := Γ) q D U
  exact .andI (fields.andE₁.eqTrans base.andE₁)
    (.andI (fields.andE₂.andE₁.eqTrans base.andE₂.andE₁)
      (fields.andE₂.andE₂.andE₂.andE₂.eqTrans base.andE₂.andE₂))

theorem raw_packet_modulus_positive (q D C S : PTm k) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] le one (modulus (rawPacketFromTensor q D C S)) :=
  le_congr (.eqRefl one) (raw_packet_tensor_unit_fields (Γ := Γ) q D C S).andE₁.eqSymm hq

/-- The success of the original search certifies the actual generated
packet's literal word against that same packed tensor. -/
theorem raw_packet_tensor_unit_certified (q D C S : PTm k)
    (hFound : Γ ⊢[PRAAx] lt (residueUnitWord (residueDimensions q D) C) (pw q D)) :
    let P := rawPacketFromTensor q D C S
    Γ ⊢[PRAAx] unitBit P C (unitWord P) ≐ one := by
  let P₀ := residueDimensions q D
  let U := residueUnitWord P₀ C
  let P := rawPacketFromTensor q D C S
  have base := seed_fields (Γ := Γ) q D zero
  have fields := raw_packet_tensor_unit_fields (Γ := Γ) q D C S
  have interval : Γ ⊢[PRAAx] pw q D ≐ pw (modulus P₀) (width P₀) :=
    congrAp2 powF base.andE₂.andE₁.eqSymm base.andE₁.eqSymm
  have checked := residue_unit_word_accepted P₀ C (lt_congr (.eqRefl U) interval hFound)
  have accepted := unit_certificate_dimensions P₀ P C U (base.andE₁.eqTrans fields.andE₁.eqSymm)
    (base.andE₂.andE₁.eqTrans fields.andE₂.andE₁.eqSymm) checked
  have word : Γ ⊢[PRAAx] unitBit P C (unitWord P) ≐ unitBit P C U := by
    ipra_congr (unitBit (var 0) (var 1) (var 2) : PTm 3) with [.eqRefl P, .eqRefl C, fields.andE₂.andE₂]
  exact word.eqTrans accepted

/-- The source-generated raw packet supplies the actual unit in the
literal pivot determinant, from success of the original bounded search. -/
theorem raw_packet_pivot_determinant (q D C S F a p m l : PTm k)
    (hp : Γ ⊢[PRAAx] lt p m) (hl : Γ ⊢[PRAAx] lt l D) (hq : Γ ⊢[PRAAx] le one q)
    (hFound : Γ ⊢[PRAAx] lt (residueUnitWord (residueDimensions q D) C) (pw q D)) :
    let P := rawPacketFromTensor q D C S
    Γ ⊢[PRAAx] entry (residueDeterminant (modulus P) (productTable P C) (width P) (unitVector P)
      (pivotMatrix P C F a p m) m) l ≐ entry (scaledUnit P a) l := by
  let P := rawPacketFromTensor q D C S
  have fields := raw_packet_tensor_unit_fields (Γ := Γ) q D C S
  exact pivot_determinant_with_certified_unit P C F a p m l hp
    (lt_congr (.eqRefl l) fields.andE₂.andE₁.eqSymm hl)
    (le_congr (.eqRefl one) fields.andE₁.eqSymm hq)
    (raw_packet_tensor_unit_certified q D C S hFound)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthRawPivotUnitReading
