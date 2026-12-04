import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Elimination.HeckeColengthSmithPaidPivot
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Elimination.HeckeColengthSmithRemainder

/-! The literal signed pivot product keeps the sum of the extracted
valuations as an actual scalar factor in the original residue basis. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithProductFactor

open_ipra exports
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.RuntimeWordAppend (power_positive)
open HeckeColengthMonicCommutative (monic_raw_product_vector_comm)
open HeckeColengthMonicTensor (monicProductWord)
open HeckeColengthNormalizedColumn (normalizedResidueRow normalized_residue_row_factor divisibleResidueRow)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable)
open HeckeColengthPrimePrecision (rem_of_multiple_precision)
open HeckeColengthRawPivotUnitReading (raw_packet_modulus_positive)
open HeckeColengthResidueAlgebra (productVector)
open HeckeColengthResidueScalar (product_vector_scale_left_of_coordinates monic_product_vector_scale_right
  scalar_vector_multiply scalar_vector_modulus_zero)
open HeckeColengthResidueSums (scalarVector scalar_vector_at subst_scalarVector)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor)
open TerminalJetResidueProducts (zeroCoordinates zero_coordinates_congr)

set_option autoImplicit false
set_option maxHeartbeats 780000

variable {k : ℕ} {Γ : List (Fm PTm k)}

private theorem scalar_value_congr (q d b : PTm k) {A B : PTm k} (eq : Γ ⊢[PRAAx] A ≐ B) :
    Γ ⊢[PRAAx] scalarVector q d b A ≐ scalarVector q d b B := by
  ipra_congr (scalarVector (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [.eqRefl q, .eqRefl d, .eqRefl b, eq]

private theorem scalar_factor_congr (q d A : PTm k) {a b : PTm k} (eq : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] scalarVector q d a A ≐ scalarVector q d b A := by
  ipra_congr (scalarVector (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [.eqRefl q, .eqRefl d, eq, .eqRefl A]

/-- The exact signed product has the product of the two original
common factors. Its remaining vector is computed by the same residue algebra. -/
theorem monic_signed_product_of_factored_rows (q D F S a b s V X : PTm k)
    (hq : Γ ⊢[PRAAx] le one q) (hD : Γ ⊢[PRAAx] le one D)
    (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b) :
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    let Q := modulus P
    let d := width P
    let T := productTable P C
    let Y := scalarVector Q d s (productVector Q T d (normalizedResidueRow a d V) (normalizedResidueRow b d X))
    (Γ ⊢[PRAAx] divisibleResidueRow Q d a V) → (Γ ⊢[PRAAx] divisibleResidueRow Q d b X) →
    (Γ ⊢[PRAAx] productVector Q T d V (scalarVector Q d s X) ≐ scalarVector Q d (a*b) Y) := by
  intro C P Q d T Y hV hX
  let V₀ := normalizedResidueRow a d V
  let X₀ := normalizedResidueRow b d X
  let pair := productVector Q T d V₀ X₀
  have positive := raw_packet_modulus_positive q D C S hq
  have factorV := normalized_residue_row_factor Q d a V positive ha hV
  have factorX := normalized_residue_row_factor Q d b X positive hb hX
  have left := product_vector_scale_left_of_coordinates Q T d a V₀ V X positive factorV
  have right : Γ ⊢[PRAAx] productVector Q T d V₀ X ≐ scalarVector Q d b pair :=
    (monic_raw_product_vector_comm q D F S V₀ X hq hD).eqTrans
      ((product_vector_scale_left_of_coordinates Q T d b X₀ X V₀ positive factorX).eqTrans
        (scalar_value_congr Q d b (monic_raw_product_vector_comm q D F S X₀ V₀ hq hD)))
  have exponents : Γ ⊢[PRAAx] productVector Q T d V X ≐ scalarVector Q d (a*b) pair :=
    left.eqTrans ((scalar_value_congr Q d a right).eqTrans (scalar_vector_multiply Q d a b pair positive))
  have signed := monic_product_vector_scale_right q D F S s V X hq hD
  exact signed.eqTrans ((scalar_value_congr Q d s exponents).eqTrans
    ((scalar_vector_multiply Q d s (a*b) pair positive).eqTrans
      ((scalar_factor_congr Q d pair (mul_comm s (a*b))).eqTrans
        (scalar_vector_multiply Q d (a*b) s pair positive).eqSymm)))

/-- A vector with an exact scalar multiple of the packet modulus
as a factor is zero in the same basis. -/
theorem scalar_vector_zero_of_modulus_factor (Q d b t Z : PTm k)
    (hQ : Γ ⊢[PRAAx] le one Q) (factor : Γ ⊢[PRAAx] b ≐ Q*t) :
    Γ ⊢[PRAAx] zeroCoordinates (scalarVector Q d b Z) d := by
  have exchange := (scalar_factor_congr Q d Z factor).eqTrans (scalar_vector_multiply Q d Q t Z hQ).eqSymm
  exact zero_coordinates_congr d exchange.eqSymm (scalar_vector_modulus_zero Q d (scalarVector Q d t Z) hQ)

/-- The exact scalar multiple is reduced and divisible when the
modulus is itself a multiple of the factor. -/
theorem scalar_vector_divisible_residue (Q d b t Z : PTm k)
    (hQ : Γ ⊢[PRAAx] le one Q) (hb : Γ ⊢[PRAAx] le one b)
    (precision : Γ ⊢[PRAAx] Q ≐ b*t) :
    Γ ⊢[PRAAx] divisibleResidueRow Q d b (scalarVector Q d b Z) := by
  refine .allI (.impI ?_)
  let l : PTm (k+1) := var 0
  let Δ := lt l (Syn.shift d) :: Γ.map Fm.shift
  let Q' := Syn.shift Q
  let d' := Syn.shift d
  let b' := Syn.shift b
  let t' := Syn.shift t
  let Z' := Syn.shift Z
  have live : Δ ⊢[PRAAx] lt l d' := Prf.hyp0
  have positive : Δ ⊢[PRAAx] le one Q' := (Order.shift_one_le hQ).wk
  have factorPositive : Δ ⊢[PRAAx] le one b' := (Order.shift_one_le hb).wk
  have precise : Δ ⊢[PRAAx] Q' ≐ b'*t' := by
    simpa only [Q', b', t', Fm.shift, Fm.subst_eq, Syn.shift, PTm.subst_mul] using precision.shift.wk
  let y := b'*entry Z' l
  have read := scalar_vector_at Q' d' b' Z' l live
  have reduced := lt_congr read.eqSymm (.eqRefl Q') (rem_lt y Q' positive)
  have trueMultiple : Δ ⊢[PRAAx] rem y b' ≐ zero :=
    (congrAp2 remF (zero_add y).eqSymm (.eqRefl b')).eqTrans
      ((rem_add_mul' (Common.pos_of_one_le factorPositive)).eqTrans (rem_zero b'))
  have modMod := rem_of_multiple_precision Q' b' t' y positive factorPositive precise
  have divisible := (congrAp2 remF read (.eqRefl b')).eqTrans (modMod.eqTrans trueMultiple)
  simpa only [Δ, l, Q', d', b', Z', Syn.shift, subst_entry, subst_scalarVector] using Prf.andI reduced divisible

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithProductFactor
