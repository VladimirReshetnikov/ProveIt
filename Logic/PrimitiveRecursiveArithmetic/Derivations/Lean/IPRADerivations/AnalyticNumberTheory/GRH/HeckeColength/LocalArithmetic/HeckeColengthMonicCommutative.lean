import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.LocalArithmetic.HeckeColengthMonicTensor
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthRawPivotUnitReading

/-!
# Commutativity of the generated monic residue product

Each tensor entry is a coefficient of the remainder of the power
whose exponent is the sum of the input basis indices. Exchanging
those indices preserves the literal coefficient and hence the actual
residue vector product.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthMonicCommutative

open_ipra exports
open LeanProofs.IPRA.Foundations.RuntimeAdjacentPermutationSwap (digit_congr)
open TerminalFiniteAlgebraEmbedding (basisProductEntry)
open TerminalJetResidueProducts (symmetricSlice)
open HeckeColengthMonicTensor
  (monicPowerWord monicProductWord subst_monicProductWord monic_product_table_at)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable subst_productTable)
open HeckeColengthResidueAlgebra (productVector subst_productVector product_vector_comm)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor)
open HeckeColengthRawPivotUnitReading (raw_packet_tensor_unit_fields)

set_option autoImplicit false
set_option maxHeartbeats 500000

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- The reduced power word is unchanged by exchanging the two
basis indices. -/
theorem monic_power_word_comm (q D F i j : PTm k) :
    Γ ⊢[PRAAx] monicPowerWord q D F i j ≐ monicPowerWord q D F j i := by
  have exp := congrAp2 powF (Γ := Γ) (add_comm i j) (.eqRefl q)
  unfold monicPowerWord
  exact remAt_congr (.eqRefl q) (.eqRefl D) (.eqRefl D) (.eqRefl F) exp (.eqRefl D)

/-- The actual packed monic tensor has symmetric live coefficients. -/
theorem monic_product_table_comm_at (P F i j l : PTm k)
    (hq : Γ ⊢[PRAAx] le one (modulus P)) (hD : Γ ⊢[PRAAx] le one (width P))
    (hi : Γ ⊢[PRAAx] lt i (width P)) (hj : Γ ⊢[PRAAx] lt j (width P))
    (hl : Γ ⊢[PRAAx] lt l (width P)) :
    let T := productTable P (monicProductWord (modulus P) (width P) F)
    Γ ⊢[PRAAx] basisProductEntry T i j l ≐ basisProductEntry T j i l :=
  (monic_product_table_at P F i j l hq hD hi hj hl).eqTrans
    ((digit_congr (.eqRefl (modulus P)) (monic_power_word_comm (modulus P) (width P) F i j)
      (.eqRefl l)).eqTrans (monic_product_table_at P F j i l hq hD hj hi hl).eqSymm)

private theorem monic_slice_comm (P F l : PTm k)
    (hq : Γ ⊢[PRAAx] le one (modulus P)) (hD : Γ ⊢[PRAAx] le one (width P))
    (hl : Γ ⊢[PRAAx] lt l (width P)) :
    Γ ⊢[PRAAx] symmetricSlice (productTable P (monicProductWord (modulus P) (width P) F)) (width P) l := by
  refine .allI (.impI (.allI (.impI ?_)))
  let Δ := lt (var 0) (Syn.shift (width P)) :: Γ.map Fm.shift
  let Λ := lt (var 0) (Syn.shift (Syn.shift (width P))) :: Δ.map Fm.shift
  let sh (t : PTm k) : PTm (k+2) := Syn.shift (Syn.shift t)
  let i : PTm (k+2) := Syn.shift (var 0)
  have hi : Λ ⊢[PRAAx] lt i (width (sh P)) := by
    simpa only [Λ, Δ, i, sh, Fm.shift, Syn.shift, subst_lt, subst_fstT, subst_sndT] using
      (Prf.hyp0 : Δ ⊢[PRAAx] lt (var 0) (Syn.shift (width P))).shift.wk
  have hj : Λ ⊢[PRAAx] lt (var 0) (width (sh P)) := by
    simpa only [Λ, Δ, sh, Syn.shift, subst_fstT, subst_sndT] using
      (Prf.hyp0 : Λ ⊢[PRAAx] lt (var 0) (Syn.shift (Syn.shift (width P))))
  have hq' : Λ ⊢[PRAAx] le one (modulus (sh P)) := by
    simpa [Λ, Δ, sh, Fm.shift, Syn.shift] using
      ((hq.shift.wk : Δ ⊢[PRAAx] (le one (modulus P)).shift).shift.wk)
  have hD' : Λ ⊢[PRAAx] le one (width (sh P)) := by
    simpa [Λ, Δ, sh, Fm.shift, Syn.shift] using
      ((hD.shift.wk : Δ ⊢[PRAAx] (le one (width P)).shift).shift.wk)
  have hl' : Λ ⊢[PRAAx] lt (sh l) (width (sh P)) := by
    simpa only [Λ, Δ, sh, Fm.shift, Syn.shift, subst_lt, subst_fstT, subst_sndT] using
      ((hl.shift.wk : Δ ⊢[PRAAx] (lt l (width P)).shift).shift.wk)
  simpa only [Λ, Δ, sh, i, Syn.shift, subst_productTable, subst_monicProductWord, subst_fstT, subst_sndT] using
    monic_product_table_comm_at (sh P) (sh F) i (var 0) (sh l) hq' hD' hi hj hl'

/-- The actual vector product over the monic tensor is commutative
for arbitrary input codes of its specified residue width. -/
theorem monic_product_vector_comm (P F A B : PTm k)
    (hq : Γ ⊢[PRAAx] le one (modulus P)) (hD : Γ ⊢[PRAAx] le one (width P)) :
    let D := width P
    let q := modulus P
    let T := productTable P (monicProductWord q D F)
    Γ ⊢[PRAAx] productVector q T D A B ≐ productVector q T D B A := by
  refine product_vector_comm _ _ _ A B (.allI (.impI ?_))
  let Δ := lt (var 0) (Syn.shift (width P)) :: Γ.map Fm.shift
  let P' := Syn.shift P
  let F' := Syn.shift F
  have hq' : Δ ⊢[PRAAx] le one (modulus P') := by
    simpa [Δ, P', Fm.shift, Syn.shift] using hq.shift.wk
  have hD' : Δ ⊢[PRAAx] le one (width P') := by
    simpa [Δ, P', Fm.shift, Syn.shift] using hD.shift.wk
  have hl : Δ ⊢[PRAAx] lt (var 0) (width P') := by
    simpa only [Δ, P', Syn.shift, subst_fstT, subst_sndT] using
      (Prf.hyp0 : Δ ⊢[PRAAx] lt (var 0) (Syn.shift (width P)))
  simpa only [Δ, P', F', Syn.shift, subst_productTable, subst_monicProductWord, subst_fstT, subst_sndT] using
    monic_slice_comm P' F' (var 0) hq' hD' hl

/-- The same equality holds after the original raw matrix has been
generated from that tensor. -/
theorem monic_raw_product_vector_comm (q D F S A B : PTm k)
    (hq : Γ ⊢[PRAAx] le one q) (hD : Γ ⊢[PRAAx] le one D) :
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    let T := productTable P C
    Γ ⊢[PRAAx] productVector (modulus P) T (width P) A B ≐
      productVector (modulus P) T (width P) B A := by
  let C := monicProductWord q D F
  let P := rawPacketFromTensor q D C S
  have fields := raw_packet_tensor_unit_fields (Γ := Γ) q D C S
  have tensor : Γ ⊢[PRAAx] monicProductWord (modulus P) (width P) F ≐ C := by
    ipra_congr (monicProductWord (var 0) (var 1) (var 2) : PTm 3)
      with [fields.andE₁, fields.andE₂.andE₁, .eqRefl F]
  have useRaw (X Y : PTm k) : Γ ⊢[PRAAx]
      productVector (modulus P) (productTable P (monicProductWord (modulus P) (width P) F)) (width P) X Y ≐
      productVector (modulus P) (productTable P C) (width P) X Y := by
    ipra_congr (productVector (var 0) (productTable (var 1) (var 2)) (var 3) (var 4) (var 5) : PTm 6)
      with [.eqRefl (modulus P), .eqRefl P, tensor, .eqRefl (width P), .eqRefl X, .eqRefl Y]
  have same := monic_product_vector_comm P F A B (le_congr (.eqRefl one) fields.andE₁.eqSymm hq)
    (le_congr (.eqRefl one) fields.andE₂.andE₁.eqSymm hD)
  exact (useRaw A B).eqSymm.eqTrans (same.eqTrans (useRaw B A))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthMonicCommutative
