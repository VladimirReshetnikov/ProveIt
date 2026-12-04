import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColengthMonicWordMultiplication
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColengthMonicUnitReading

/-!
# Residue vector readback for the shared-width monic operation

The literal residue product on decoded basis powers gives the decoded
result of the shared-width monic word operation. Polynomial addition
and scalar multiplication read back in the same residue basis.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthMonicResidueReadback

open_ipra exports
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit)
open HeckeColengthMonicTensor (monicProductWord subst_monicProductWord)
open HeckeColengthMonicUnitReading (power_digit)
open HeckeColengthMonicWordMultiplication (reducedWordProduct monic_tensor_reduced_word_at)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable subst_productTable)
open HeckeColengthResidueAlgebra
  (productVector subst_productVector product_vector_at packed_vectors_eq_of_entries)
open HeckeColengthSelectedDeterminant (residueWordVector residue_word_vector_at)
open TerminalJetResidueProducts
  (product_coordinate_elementary_right column_sum_elementary_left scaledCoordinates)
open HeckeColengthResidueAdd (sumVector subst_sumVector sum_vector_at)

set_option autoImplicit false
set_option maxHeartbeats 490000

variable {k : ℕ} {Γ : List (Fm PTm k)}

private theorem subst_reducedWordProduct {n : ℕ} (σ : Fin k → PTm n) (q N D F A B : PTm k) :
    Syn.subst σ (reducedWordProduct q N D F A B) =
      reducedWordProduct (Syn.subst σ q) (Syn.subst σ N) (Syn.subst σ D)
        (Syn.subst σ F) (Syn.subst σ A) (Syn.subst σ B) := by
  simp only [reducedWordProduct, subst_rmod, pmul, subst_four]

private theorem decoded_power_elementary (q D i : PTm k) (hq : Γ ⊢[PRAAx] le two q) :
    Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift D) ⟶
      entry (Syn.shift (residueWordVector q D (pw q i))) (var 0) ≐ eqb (var 0) (Syn.shift i)) := by
  refine .allI (.impI ?_)
  let Δ := lt (var 0) (Syn.shift D) :: Γ.map Fm.shift
  have hq' : Δ ⊢[PRAAx] le two (Syn.shift q) := (shift_two_le hq).wk
  have hl : Δ ⊢[PRAAx] lt (var 0) (Syn.shift D) := Prf.hyp0
  have coordinate := (residue_word_vector_at (Syn.shift q) (Syn.shift D)
    (pw (Syn.shift q) (Syn.shift i)) (var 0) hl).eqTrans
      (power_digit (Syn.shift q) (Syn.shift i) (var 0) hq')
  simpa only [Δ, Syn.shift, pw, subst_ap2, residueWordVector, TerminalRowMultiplicity.subst_digitRows]
    using coordinate

private theorem decoded_power_left (q D i : PTm k) (hq : Γ ⊢[PRAAx] le two q) :
    Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift D) ⟶
      entry (Syn.shift (residueWordVector q D (pw q i))) (var 0) ≐ eqb (Syn.shift i) (var 0)) := by
  refine .allI (.impI ?_)
  exact ((decoded_power_elementary q D i hq).allOpen.wk.impE Prf.hyp0).eqTrans
    (congrMonus (.eqRefl one) (add_comm _ _))

private theorem monic_basis_product_at (P N F i j l : PTm k)
    (hq : Γ ⊢[PRAAx] le two (modulus P)) (hD : Γ ⊢[PRAAx] le one (width P))
    (hF : Γ ⊢[PRAAx] lt F (pw (modulus P) (width P)))
    (hN : Γ ⊢[PRAAx] le (width P + width P) N)
    (hi : Γ ⊢[PRAAx] lt i (width P)) (hj : Γ ⊢[PRAAx] lt j (width P))
    (hl : Γ ⊢[PRAAx] lt l (width P)) :
    let q := modulus P
    let D := width P
    let T := productTable P (monicProductWord q D F)
    Γ ⊢[PRAAx] entry (productVector q T D (residueWordVector q D (pw q i))
      (residueWordVector q D (pw q j))) l ≐
      entry (residueWordVector q D (reducedWordProduct q N D F (pw q i) (pw q j))) l := by
  let q := modulus P
  let D := width P
  let T := productTable P (monicProductWord q D F)
  let A := residueWordVector q D (pw q i)
  let B := residueWordVector q D (pw q j)
  let R := reducedWordProduct q N D F (pw q i) (pw q j)
  have read := (product_vector_at q T D A B l hl).eqTrans
    (product_coordinate_elementary_right q T D A B j l hj (decoded_power_elementary q D j hq))
  have constant := (column_sum_elementary_left T D A i j l hi (decoded_power_left q D i hq)).eqTrans
    (monic_tensor_reduced_word_at P N F i j l hq hD hF hN hi hj hl)
  have canon : Γ ⊢[PRAAx] rem (digit q R l) q ≐ digit q R l :=
    Division.rem_idempotent (Common.pos_of_one_le (le_trans le_one_two hq))
  exact read.eqTrans ((congrAp2 remF constant (.eqRefl q)).eqTrans
    (canon.eqTrans (residue_word_vector_at q D R l hl).eqSymm))

/-- The actual tensor product of two decoded basis powers is the
complete vector code of their shared-width monic word product. -/
theorem monic_basis_product_vector (P N F i j : PTm k)
    (hq : Γ ⊢[PRAAx] le two (modulus P)) (hD : Γ ⊢[PRAAx] le one (width P))
    (hF : Γ ⊢[PRAAx] lt F (pw (modulus P) (width P)))
    (hN : Γ ⊢[PRAAx] le (width P + width P) N)
    (hi : Γ ⊢[PRAAx] lt i (width P)) (hj : Γ ⊢[PRAAx] lt j (width P)) :
    let q := modulus P
    let D := width P
    let T := productTable P (monicProductWord q D F)
    Γ ⊢[PRAAx] productVector q T D (residueWordVector q D (pw q i)) (residueWordVector q D (pw q j)) ≐
      residueWordVector q D (reducedWordProduct q N D F (pw q i) (pw q j)) := by
  refine packed_vectors_eq_of_entries (width P) _ _ ⟨_, _, rfl⟩ ⟨_, _, rfl⟩ (.allI (.impI ?_))
  let Δ := lt (var 0) (Syn.shift (width P)) :: Γ.map Fm.shift
  let P' := Syn.shift P
  let q' := modulus P'
  let D' := width P'
  have hq' : Δ ⊢[PRAAx] le two q' := by
    simpa [Δ, q', P', Syn.shift, Fm.shift] using hq.shift.wk
  have hD' : Δ ⊢[PRAAx] le one D' := by
    simpa [Δ, D', P', Syn.shift, Fm.shift] using hD.shift.wk
  have hF' : Δ ⊢[PRAAx] lt (Syn.shift F) (pw q' D') := by
    simpa only [Δ, D', q', P', Fm.shift, Syn.shift, subst_lt, subst_ap2, subst_fstT, subst_sndT] using hF.shift.wk
  have hN' : Δ ⊢[PRAAx] le (D'+D') (Syn.shift N) := by
    simpa only [Δ, D', P', Fm.shift, Syn.shift, subst_le, PTm.subst_add, subst_fstT, subst_sndT] using hN.shift.wk
  have hi' : Δ ⊢[PRAAx] lt (Syn.shift i) D' := by
    simpa only [Δ, D', P', Fm.shift, Syn.shift, subst_lt, subst_fstT, subst_sndT] using hi.shift.wk
  have hj' : Δ ⊢[PRAAx] lt (Syn.shift j) D' := by
    simpa only [Δ, D', P', Fm.shift, Syn.shift, subst_lt, subst_fstT, subst_sndT] using hj.shift.wk
  have live : Δ ⊢[PRAAx] lt (var 0) D' := by
    simpa only [Δ, D', P', Syn.shift, subst_fstT, subst_sndT] using
      (Prf.hyp0 : Δ ⊢[PRAAx] lt (var 0) (Syn.shift (width P)))
  simpa only [Δ, q', D', P', Syn.shift, subst_productVector, subst_productTable, subst_monicProductWord,
    subst_reducedWordProduct, subst_fstT, subst_sndT, residueWordVector,
    TerminalRowMultiplicity.subst_digitRows, subst_ap2] using
    monic_basis_product_at P' (Syn.shift N) (Syn.shift F) (Syn.shift i) (Syn.shift j) (var 0)
      hq' hD' hF' hN' hi' hj' live

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthMonicResidueReadback
