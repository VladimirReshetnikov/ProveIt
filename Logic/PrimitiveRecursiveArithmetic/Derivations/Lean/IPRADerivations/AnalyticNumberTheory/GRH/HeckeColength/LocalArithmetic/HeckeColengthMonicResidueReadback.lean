import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.LocalArithmetic.HeckeColengthMonicWordMultiplication
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.LocalArithmetic.HeckeColengthMonicUnitReading
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.LocalArithmetic.HeckeColengthMonicCommutative

/-!
# Residue vector readback for the shared-width monic operation

The literal residue product on decoded basis powers gives the decoded
result of the shared-width monic word operation. Polynomial addition
and scalar multiplication read back in the same residue basis.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthMonicResidueReadback

open_ipra exports
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit)
open LeanProofs.IPRA.Foundations.RuntimeWordAppend (append append_bound digit_new digit_before remainder_small)
open HeckeColengthMonicTensor (monicProductWord subst_monicProductWord)
open HeckeColengthMonicCommutative (monic_product_vector_comm)
open HeckeColengthMonicUnitReading (power_digit)
open HeckeColengthMonicWordMultiplication (reducedWordProduct monic_tensor_reduced_word_at reduced_word_product_lt reduced_word_product_assoc)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable subst_productTable)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor)
open HeckeColengthRawPivotUnitReading (raw_packet_tensor_unit_fields)
open HeckeColengthResidueAlgebra
  (productVector subst_productVector product_vector_at packed_vectors_eq_of_entries)
open HeckeColengthSelectedDeterminant (residueWordVector residue_word_vector_at)
open TerminalJetResidueProducts
  (product_coordinate_elementary_right column_sum_elementary_left scaledCoordinates zeroCoordinates
    product_coordinate_zero product_coordinate_scale_left)
open HeckeColengthResidueAdd (sumVector subst_sumVector sum_vector_at product_vector_add_right)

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

private theorem decoded_word_congr (q D : PTm k) {A B : PTm k} (h : Γ ⊢[PRAAx] A ≐ B) :
    Γ ⊢[PRAAx] residueWordVector q D A ≐ residueWordVector q D B := by
  ipra_congr (TerminalRowMultiplicity.digitRows (var 0) (var 1) (var 2) : PTm 3)
    with [.eqRefl q, .eqRefl D, h]

/-- Decoding a polynomial sum reads exactly as the residue vector sum
in the same basis width. -/
theorem decoded_word_add (q N D A B : PTm k)
    (hq : Γ ⊢[PRAAx] le one q) (hDN : Γ ⊢[PRAAx] le D N) :
    Γ ⊢[PRAAx] residueWordVector q D (padd q N A B) ≐
      sumVector q D (residueWordVector q D A) (residueWordVector q D B) := by
  refine packed_vectors_eq_of_entries D _ _ ⟨_, _, rfl⟩ ⟨_, _, rfl⟩ (.allI (.impI ?_))
  let Δ := lt (var 0) (Syn.shift D) :: Γ.map Fm.shift
  let q' := Syn.shift q
  let N' := Syn.shift N
  let D' := Syn.shift D
  let A' := Syn.shift A
  let B' := Syn.shift B
  let l : PTm (k+1) := var 0
  have live : Δ ⊢[PRAAx] lt l D' := Prf.hyp0
  have hq' : Δ ⊢[PRAAx] le one q' := (Order.shift_one_le hq).wk
  have bound : Δ ⊢[PRAAx] lt l N' := lt_of_lt_of_le live (Order.shift_le hDN).wk
  have left := (residue_word_vector_at q' D' (padd q' N' A' B') l live).eqTrans
    (padd_coef q' N' A' B' hq' bound)
  have right := (sum_vector_at q' D' (residueWordVector q' D' A') (residueWordVector q' D' B') l live).eqTrans
    (congrAp2 remF (congrAdd (residue_word_vector_at q' D' A' l live)
      (residue_word_vector_at q' D' B' l live)) (.eqRefl q'))
  simpa only [Δ, q', N', D', A', B', l, padd, subst_four, Syn.shift, subst_sumVector, residueWordVector,
    TerminalRowMultiplicity.subst_digitRows] using left.eqTrans right.eqSymm

private theorem decoded_word_scale_at (q N D c A l : PTm k)
    (hq : Γ ⊢[PRAAx] le one q) (hDN : Γ ⊢[PRAAx] le D N) (hl : Γ ⊢[PRAAx] lt l D) :
    Γ ⊢[PRAAx] entry (residueWordVector q D (psmul q N c A)) l ≐
      rem (c * entry (residueWordVector q D A) l) q :=
  (residue_word_vector_at q D (psmul q N c A) l hl).eqTrans
    ((psmul_coef q N c A hq (lt_of_lt_of_le hl hDN)).eqTrans
      (congrAp2 remF (congrMul (.eqRefl c) (residue_word_vector_at q D A l hl).eqSymm) (.eqRefl q)))

/-- Polynomial scalar multiplication reads as entrywise scalar
multiplication at the same residue precision. -/
theorem decoded_word_scale (q N D c A : PTm k)
    (hq : Γ ⊢[PRAAx] le one q) (hDN : Γ ⊢[PRAAx] le D N) :
    Γ ⊢[PRAAx] scaledCoordinates q D c (residueWordVector q D A)
      (residueWordVector q D (psmul q N c A)) := by
  refine .allI (.impI ?_)
  let Δ := lt (var 0) (Syn.shift D) :: Γ.map Fm.shift
  have hq' : Δ ⊢[PRAAx] le one (Syn.shift q) := (Order.shift_one_le hq).wk
  have hDN' : Δ ⊢[PRAAx] le (Syn.shift D) (Syn.shift N) := (Order.shift_le hDN).wk
  simpa only [Δ, psmul, subst_four, Syn.shift, residueWordVector, TerminalRowMultiplicity.subst_digitRows] using
    decoded_word_scale_at (Syn.shift q) (Syn.shift N) (Syn.shift D) (Syn.shift c) (Syn.shift A)
      (var 0) hq' hDN' Prf.hyp0

private theorem reduced_word_product_add_right (q N D F A B C : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] lt F (pw q D)) (hD : Γ ⊢[PRAAx] le D N) :
    Γ ⊢[PRAAx] reducedWordProduct q N D F A (padd q N B C) ≐
      padd q N (reducedWordProduct q N D F A B) (reducedWordProduct q N D F A C) := by
  have hp := le_trans le_one_two hq
  exact (rmod_congr_arg (pmul_add_right q N A B C hp)).eqTrans
    (red_add hq hF hD (pmul_lt _ _ _ _ hp) (pmul_lt _ _ _ _ hp))

private theorem reduced_word_product_smul_right (q N D F A B c : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] lt F (pw q D)) (hD : Γ ⊢[PRAAx] le D N) :
    Γ ⊢[PRAAx] reducedWordProduct q N D F A (psmul q N c B) ≐
      psmul q N c (reducedWordProduct q N D F A B) := by
  have hp := le_trans le_one_two hq
  have reorder : Γ ⊢[PRAAx] pmul q N A (psmul q N c B) ≐ psmul q N c (pmul q N A B) :=
    (pmul_comm q N A (psmul q N c B) hp).eqTrans
      ((pmul_psmul_left q N hp c B A).eqTrans
        (four_congr smulProg (.eqRefl q) (.eqRefl N) (.eqRefl c) (pmul_comm q N B A hp)))
  exact (rmod_congr_arg reorder).eqTrans (red_smul hq hF hD c (pmul_lt _ _ _ _ hp))

private theorem append_as_polynomial_sum (q N i A c : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (hi : Γ ⊢[PRAAx] lt i N)
    (hA : Γ ⊢[PRAAx] lt A (pw q i)) (hc : Γ ⊢[PRAAx] lt c q) :
    Γ ⊢[PRAAx] padd q N A (psmul q N c (pw q i)) ≐ append q i A c := by
  have hp := le_trans le_one_two hq
  have hFit := append_bound q i A c hA hc
  refine word_ext hp (padd_lt _ _ _ _ hp) (lt_of_lt_of_le hFit (pw_le_pw_exp hp hi)) ?_
  have shiftAppend : Syn.shift (append q i A c) =
      append (Syn.shift q) (Syn.shift i) (Syn.shift A) (Syn.shift c) := by
    simp only [append, Syn.shift, PTm.subst_add, PTm.subst_mul, pw, subst_ap2]
  simp only [padd, psmul, shift_four, shiftAppend, shf_pw]
  let Δ := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift
  let q' := Syn.shift q
  let N' := Syn.shift N
  let i' := Syn.shift i
  let A' := Syn.shift A
  let c' := Syn.shift c
  let j : PTm (k+1) := var 0
  have hq' : Δ ⊢[PRAAx] le two q' := (shift_two_le hq).wk
  have hp' : Δ ⊢[PRAAx] le one q' := (Order.shift_one_le hp).wk
  have hA' : Δ ⊢[PRAAx] lt A' (pw q' i') := (shift_lt_pw hA).wk
  have hc' : Δ ⊢[PRAAx] lt c' q' := (Order.shift_lt hc).wk
  have fit' : Δ ⊢[PRAAx] lt (append q' i' A' c') (pw q' (succ i')) :=
    append_bound q' i' A' c' hA' hc'
  have hJ : Δ ⊢[PRAAx] lt j N' := Prf.hyp0
  have scale : Δ ⊢[PRAAx] coef q' (psmul q' N' c' (pw q' i')) j ≐ rem (c' * eqb j i') q' :=
    (psmul_coef q' N' c' (pw q' i') hp' hJ).eqTrans
      (congrAp2 remF (congrMul (.eqRefl c') (power_digit q' i' j hq')) (.eqRefl q'))
  refine (padd_coef q' N' A' (psmul q' N' c' (pw q' i')) hp' hJ).eqTrans
    ((congrAp2 remF (congrAdd (.eqRefl _) scale) (.eqRefl q')).eqTrans ?_)
  have pos := Common.pos_of_one_le hp'
  refine .orE (lt_or_le j i') ?_ ?_
  · have hzero : lt j i' :: Δ ⊢[PRAAx] rem (c' * eqb j i') q' ≐ zero :=
      (congrAp2 remF (mul_eq_zero_of_right (eqb_zero_of_lt Prf.hyp0)) (.eqRefl q')).eqTrans (rem_zero q')
    exact (congrAp2 remF ((congrAdd (.eqRefl _) hzero).eqTrans (add_zero _)) (.eqRefl q')).eqTrans
      ((Division.rem_idempotent pos.wk).eqTrans (digit_before q' i' A' c' j hp'.wk Prf.hyp0).eqSymm)
  · refine .orE (lt_or_eq_of_le Prf.hyp0) ?_ ?_
    · let Ξ := lt i' j :: le i' j :: Δ
      have atZero : Ξ ⊢[PRAAx] coef q' A' j ≐ zero := coef_high_zero hp'.wk.wk hA'.wk.wk (le_of_lt Prf.hyp0)
      have apart : Ξ ⊢[PRAAx] rem (c' * eqb j i') q' ≐ zero :=
        (congrAp2 remF (mul_eq_zero_of_right (eqb_zero_of_gt Prf.hyp0)) (.eqRefl q')).eqTrans (rem_zero q')
      exact (congrAp2 remF ((congrAdd atZero apart).eqTrans (zero_add zero)) (.eqRefl q')).eqTrans
        ((rem_zero q').eqTrans (coef_high_zero hp'.wk.wk fit'.wk.wk Prf.hyp0).eqSymm)
    · have same : (i' ≐ j) :: le i' j :: Δ ⊢[PRAAx] i' ≐ j := Prf.hyp0
      have atZero : (i' ≐ j) :: le i' j :: Δ ⊢[PRAAx] coef q' A' j ≐ zero :=
        coef_high_zero hp'.wk.wk hA'.wk.wk Prf.hyp0.wk
      have value := (congrAp2 remF ((congrMul (.eqRefl c') (eqb_of_eq same.eqSymm)).eqTrans
        (by ipra_ring)) (.eqRefl q')).eqTrans (remainder_small q' c' hp'.wk.wk hc'.wk.wk)
      have appendDigit := (coef_congr (.eqRefl q') (.eqRefl _) same.eqSymm).eqTrans
        (digit_new q' i' A' c' hp'.wk.wk hA'.wk.wk hc'.wk.wk)
      exact (congrAp2 remF ((congrAdd atZero value).eqTrans (zero_add c')) (.eqRefl q')).eqTrans
        ((remainder_small q' c' hp'.wk.wk hc'.wk.wk).eqTrans appendDigit.eqSymm)

/-- Extending a radix prefix by one place is exact polynomial addition
of the old prefix and the newly read scalar basis power. -/
theorem prefix_succ_as_polynomial_sum (q N A i : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] rem A (pw q (succ i)) ≐
      padd q N (rem A (pw q i)) (psmul q N (digit q A i) (pw q i)) := by
  let U := pw q i
  let c := digit q A i
  let R := rem A U
  have hp := le_trans le_one_two hq
  have hU := Common.pos_of_one_le (pw_one_le hp i)
  have hq' := Common.pos_of_one_le hp
  have exchange : Γ ⊢[PRAAx] U*c+R ≐ append q i R c :=
    (congrAdd (mul_comm U c) (.eqRefl R)).eqTrans (add_comm (c*U) R)
  have appendEq : Γ ⊢[PRAAx] rem A (pw q (succ i)) ≐ append q i R c :=
    (congrAp2 remF (.eqRefl A) (pw_succ q i)).eqTrans
      ((Division.div_mod_mul (x := A) hU hq').andE₂.eqTrans exchange)
  exact appendEq.eqTrans
    (append_as_polynomial_sum q N i R c hq hi (rem_pw_lt hp) (rem_lt _ _ hp)).eqSymm

/-- The literal basis-tensor product agrees with the reduced
polynomial operation on these two packed words. -/
def wordProductReadback (P N F A B : PTm k) : Fm PTm k :=
  let q := modulus P
  let D := width P
  let T := productTable P (monicProductWord q D F)
  productVector q T D (residueWordVector q D A) (residueWordVector q D B) ≐
    residueWordVector q D (reducedWordProduct q N D F A B)

@[simp] theorem subst_wordProductReadback {n : ℕ} (σ : Fin k → PTm n) (P N F A B : PTm k) :
    (wordProductReadback P N F A B).subst σ =
      wordProductReadback (Syn.subst σ P) (Syn.subst σ N) (Syn.subst σ F) (Syn.subst σ A) (Syn.subst σ B) := by
  simp only [wordProductReadback, Fm.subst_eq, subst_productVector, subst_productTable, subst_monicProductWord,
    residueWordVector, TerminalRowMultiplicity.subst_digitRows, subst_reducedWordProduct, subst_fstT, subst_sndT]

private theorem product_right_congr (q T D A : PTm k) {B B' : PTm k} (h : Γ ⊢[PRAAx] B ≐ B') :
    Γ ⊢[PRAAx] productVector q T D A B ≐ productVector q T D A B' := by
  ipra_congr (productVector (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [.eqRefl q, .eqRefl T, .eqRefl D, .eqRefl A, h]

private theorem word_product_readback_congr (P N F A : PTm k) {B B' : PTm k}
    (h : Γ ⊢[PRAAx] B ≐ B') (read : Γ ⊢[PRAAx] wordProductReadback P N F A B') :
    Γ ⊢[PRAAx] wordProductReadback P N F A B := by
  let q := modulus P
  let D := width P
  let T := productTable P (monicProductWord q D F)
  have same : Γ ⊢[PRAAx] reducedWordProduct q N D F A B ≐ reducedWordProduct q N D F A B' :=
    rmod_congr_arg (four_congr mulProg (.eqRefl q) (.eqRefl N) (.eqRefl A) h)
  exact (product_right_congr q T D (residueWordVector q D A) (decoded_word_congr q D h)).eqTrans
    (read.eqTrans (decoded_word_congr q D same.eqSymm))

private theorem decoded_zero_coordinates (q D : PTm k) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] zeroCoordinates (residueWordVector q D zero) D := by
  refine .allI (.impI ?_)
  let Δ := lt (var 0) (Syn.shift D) :: Γ.map Fm.shift
  have hq' : Δ ⊢[PRAAx] le one (Syn.shift q) := (Order.shift_one_le hq).wk
  have eq := (residue_word_vector_at (Syn.shift q) (Syn.shift D) zero (var 0)
    (Prf.hyp0 : Δ ⊢[PRAAx] lt (var 0) (Syn.shift D))).eqTrans (coef_zero_word hq' (var 0))
  simpa only [Δ, Syn.shift, residueWordVector, TerminalRowMultiplicity.subst_digitRows,
    ConciseIPRA.PTm.subst_zero] using eq

/-- The literal tensor product reads the polynomial product with the
zero word, at every live coordinate and as a complete vector code. -/
theorem word_product_readback_zero (P N F A : PTm k)
    (hq : Γ ⊢[PRAAx] le two (modulus P)) (hF : Γ ⊢[PRAAx] lt F (pw (modulus P) (width P)))
    (hDN : Γ ⊢[PRAAx] le (width P) N) :
    Γ ⊢[PRAAx] wordProductReadback P N F A zero := by
  let q := modulus P
  let D := width P
  let T := productTable P (monicProductWord q D F)
  let V := residueWordVector q D
  have hp : Γ ⊢[PRAAx] le one q := le_trans le_one_two hq
  have redZero : Γ ⊢[PRAAx] reducedWordProduct q N D F A zero ≐ zero :=
    (rmod_congr_arg ((pmul_comm q N A zero hp).eqTrans (pmul_zero_left q N A hp))).eqTrans
      (rmod_low hq hF hDN (zero_lt_pw hp D))
  have code : Γ ⊢[PRAAx] productVector q T D (V A) (V zero) ≐ V zero := by
    refine packed_vectors_eq_of_entries D _ _ ⟨_, _, rfl⟩ ⟨_, _, rfl⟩ (.allI (.impI ?_))
    let Δ := lt (var 0) (Syn.shift D) :: Γ.map Fm.shift
    let q' := Syn.shift q
    let T' := Syn.shift T
    let D' := Syn.shift D
    let A' := Syn.shift A
    let Z := residueWordVector q' D' zero
    have hl : Δ ⊢[PRAAx] lt (var 0) D' := Prf.hyp0
    have hq' : Δ ⊢[PRAAx] le one q' := (Order.shift_one_le hp).wk
    have read := (product_vector_at q' T' D' (residueWordVector q' D' A') Z (var 0) hl).eqTrans
      (product_coordinate_zero q' T' D' (residueWordVector q' D' A') Z (var 0) (.orI₂ (decoded_zero_coordinates q' D' hq')))
    have zeroRead := (residue_word_vector_at q' D' zero (var 0) hl).eqTrans (coef_zero_word hq' (var 0))
    simpa only [Δ, V, Z, q', T', D', A', Syn.shift, subst_productVector, residueWordVector,
      TerminalRowMultiplicity.subst_digitRows, ConciseIPRA.PTm.subst_zero] using read.eqTrans zeroRead.eqSymm
  exact code.eqTrans (decoded_word_congr q D redZero.eqSymm)

/-- Right-input readback is closed under adding the indicated two
packed words at the common working width. -/
theorem word_product_readback_add (P N F A B C : PTm k)
    (hq : Γ ⊢[PRAAx] le two (modulus P)) (hF : Γ ⊢[PRAAx] lt F (pw (modulus P) (width P)))
    (hDN : Γ ⊢[PRAAx] le (width P) N)
    (hB : Γ ⊢[PRAAx] wordProductReadback P N F A B) (hC : Γ ⊢[PRAAx] wordProductReadback P N F A C) :
    Γ ⊢[PRAAx] wordProductReadback P N F A (padd (modulus P) N B C) := by
  let q := modulus P
  let D := width P
  let T := productTable P (monicProductWord q D F)
  let V := residueWordVector q D
  let R := reducedWordProduct q N D F A
  have hp : Γ ⊢[PRAAx] le one q := le_trans le_one_two hq
  have weights : Γ ⊢[PRAAx] sumVector q D (productVector q T D (V A) (V B)) (productVector q T D (V A) (V C)) ≐
      sumVector q D (V (R B)) (V (R C)) := by
    ipra_congr (sumVector (var 0) (var 1) (var 2) (var 3) : PTm 4)
      with [.eqRefl q, .eqRefl D, hB, hC]
  have eq := product_right_congr q T D (V A) (decoded_word_add q N D B C hp hDN)
  exact eq.eqTrans ((product_vector_add_right q T D (V A) (V B) (V C) hp).eqTrans
    (weights.eqTrans ((decoded_word_add q N D (R B) (R C) hp hDN).eqSymm.eqTrans
      (decoded_word_congr q D (reduced_word_product_add_right q N D F A B C hq hF hDN).eqSymm))))

/-- Right-input readback is closed under a scalar multiple of the
same packed word. -/
theorem word_product_readback_scale (P N F A B c : PTm k)
    (hq : Γ ⊢[PRAAx] le two (modulus P)) (hD : Γ ⊢[PRAAx] le one (width P))
    (hF : Γ ⊢[PRAAx] lt F (pw (modulus P) (width P))) (hDN : Γ ⊢[PRAAx] le (width P) N)
    (hB : Γ ⊢[PRAAx] wordProductReadback P N F A B) :
    Γ ⊢[PRAAx] wordProductReadback P N F A (psmul (modulus P) N c B) := by
  let q := modulus P
  let D := width P
  let T := productTable P (monicProductWord q D F)
  let V := residueWordVector q D
  let R := reducedWordProduct q N D F A B
  let S := psmul q N c B
  have hp : Γ ⊢[PRAAx] le one q := le_trans le_one_two hq
  have eqB : Γ ⊢[PRAAx] productVector q T D (V B) (V A) ≐ V R :=
    (monic_product_vector_comm P F (V B) (V A) hp hD).eqTrans hB
  have scalar : Γ ⊢[PRAAx] productVector q T D (V S) (V A) ≐ V (psmul q N c R) := by
    refine packed_vectors_eq_of_entries D _ _ ⟨_, _, rfl⟩ ⟨_, _, rfl⟩ (.allI (.impI ?_))
    let Δ := lt (var 0) (Syn.shift D) :: Γ.map Fm.shift
    let q' := Syn.shift q
    let T' := Syn.shift T
    let D' := Syn.shift D
    let N' := Syn.shift N
    let c' := Syn.shift c
    let A' := Syn.shift A
    let B' := Syn.shift B
    let R' := Syn.shift R
    let V' := residueWordVector q' D'
    let S' := psmul q' N' c' B'
    let l : PTm (k+1) := var 0
    have live : Δ ⊢[PRAAx] lt l D' := Prf.hyp0
    have hp' : Δ ⊢[PRAAx] le one q' := (Order.shift_one_le hp).wk
    have hDN' : Δ ⊢[PRAAx] le D' N' := (Order.shift_le hDN).wk
    have eqB' : Δ ⊢[PRAAx] productVector q' T' D' (V' B') (V' A') ≐ V' R' := by
      simpa only [Δ, q', T', D', A', B', R', V, V', Fm.shift, Fm.subst_eq, Syn.shift, subst_productVector,
        residueWordVector, TerminalRowMultiplicity.subst_digitRows] using eqB.shift.wk
    have read := (product_vector_at q' T' D' (V' B') (V' A') l live).eqSymm.eqTrans
      (entry_congr eqB' (.eqRefl l))
    have operation := (product_vector_at q' T' D' (V' S') (V' A') l live).eqTrans
      ((product_coordinate_scale_left q' T' D' (V' B') (V' S') (V' A') c' l hp'
        (decoded_word_scale q' N' D' c' B' hp' hDN')).eqTrans
        (congrAp2 remF (congrMul (.eqRefl c') read) (.eqRefl q')))
    simpa only [Δ, V, V', S, S', l, q', T', D', N', c', A', B', R', psmul, subst_four, Syn.shift,
      subst_productVector, residueWordVector, TerminalRowMultiplicity.subst_digitRows] using
      operation.eqTrans (decoded_word_scale_at q' N' D' c' R' l hp' hDN' live).eqSymm
  exact (monic_product_vector_comm P F (V A) (V S) hp hD).eqTrans (scalar.eqTrans
    (decoded_word_congr q D (reduced_word_product_smul_right q N D F A B c hq hF hDN).eqSymm))

/-- The basis-power readback for one fixed left word extends to every
right word that fits in the given basis width. -/
theorem word_product_readback_from_powers (P N F A B : PTm k)
    (hq : Γ ⊢[PRAAx] le two (modulus P)) (hD : Γ ⊢[PRAAx] le one (width P))
    (hF : Γ ⊢[PRAAx] lt F (pw (modulus P) (width P))) (hDN : Γ ⊢[PRAAx] le (width P) N)
    (hB : Γ ⊢[PRAAx] lt B (pw (modulus P) (width P)))
    (powers : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift (width P)) ⟶
      wordProductReadback (Syn.shift P) (Syn.shift N) (Syn.shift F) (Syn.shift A)
        (pw (modulus (Syn.shift P)) (var 0)))) :
    Γ ⊢[PRAAx] wordProductReadback P N F A B := by
  let q := modulus P
  let D := width P
  let P' := Syn.shift P
  let q' := modulus P'
  let N' := Syn.shift N
  let F' := Syn.shift F
  let A' := Syn.shift A
  let B' := Syn.shift B
  let i : PTm (k+1) := var 0
  let I := wordProductReadback P' N' F' A' (rem B' (pw q' i))
  have atD : Γ ⊢[PRAAx] I.subst (Syn.inst D) := by
    refine qfIndUpTo D (by unfold I wordProductReadback; trivial) ?_ ?_
    · have eq : Γ ⊢[PRAAx] rem B (pw q zero) ≐ zero :=
        (congrAp2 remF (.eqRefl B) (pw_zero q)).eqTrans (rem_one B)
      have base := word_product_readback_congr P N F A eq (word_product_readback_zero P N F A hq hF hDN)
      simpa only [I, i, P', N', F', A', B', q', q, subst_wordProductReadback,
        subst_ap2, subst_fstT, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using base
    · refine .impI ?_
      let Δ := lt i (Syn.shift D) :: I :: Γ.map Fm.shift
      let D' := width P'
      have hq' : Δ ⊢[PRAAx] le two q' := by simpa [Δ, i, q', P', Syn.shift, Fm.shift] using hq.shift.wk.wk
      have hD' : Δ ⊢[PRAAx] le one D' := by simpa [Δ, i, D', P', Syn.shift, Fm.shift] using hD.shift.wk.wk
      have hF' : Δ ⊢[PRAAx] lt F' (pw q' D') := by
        simpa only [Δ, i, F', q', D', P', Fm.shift, Syn.shift, subst_lt, subst_ap2, subst_fstT, subst_sndT]
          using hF.shift.wk.wk
      have hDN' : Δ ⊢[PRAAx] le D' N' := by
        simpa only [Δ, i, D', N', P', Fm.shift, Syn.shift, subst_le, subst_fstT, subst_sndT] using hDN.shift.wk.wk
      have live : Δ ⊢[PRAAx] lt i (Syn.shift D) := Prf.hyp0
      have iN : Δ ⊢[PRAAx] lt i N' := lt_of_lt_of_le live (Order.shift_le hDN).wk.wk
      have atPower : Δ ⊢[PRAAx] wordProductReadback P' N' F' A' (pw q' i) :=
        powers.allOpen.wk.wk.impE live
      have scale := word_product_readback_scale P' N' F' A' (pw q' i) (digit q' B' i) hq' hD' hF' hDN' atPower
      have add := word_product_readback_add P' N' F' A' (rem B' (pw q' i))
        (psmul q' N' (digit q' B' i) (pw q' i)) hq' hF' hDN' (Prf.hyp0.wk : Δ ⊢[PRAAx] I) scale
      have next := word_product_readback_congr P' N' F' A' (prefix_succ_as_polynomial_sum q' N' B' i hq' iN) add
      simpa only [Δ, I, i, P', N', F', A', B', q', subst_wordProductReadback,
        subst_ap2, subst_fstT, subst_repl_shift, Syn.subst_var, Syn.repl_zero] using next
  have completed : Γ ⊢[PRAAx] wordProductReadback P N F A (rem B (pw q D)) := by
    simpa only [I, i, P', N', F', A', B', q', q, subst_wordProductReadback,
      subst_ap2, subst_fstT, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using atD
  have positive := Common.pos_of_one_le (pw_one_le (le_trans le_one_two hq) D)
  exact word_product_readback_congr P N F A (Division.div_mod_of_lt positive hB).andE₂.eqSymm completed

private theorem word_product_readback_swap (P N F A B : PTm k)
    (hq : Γ ⊢[PRAAx] le one (modulus P)) (hD : Γ ⊢[PRAAx] le one (width P))
    (h : Γ ⊢[PRAAx] wordProductReadback P N F B A) :
    Γ ⊢[PRAAx] wordProductReadback P N F A B := by
  let q := modulus P
  let D := width P
  have polynomial : Γ ⊢[PRAAx] reducedWordProduct q N D F B A ≐ reducedWordProduct q N D F A B :=
    rmod_congr_arg (pmul_comm q N B A hq)
  exact (monic_product_vector_comm P F (residueWordVector q D A) (residueWordVector q D B) hq hD).eqTrans
    (h.eqTrans (decoded_word_congr q D polynomial))

private theorem monic_basis_left_readback (P N F i B : PTm k)
    (hq : Γ ⊢[PRAAx] le two (modulus P)) (hD : Γ ⊢[PRAAx] le one (width P))
    (hF : Γ ⊢[PRAAx] lt F (pw (modulus P) (width P))) (hN : Γ ⊢[PRAAx] le (width P + width P) N)
    (hi : Γ ⊢[PRAAx] lt i (width P)) (hB : Γ ⊢[PRAAx] lt B (pw (modulus P) (width P))) :
    Γ ⊢[PRAAx] wordProductReadback P N F (pw (modulus P) i) B := by
  refine word_product_readback_from_powers P N F _ B hq hD hF
    (le_trans (le_add_right (width P) (width P)) hN) hB (.allI (.impI ?_))
  let Δ := lt (var 0) (Syn.shift (width P)) :: Γ.map Fm.shift
  let P' := Syn.shift P
  let q' := modulus P'
  let D' := width P'
  have hq' : Δ ⊢[PRAAx] le two q' := by simpa [Δ, q', P', Fm.shift, Syn.shift] using hq.shift.wk
  have hD' : Δ ⊢[PRAAx] le one D' := by simpa [Δ, D', P', Fm.shift, Syn.shift] using hD.shift.wk
  have hF' : Δ ⊢[PRAAx] lt (Syn.shift F) (pw q' D') := by
    simpa only [Δ, q', D', P', Fm.shift, Syn.shift, subst_lt, subst_ap2, subst_fstT, subst_sndT] using hF.shift.wk
  have hN' : Δ ⊢[PRAAx] le (D'+D') (Syn.shift N) := by
    simpa only [Δ, D', P', Fm.shift, Syn.shift, subst_le, PTm.subst_add, subst_fstT, subst_sndT] using hN.shift.wk
  have hi' : Δ ⊢[PRAAx] lt (Syn.shift i) D' := by
    simpa only [Δ, D', P', Fm.shift, Syn.shift, subst_lt, subst_fstT, subst_sndT] using hi.shift.wk
  have hj' : Δ ⊢[PRAAx] lt (var 0) D' := by
    simpa only [Δ, D', P', Syn.shift, subst_fstT, subst_sndT] using
      (Prf.hyp0 : Δ ⊢[PRAAx] lt (var 0) (Syn.shift (width P)))
  have basis : Δ ⊢[PRAAx] wordProductReadback P' (Syn.shift N) (Syn.shift F) (pw q' (Syn.shift i)) (pw q' (var 0)) :=
    monic_basis_product_vector P' (Syn.shift N) (Syn.shift F) (Syn.shift i) (var 0) hq' hD' hF' hN' hi' hj'
  simpa only [Δ, q', P', Syn.shift, subst_ap2, subst_fstT] using basis

/-- The exact monic tensor product reads as the common-width reduced
word product on arbitrary packed words that fit the basis width. -/
theorem monic_residue_word_product (P N F A B : PTm k)
    (hq : Γ ⊢[PRAAx] le two (modulus P)) (hD : Γ ⊢[PRAAx] le one (width P))
    (hF : Γ ⊢[PRAAx] lt F (pw (modulus P) (width P))) (hN : Γ ⊢[PRAAx] le (width P + width P) N)
    (hA : Γ ⊢[PRAAx] lt A (pw (modulus P) (width P))) (hB : Γ ⊢[PRAAx] lt B (pw (modulus P) (width P))) :
    Γ ⊢[PRAAx] wordProductReadback P N F A B := by
  refine word_product_readback_from_powers P N F A B hq hD hF
    (le_trans (le_add_right (width P) (width P)) hN) hB (.allI (.impI ?_))
  let Δ := lt (var 0) (Syn.shift (width P)) :: Γ.map Fm.shift
  let P' := Syn.shift P
  let q' := modulus P'
  let D' := width P'
  have hq' : Δ ⊢[PRAAx] le two q' := by simpa [Δ, q', P', Fm.shift, Syn.shift] using hq.shift.wk
  have hD' : Δ ⊢[PRAAx] le one D' := by simpa [Δ, D', P', Fm.shift, Syn.shift] using hD.shift.wk
  have hF' : Δ ⊢[PRAAx] lt (Syn.shift F) (pw q' D') := by
    simpa only [Δ, q', D', P', Fm.shift, Syn.shift, subst_lt, subst_ap2, subst_fstT, subst_sndT] using hF.shift.wk
  have hN' : Δ ⊢[PRAAx] le (D'+D') (Syn.shift N) := by
    simpa only [Δ, D', P', Fm.shift, Syn.shift, subst_le, PTm.subst_add, subst_fstT, subst_sndT] using hN.shift.wk
  have hA' : Δ ⊢[PRAAx] lt (Syn.shift A) (pw q' D') := by
    simpa only [Δ, q', D', P', Fm.shift, Syn.shift, subst_lt, subst_ap2, subst_fstT, subst_sndT] using hA.shift.wk
  have hi' : Δ ⊢[PRAAx] lt (var 0) D' := by
    simpa only [Δ, D', P', Syn.shift, subst_fstT, subst_sndT] using
      (Prf.hyp0 : Δ ⊢[PRAAx] lt (var 0) (Syn.shift (width P)))
  exact word_product_readback_swap P' (Syn.shift N) (Syn.shift F) (Syn.shift A) (pw q' (var 0))
    (le_trans le_one_two hq') hD'
    (monic_basis_left_readback P' (Syn.shift N) (Syn.shift F) (var 0) (Syn.shift A) hq' hD' hF' hN' hi' hA')

/-- The literal residue product is associative on the complete decoded
vectors of three packed words in the original monic basis. -/
theorem monic_residue_product_assoc (P N F A B C : PTm k)
    (hq : Γ ⊢[PRAAx] le two (modulus P)) (hD : Γ ⊢[PRAAx] le one (width P))
    (hF : Γ ⊢[PRAAx] lt F (pw (modulus P) (width P)))
    (hN : Γ ⊢[PRAAx] le (width P + width P + width P) N)
    (hA : Γ ⊢[PRAAx] lt A (pw (modulus P) (width P))) (hB : Γ ⊢[PRAAx] lt B (pw (modulus P) (width P)))
    (hC : Γ ⊢[PRAAx] lt C (pw (modulus P) (width P))) :
    let q := modulus P
    let D := width P
    let T := productTable P (monicProductWord q D F)
    let V := residueWordVector q D
    Γ ⊢[PRAAx] productVector q T D (productVector q T D (V A) (V B)) (V C) ≐
      productVector q T D (V A) (productVector q T D (V B) (V C)) := by
  let q := modulus P
  let D := width P
  let T := productTable P (monicProductWord q D F)
  let V := residueWordVector q D
  let AB := reducedWordProduct q N D F A B
  let BC := reducedWordProduct q N D F B C
  have hDD : Γ ⊢[PRAAx] le (D+D) N := le_trans (le_add_right (D+D) D) hN
  have hDN := le_trans (le_add_right D D) hDD
  have hAB : Γ ⊢[PRAAx] lt AB (pw q D) := reduced_word_product_lt q N D F A B hq hF hDN
  have hBC : Γ ⊢[PRAAx] lt BC (pw q D) := reduced_word_product_lt q N D F B C hq hF hDN
  have left : Γ ⊢[PRAAx] productVector q T D (productVector q T D (V A) (V B)) (V C) ≐
      productVector q T D (V AB) (V C) := by
    ipra_congr (productVector (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
      with [.eqRefl q, .eqRefl T, .eqRefl D, monic_residue_word_product P N F A B hq hD hF hDD hA hB, .eqRefl (V C)]
  have right := product_right_congr q T D (V A) (monic_residue_word_product P N F B C hq hD hF hDD hB hC)
  have same := decoded_word_congr q D (reduced_word_product_assoc q N D F A B C hq hF hN hA hB hC)
  exact left.eqTrans ((monic_residue_word_product P N F AB C hq hD hF hDD hAB hC).eqTrans
    (same.eqTrans ((monic_residue_word_product P N F A BC hq hD hF hDD hA hBC).eqSymm.eqTrans right.eqSymm)))

/-- Associativity of the exact generated raw packet's residue product,
on three decoded words in its own monic basis. -/
theorem monic_raw_residue_product_assoc (q D F S A B C : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] lt F (pw q D))
    (hA : Γ ⊢[PRAAx] lt A (pw q D)) (hB : Γ ⊢[PRAAx] lt B (pw q D)) (hC : Γ ⊢[PRAAx] lt C (pw q D)) :
    let tensor := monicProductWord q D F
    let P := rawPacketFromTensor q D tensor S
    let q' := modulus P
    let D' := width P
    let T := productTable P tensor
    let V := residueWordVector q' D'
    Γ ⊢[PRAAx] productVector q' T D' (productVector q' T D' (V A) (V B)) (V C) ≐
      productVector q' T D' (V A) (productVector q' T D' (V B) (V C)) := by
  let tensor := monicProductWord q D F
  let P := rawPacketFromTensor q D tensor S
  let q' := modulus P
  let D' := width P
  let N := D'+D'+D'
  let T := productTable P tensor
  let T₀ := productTable P (monicProductWord q' D' F)
  let V := residueWordVector q' D'
  have fields := raw_packet_tensor_unit_fields (Γ := Γ) q D tensor S
  have qEq : Γ ⊢[PRAAx] q' ≐ q := fields.andE₁
  have dEq : Γ ⊢[PRAAx] D' ≐ D := fields.andE₂.andE₁
  have widthEq : Γ ⊢[PRAAx] pw q D ≐ pw q' D' := congrAp2 powF dEq.eqSymm qEq.eqSymm
  have hTensor : Γ ⊢[PRAAx] monicProductWord q' D' F ≐ tensor := by
    ipra_congr (monicProductWord (var 0) (var 1) (var 2) : PTm 3) with [qEq, dEq, .eqRefl F]
  have hTable : Γ ⊢[PRAAx] T₀ ≐ T := by
    ipra_congr (productTable (var 0) (var 1) : PTm 2) with [.eqRefl P, hTensor]
  have source := monic_residue_product_assoc P N F A B C (le_congr (.eqRefl two) qEq.eqSymm hq)
    (le_congr (.eqRefl one) dEq.eqSymm hD) (lt_congr (.eqRefl F) widthEq hF) (le_refl _)
    (lt_congr (.eqRefl A) widthEq hA) (lt_congr (.eqRefl B) widthEq hB) (lt_congr (.eqRefl C) widthEq hC)
  have left : Γ ⊢[PRAAx] productVector q' T₀ D' (productVector q' T₀ D' (V A) (V B)) (V C) ≐
      productVector q' T D' (productVector q' T D' (V A) (V B)) (V C) := by
    ipra_congr (productVector (var 0) (var 1) (var 2)
      (productVector (var 0) (var 1) (var 2) (var 3) (var 4)) (var 5) : PTm 6)
      with [.eqRefl q', hTable, .eqRefl D', .eqRefl (V A), .eqRefl (V B), .eqRefl (V C)]
  have right : Γ ⊢[PRAAx] productVector q' T₀ D' (V A) (productVector q' T₀ D' (V B) (V C)) ≐
      productVector q' T D' (V A) (productVector q' T D' (V B) (V C)) := by
    ipra_congr (productVector (var 0) (var 1) (var 2) (var 3)
      (productVector (var 0) (var 1) (var 2) (var 4) (var 5)) : PTm 6)
      with [.eqRefl q', hTable, .eqRefl D', .eqRefl (V A), .eqRefl (V B), .eqRefl (V C)]
  exact left.eqSymm.eqTrans (source.eqTrans right)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthMonicResidueReadback
