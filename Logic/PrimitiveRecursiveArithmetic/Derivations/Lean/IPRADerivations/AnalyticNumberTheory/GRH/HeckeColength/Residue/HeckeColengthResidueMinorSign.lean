import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueMinorProducts
import IPRADerivations.Foundations.RuntimePermutationInsertionParity
import IPRADerivations.Foundations.ChineseRemainder

/-!
# The cofactor sign of each actual retained residue term

The original inserted word changes the inversion parity by the
last row plus the assigned column. The corresponding two signs
multiply modulo the same residue precision.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueMinorSign

open_ipra exports
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminant (wordCode)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell)
open LeanProofs.IPRA.Analysis.GaussianScalarDeterminantLastRowGrouping (grouped_word)
open LeanProofs.IPRA.Analysis.GaussianScalarDeterminantLastRowProduct (minorTable)
open LeanProofs.IPRA.Foundations.RuntimePermutationPacking (unpackRank)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (count parity parity_cases subst_parity)
open LeanProofs.IPRA.Foundations.RuntimePermutationInsertionParity (inserted_parity_plus_add)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_zero sel_one)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Foundations.ChineseRemainder (rem_of_balanced_add)
open HeckeColengthMonicTensor (monicProductWord)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor)
open HeckeColengthRawPivotUnitReading (raw_packet_modulus_positive)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable)
open HeckeColengthResidueAlgebra (productVector)
open HeckeColengthResidueDeterminant (productTerm signedResidueTerm)
open HeckeColengthResidueMinorProducts (monic_residue_last_row_product)

set_option autoImplicit false
set_option maxHeartbeats 480000

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- The two numerical signs used by the original residue determinant. -/
def residueSignBit (q b : PTm k) : PTm k := sel b (monus q one) one

ipra_subst residueSignBit [sel, PTm.subst_monus, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]

/-- Equal sign bits give the same coded residue sign. -/
theorem residue_sign_bit_congr (q : PTm k) {a b : PTm k} (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] residueSignBit q a ≐ residueSignBit q b := by
  ipra_congr (residueSignBit (var 0) (var 1) : PTm 2) with [.eqRefl q, h]

private theorem neg_sign_square (q : PTm k) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] rem one q ≐ rem (monus q one * monus q one) q := by
  let a := monus q one
  have h := eq_add_of_le hq
  have positive := Common.pos_of_one_le hq
  have mulEq : Γ ⊢[PRAAx] a*a+a ≐ q*a :=
    (congrAdd (.eqRefl _) (one_mul a).eqSymm).eqTrans
      ((add_mul _ _ _).eqSymm.eqTrans (congrMul ((add_comm _ _).eqTrans h.eqSymm) (.eqRefl a)))
  have qRem : Γ ⊢[PRAAx] rem q q ≐ zero :=
    (congrAp2 remF (by ipra_ring : Γ ⊢[PRAAx] q ≐ zero+q*one) (.eqRefl q)).eqTrans
      ((rem_add_mul' positive).eqTrans (rem_zero q))
  have mulRem : Γ ⊢[PRAAx] rem (q*a) q ≐ zero :=
    (congrAp2 remF (zero_add _).eqSymm (.eqRefl q)).eqTrans ((rem_add_mul' positive).eqTrans (rem_zero q))
  exact rem_of_balanced_add positive h.eqSymm mulEq (.eqRefl _) (qRem.eqTrans mulRem.eqSymm)

private theorem par_one_bit : Γ ⊢[PRAAx] par (one : PTm k) ≐ one :=
  (par_succ zero).eqTrans ((congrMonus (.eqRefl _) par_zero).eqTrans (monus_zero _))

private theorem par_bit {b : PTm k} (h : Γ ⊢[PRAAx] (b ≐ zero) ⋎ (b ≐ one)) :
    Γ ⊢[PRAAx] par b ≐ b :=
  .orE h (((congrAp1 parF Prf.hyp0).eqTrans par_zero).eqTrans Prf.hyp0.eqSymm)
    (((congrAp1 parF Prf.hyp0).eqTrans par_one_bit).eqTrans Prf.hyp0.eqSymm)

/-- The sign of the sum of two parity bits is the product of their
literal residue signs. -/
theorem residue_sign_add_bits (q a b : PTm k)
    (hq : Γ ⊢[PRAAx] le one q)
    (ha : Γ ⊢[PRAAx] (a ≐ zero) ⋎ (a ≐ one)) (hb : Γ ⊢[PRAAx] (b ≐ zero) ⋎ (b ≐ one)) :
    Γ ⊢[PRAAx] rem (residueSignBit q (par (a+b))) q ≐ rem (residueSignBit q a * residueSignBit q b) q := by
  have pa := par_bit ha
  refine .orE hb ?_ ?_
  · let Δ := (b ≐ zero) :: Γ
    have bit : Δ ⊢[PRAAx] b ≐ zero := Prf.hyp0
    have unchanged := (congrAp1 parF ((congrAdd (.eqRefl a) bit).eqTrans (add_zero a))).eqTrans pa.wk
    have product : Δ ⊢[PRAAx] residueSignBit q a * residueSignBit q b ≐ residueSignBit q a :=
      (congrMul (.eqRefl (residueSignBit q a)) (sel_zero bit)).eqTrans
      ((mul_comm _ _).eqTrans (one_mul _))
    exact congrAp2 remF ((residue_sign_bit_congr q unchanged).eqTrans product.eqSymm) (.eqRefl q)
  · let Δ := (b ≐ one) :: Γ
    have bit : Δ ⊢[PRAAx] b ≐ one := Prf.hyp0
    have flip : Δ ⊢[PRAAx] par (a+b) ≐ monus one a :=
      (congrAp1 parF ((congrAdd (.eqRefl a) bit).eqTrans (succ_eq_add_one _).eqSymm)).eqTrans
        ((par_succ a).eqTrans (congrMonus (.eqRefl one) pa.wk))
    refine .orE ha.wk ?_ ?_
    · have bitA : (a ≐ zero) :: Δ ⊢[PRAAx] a ≐ zero := Prf.hyp0
      have left : (a ≐ zero) :: Δ ⊢[PRAAx] residueSignBit q (par (a+b)) ≐ monus q one :=
        sel_one (flip.wk.eqTrans ((congrMonus (.eqRefl one) bitA).eqTrans (monus_zero one)))
      have right : (a ≐ zero) :: Δ ⊢[PRAAx] residueSignBit q a * residueSignBit q b ≐ monus q one :=
        (congrMul (sel_zero bitA) (sel_one bit.wk)).eqTrans (one_mul (monus q one))
      exact congrAp2 remF (left.eqTrans right.eqSymm) (.eqRefl q)
    · have bitA : (a ≐ one) :: Δ ⊢[PRAAx] a ≐ one := Prf.hyp0
      have left : (a ≐ one) :: Δ ⊢[PRAAx] residueSignBit q (par (a+b)) ≐ one :=
        sel_zero (flip.wk.eqTrans ((congrMonus (.eqRefl one) bitA).eqTrans (monus_self one)))
      have right : (a ≐ one) :: Δ ⊢[PRAAx] residueSignBit q a * residueSignBit q b ≐ monus q one * monus q one :=
        congrMul (sel_one bitA) (sel_one bit.wk)
      exact (congrAp2 remF left (.eqRefl q)).eqTrans
        ((neg_sign_square q hq.wk.wk).eqTrans (congrAp2 remF right.eqSymm (.eqRefl q)))

/-- Applying two residue signs in succession applies the sign of
their combined parity, at the same modulus. -/
theorem residue_sign_nested (q a b x : PTm k) (hq : Γ ⊢[PRAAx] le one q)
    (ha : Γ ⊢[PRAAx] (a ≐ zero) ⋎ (a ≐ one)) (hb : Γ ⊢[PRAAx] (b ≐ zero) ⋎ (b ≐ one)) :
    Γ ⊢[PRAAx] rem (residueSignBit q a * rem (residueSignBit q b * x) q) q ≐
      rem (residueSignBit q (par (a+b)) * x) q := by
  have pos := Common.pos_of_one_le hq
  exact (rem_mul_congr pos (.eqRefl _) (rem_rem' _ pos)).eqTrans
    ((congrAp2 remF (mul_assoc _ _ _).eqSymm (.eqRefl q)).eqTrans
      (rem_mul_congr pos (residue_sign_add_bits q a b hq ha hb).eqSymm (.eqRefl _)))

/-- The actual grouped retained word has the smaller word's parity
plus the ordinary last-row cofactor parity. -/
theorem residue_grouped_word_parity (m p r : PTm k)
    (hp : Γ ⊢[PRAAx] lt p (succ m)) (hr : Γ ⊢[PRAAx] lt r (count m)) :
    Γ ⊢[PRAAx] parity (succ m) (wordCode (succ m) (unpackRank m (count m*p+r))) ≐
      par (parity m (wordCode m r)+par (m+p)) := by
  let d := wordCode m r
  have w : Γ ⊢[PRAAx] wordCode (succ m) (unpackRank m (count m*p+r)) ≐
      Foundations.RuntimePermutationInsertion.insertedWord m p d := grouped_word m p r hp hr
  have e : Γ ⊢[PRAAx] parity (succ m) (wordCode (succ m) (unpackRank m (count m*p+r))) ≐
      parity (succ m) (Foundations.RuntimePermutationInsertion.insertedWord m p d) := by
    ipra_congr (parity (var 0) (var 1) : PTm 2) with [.eqRefl (succ m), w]
  exact e.eqTrans (inserted_parity_plus_add m p d hp)

/-- The actual surviving signed term reads the genuine cofactor
sign and the pivot times the smaller residue product. -/
theorem monic_residue_minor_signed_term (q D F S U A m p r l : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] lt F (pw q D))
    (hp : Γ ⊢[PRAAx] lt p (succ m)) (hr : Γ ⊢[PRAAx] lt r (count m)) :
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    let q₀ := modulus P
    let T := productTable P C
    let D₀ := width P
    let M := productTerm q₀ T D₀ U (minorTable A m p) m r
    Γ ⊢[PRAAx] rem (signedResidueTerm q₀ T D₀ U A (succ m) (unpackRank m (count m*p+r)) l) q₀ ≐
      rem (residueSignBit q₀ (par (m+p)) * residueSignBit q₀ (parity m (wordCode m r)) *
        entry (productVector q₀ T D₀ (cell A m p) M) l) q₀ := by
  intro C P q₀ T D₀ M
  let h := par (m+p)
  let b := parity m (wordCode m r)
  let t := unpackRank m (count m*p+r)
  let s := residueSignBit q₀ (parity (succ m) (wordCode (succ m) t))
  have positive : Γ ⊢[PRAAx] le one q₀ := raw_packet_modulus_positive q D C S (le_trans le_one_two hq)
  have parityEq := residue_grouped_word_parity m p r hp hr
  have signEq : Γ ⊢[PRAAx] rem s q₀ ≐ rem (residueSignBit q₀ b * residueSignBit q₀ h) q₀ :=
    (congrAp2 remF (residue_sign_bit_congr q₀ parityEq) (.eqRefl q₀)).eqTrans
      (residue_sign_add_bits q₀ b h positive (parity_cases m (wordCode m r)) (par_cases (m+p)))
  have product := monic_residue_last_row_product q D F S U A m p r hq hD hF hp hr
  have value := congrAp2 remF (entry_congr product (.eqRefl l)) (.eqRefl q₀)
  change Γ ⊢[PRAAx] rem (s * entry (productTerm q₀ T D₀ U A (succ m) t) l) q₀ ≐ _
  exact (rem_mul_congr (Common.pos_of_one_le positive) signEq value).eqTrans
    (congrAp2 remF (congrMul (mul_comm _ _) (.eqRefl _)) (.eqRefl q₀))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueMinorSign
