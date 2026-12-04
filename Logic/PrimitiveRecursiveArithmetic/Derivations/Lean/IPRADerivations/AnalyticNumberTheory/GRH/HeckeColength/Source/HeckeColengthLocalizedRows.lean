import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Source.HeckeColengthSourceBasisReading
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Source.HeckeColengthRawResidueInput

/-!
# Pack the bounded source quotients in the raw coefficient order

At each source input ordinal a row supplies a global denominator and
numerator, and the basis-image word of the original local embedding.
The output uses the same addresses as `rawInputVector`.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthLocalizedRows

open_ipra exports
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open LeanProofs.IPRA.Foundations.FiniteSetExponential
  (code code_lt ev_curry pair_lt pair_fst pair_snd rem_of_lt)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthSourceBasisReading (localizedQuotientFromBasis subst_localizedQuotientFromBasis)
open HeckeColengthRawResidueInput (rawInputVector rawInputDigit raw_input_vector_at)

set_option autoImplicit false
set_option maxHeartbeats 800000

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- The three original input words associated to one raw source index. -/
def sourceRow (D A B : PTm k) : PTm k := pairT D (pairT A B)

ipra_subst sourceRow [subst_pairT]

/-- Evaluate one row after decoding its source words. -/
def localizedRow (P C n rows a : PTm k) : PTm k :=
  localizedQuotientFromBasis P C n (fstT (entry rows a))
    (fstT (sndT (entry rows a))) (sndT (sndT (entry rows a)))

ipra_subst localizedRow [subst_localizedQuotientFromBasis, subst_entry, subst_fstT, subst_sndT]

private def data (P C n rows : PTm k) : PTm k := pairT (pairT P C) (pairT n rows)

ipra_subst data [subst_pairT]

private def packedCoordinate (P C n rows z : PTm k) : PTm k :=
  digit (modulus P) (localizedRow P C n rows (quo z (width P))) (rem z (width P))

ipra_subst packedCoordinate [subst_digit, subst_localizedRow, subst_fstT, subst_sndT, quo, rem]

private def body : PTm 2 :=
  packedCoordinate (fstT (fstT (var 1))) (sndT (fstT (var 1)))
    (fstT (sndT (var 1))) (sndT (sndT (var 1))) (var 0)

private theorem body_at (P C n rows z : PTm k) :
    Γ ⊢[PRAAx] inst2 body z (data P C n rows) ≐ packedCoordinate P C n rows z := by
  simp only [body, data, inst2, subst_packedCoordinate, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have pc := fst_pair (Γ := Γ) (pairT P C) (pairT n rows)
  have nr := snd_pair (Γ := Γ) (pairT P C) (pairT n rows)
  ipra_congr (packedCoordinate (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [(congrFst pc).eqTrans (fst_pair P C), (congrSnd pc).eqTrans (snd_pair P C),
      (congrFst nr).eqTrans (fst_pair n rows), (congrSnd nr).eqTrans (snd_pair n rows), .eqRefl z]

/-- Compute the entire raw residue word from global coefficient
rows, in the format consumed by the original edge determinant. -/
def localizedRowsWord (P C n m rows : PTm k) : PTm k :=
  code body (m * width P) (modulus P) (data P C n rows)

ipra_subst localizedRowsWord [code, subst_ap2, subst_data, subst_fstT, subst_sndT]

theorem localized_rows_word_lt (P C n m rows : PTm k)
    (hq : Γ ⊢[PRAAx] le one (modulus P)) :
    Γ ⊢[PRAAx] lt (localizedRowsWord P C n m rows) (pw (modulus P) (m * width P)) :=
  code_lt body (Common.pos_of_one_le hq) _ _

/-- The live raw vector's coordinate is the localized quotient digit
for the same source row at the same original index. -/
theorem localized_rows_at (P C n m rows a l : PTm k)
    (hq : Γ ⊢[PRAAx] le one (modulus P)) (hd : Γ ⊢[PRAAx] le one (width P))
    (ha : Γ ⊢[PRAAx] lt a m) (hl : Γ ⊢[PRAAx] lt l (width P)) :
    Γ ⊢[PRAAx] entry (rawInputVector P (localizedRowsWord P C n m rows) a) l ≐
      digit (modulus P) (localizedRow P C n rows a) l := by
  let d := width P
  let q := modulus P
  let addr := a*d+l
  let W := localizedRowsWord P C n m rows
  have hAddr : Γ ⊢[PRAAx] l+d*a ≐ addr := by
    dsimp only [addr, d]
    apply deriveNat
    ipra_simps
    ring
  have hDigit : Γ ⊢[PRAAx] rawInputDigit P W a l ≐ digit q W addr := by
    unfold rawInputDigit
    ipra_congr (digit (var 0) (var 1) (var 2) : PTm 3)
      with [.eqRefl q, .eqRefl W, hAddr]
  have hCode := ev_curry body (Common.pos_of_one_le hq) (pair_lt ha hl) (data P C n rows)
  have hCell : Γ ⊢[PRAAx] packedCoordinate P C n rows addr ≐
      digit q (localizedRow P C n rows a) l := by
    unfold packedCoordinate
    ipra_congr (digit (modulus (var 0))
      (localizedRow (var 0) (var 1) (var 2) (var 3) (var 4)) (var 5) : PTm 6)
      with [.eqRefl P, .eqRefl C, .eqRefl n, .eqRefl rows,
        pair_fst (Common.pos_of_one_le hd) hl, pair_snd (Common.pos_of_one_le hd) hl]
  have hRem : Γ ⊢[PRAAx] rem (digit q (localizedRow P C n rows a) l) q ≐
      digit q (localizedRow P C n rows a) l :=
    rem_of_lt (Common.pos_of_one_le hq) (LeanProofs.IPRA.AnalyticNumberTheory.GRH.rem_lt _ q hq)
  have hOutput : Γ ⊢[PRAAx] digit q W addr ≐ rem (inst2 body addr (data P C n rows)) q := hCode
  have hBody := (body_at P C n rows addr).eqTrans hCell
  exact (raw_input_vector_at P W a l hl).eqTrans (hDigit.eqTrans (hOutput.eqTrans
    ((congrAp2 remF hBody (.eqRefl q)).eqTrans hRem)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthLocalizedRows
