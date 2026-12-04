import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthPackedMinor

/-!
# Read a raw edge input from the common native residue word

A finite input ordinal addresses an entire basis vector. The original
basis digit varies fastest in the native word, so the digit address
is `l + d*a`.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthRawResidueInput

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open HeckeColengthPackedMinor (modulus width read_digit)
open StandardArithmetic (eval_eq_single holds_lt eval_add eval_mul)
open StandardGaussianFiniteFolds (eval_numeral)

set_option autoImplicit false
set_option maxHeartbeats 220000

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- The literal digit of one chosen raw input. -/
def rawInputDigit (P W a l : PTm k) : PTm k :=
  digit (modulus P) W (l + width P*a)

ipra_subst rawInputDigit [subst_digit, subst_fstT, subst_sndT]

private def rawData (P W a : PTm k) : PTm k := pairT P (pairT W a)

ipra_subst rawData [subst_pairT]

private def rawBody : PTm 2 :=
  rawInputDigit (fstT (var 1)) (fstT (sndT (var 1))) (sndT (sndT (var 1))) (var 0)

/-- Decode the exact residue vector used for one raw letter or
transition input. -/
def rawInputVector (P W a : PTm k) : PTm k :=
  sequence rawBody (width P) (rawData P W a)

ipra_subst rawInputVector [subst_sequence, subst_rawData, subst_fstT, subst_sndT]

/-- The actual live coordinate reads the original raw input digit. -/
theorem raw_input_vector_at (P W a l : PTm k) (hl : Γ ⊢[PRAAx] lt l (width P)) :
    Γ ⊢[PRAAx] entry (rawInputVector P W a) l ≐ rawInputDigit P W a l := by
  refine (sequence_decode rawBody hl).eqTrans ?_
  simp only [rawBody, rawData, inst2, subst_rawInputDigit, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  have wa := snd_pair (Γ := Γ) P (pairT W a)
  ipra_congr (rawInputDigit (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [fst_pair P (pairT W a), (congrFst wa).eqTrans (fst_pair W a),
      (congrSnd wa).eqTrans (snd_pair W a), .eqRefl l]

/-- The open raw vector has the same standard digit at the original
source address, with the same residue modulus. -/
theorem read_raw_input_vector (P W a : PTm k) (e : Fin k → ℕ)
    (hq : 0 < termValue (modulus P) e) (l : Fin (termValue (width P) e)) :
    termValue (entry (rawInputVector P W a) (num l.val)) e =
      (termValue W e / (termValue (modulus P) e)^
        (l.val + termValue (width P) e*termValue a e)) % termValue (modulus P) e := by
  have hl := (holds_lt (num l.val) (width P) e).2 (by simpa only [eval_numeral] using l.isLt)
  rw [eval_eq_single e hl (raw_input_vector_at P W a (num l.val) Prf.hyp0), rawInputDigit,
    read_digit _ _ _ e hq, eval_add, eval_mul, eval_numeral]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthRawResidueInput
