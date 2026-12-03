import IPRADerivations.Foundations.RuntimePermutationWords
import IPRADerivations.Foundations.FiniteSetExponential

/-!
# Pack the computed residue matrix in the original row-major format

The matrix cell program is evaluated at the two coordinates obtained
from the actual mixed-radix address. The basis digit varies fastest,
as in the native edge matrix and the selected-minor decoder.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthMatrixWord

open_ipra exports
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit)
open LeanProofs.IPRA.Foundations.FiniteSetExponential (code cB code_lt ev_curry pair_lt pair_fst pair_snd)

set_option autoImplicit false
set_option maxHeartbeats 270000

variable {k : ℕ} {Γ : List (Fm PTm k)}

private def addressData (M D x : PTm k) : PTm k := pairT (pairT M D) x

ipra_subst addressData [subst_pairT]

private def coordinateTerm (cell : PTm 3) (M D x z : PTm k) : PTm k :=
  entry (inst3 cell (quo (quo z D) M) (rem (quo z D) M) x) (rem z D)

ipra_subst coordinateTerm [subst_entry, subst_inst3, quo, rem]

private def coordinateBody (cell : PTm 3) : PTm 2 :=
  coordinateTerm cell (fstT (fstT (var 1))) (sndT (fstT (var 1))) (sndT (var 1)) (var 0)

private theorem coordinate_body_at (cell : PTm 3) (M D x z : PTm k) :
    Γ ⊢[PRAAx] inst2 (coordinateBody cell) z (addressData M D x) ≐ coordinateTerm cell M D x z := by
  simp only [coordinateBody, addressData, inst2, subst_coordinateTerm, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  have md := fst_pair (Γ := Γ) (pairT M D) x
  ipra_congr (coordinateTerm cell (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [(congrFst md).eqTrans (fst_pair M D), (congrSnd md).eqTrans (snd_pair M D),
      snd_pair (pairT M D) x, .eqRefl z]

/-- Pack the live residue coordinates of a square matrix program at
the original native width and order. -/
def matrixWord (cell : PTm 3) (q D M x : PTm k) : PTm k :=
  code (coordinateBody cell) (M*M*D) q (addressData M D x)

ipra_subst matrixWord [code, subst_ap2, subst_pairT, subst_addressData]

/-- Its exact radix power bound at the original matrix width. -/
theorem matrix_word_lt (cell : PTm 3) (q D M x : PTm k)
    (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] lt (matrixWord cell q D M x) (pw q (M*M*D)) :=
  code_lt (coordinateBody cell) (Common.pos_of_one_le hq) _ _

/-- The matrix word decodes at the literal native address
`l + D*(j + M*i)`. -/
theorem matrix_word_digit (cell : PTm 3) (q D M x i j l : PTm k)
    (hq : Γ ⊢[PRAAx] le one q) (hd : Γ ⊢[PRAAx] le one D) (hm : Γ ⊢[PRAAx] le one M)
    (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j M) (hl : Γ ⊢[PRAAx] lt l D) :
    Γ ⊢[PRAAx] digit q (matrixWord cell q D M x) (l + D*(j + M*i)) ≐
      rem (entry (inst3 cell i j x) l) q := by
  let addr := (i*M + j)*D+l
  have hAddr : Γ ⊢[PRAAx] l + D*(j + M*i) ≐ addr := by
    dsimp only [addr]
    apply deriveNat
    ipra_simps
    ring
  have hDigit : Γ ⊢[PRAAx] digit q (matrixWord cell q D M x) (l + D*(j + M*i)) ≐
      digit q (matrixWord cell q D M x) addr := by
    ipra_congr (digit (var 0) (var 1) (var 2) : PTm 3)
      with [.eqRefl q, .eqRefl _, hAddr]
  have hAddrBound : Γ ⊢[PRAAx] lt addr (M*M*D) := pair_lt (pair_lt hi hj) hl
  have hCode := ev_curry (coordinateBody cell) (Common.pos_of_one_le hq) hAddrBound (addressData M D x)
  refine hDigit.eqTrans (hCode.eqTrans (congrAp2 remF ?_ (.eqRefl q)))
  refine (coordinate_body_at cell M D x addr).eqTrans ?_
  have hCell : Γ ⊢[PRAAx] quo addr D ≐ i*M+j := pair_fst (Common.pos_of_one_le hd) hl
  have hRow := (congrAp2 quoF hCell (.eqRefl M)).eqTrans (pair_fst (Common.pos_of_one_le hm) hj)
  have hCol := (congrAp2 remF hCell (.eqRefl M)).eqTrans (pair_snd (Common.pos_of_one_le hm) hj)
  have hBasis : Γ ⊢[PRAAx] rem addr D ≐ l := pair_snd (Common.pos_of_one_le hd) hl
  exact entry_congr (congrInst3 cell hRow hCol (.eqRefl x)) hBasis

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthMatrixWord
