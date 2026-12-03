import IPRADerivations.AnalyticNumberTheory.GRH.TerminalFiniteAlgebraEmbedding
import IPRADerivations.AnalyticNumberTheory.GRH.RuntimeDeterminantPermutationReading
import IPRADerivations.Core.Fubini
import IPRADerivations.AnalyticNumberTheory.GRH.PolyStep
import Mathlib.Data.ZMod.Basic

/-!
# Finite basis multiplication modulo the jet residue precision

A finite integral basis supplies a multiplication table over the p-adic
integers. At precision `p^h`, each table entry and vector coordinate is
stored as its natural residue. The object program uses the same open
width and reads the corresponding finite contraction in `ZMod`.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalJetResidueProducts

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open StandardArithmetic (eval_sumF eval_inst2 eval_mul eval_rem)
open StandardGaussianFiniteFolds (eval_numeral)
open TerminalFiniteAlgebraEmbedding (basisProductEntry subst_basisProductEntry)
open scoped BigOperators

set_option autoImplicit false

variable {k : ℕ} {Γ : List (Fm PTm k)}

private def summand (T A B i j l : PTm k) : PTm k :=
  entry A i * entry B j * basisProductEntry T i j l

private def data (T A B l : PTm k) : PTm k := pairT T (pairT A (pairT B l))

private def body : PTm 3 :=
  summand (fstT (var 2)) (fstT (sndT (var 2))) (fstT (sndT (sndT (var 2))))
    (var 0) (var 1) (sndT (sndT (sndT (var 2))))

/-- The computed coordinate of the product of two vectors in the same
finite integral basis, reduced by the given positive modulus. -/
def productCoordinate (q T D A B l : PTm k) : PTm k :=
  rem (ap2 (sumF (oB body)) D (pairT D (data T A B l))) q

ipra_subst summand [subst_entry, subst_basisProductEntry]

private theorem body_at (T A B i j l : PTm k) :
    Γ ⊢[PRAAx] inst3 body i j (data T A B l) ≐ summand T A B i j l := by
  simp only [body, data, inst3, subst_summand, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  have tail := snd_pair (Γ := Γ) T (pairT A (pairT B l))
  have bl := (congrSnd tail).eqTrans (snd_pair A (pairT B l))
  ipra_congr (summand (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
    with [fst_pair T (pairT A (pairT B l)), (congrFst tail).eqTrans (fst_pair A (pairT B l)),
      (congrFst bl).eqTrans (fst_pair B l), .eqRefl i, .eqRefl j, (congrSnd bl).eqTrans (snd_pair B l)]

private theorem term_at (T A B l : PTm k) (e : Fin k → ℕ) (i j : ℕ) :
    termValue (rowB body) ![j, termValue (pairT (num i) (data T A B l)) e] =
      termValue (summand T A B (num i) (num j) l) e := by
  conv_lhs => rw [← eval_numeral j e, ← eval_inst2, inst2_rowB]
  exact StandardArithmetic.eval_eq e ((congrInst3 body (fst_pair _ _) (.eqRefl _) (snd_pair _ _)).eqTrans
    (body_at T A B (num i) (num j) l))

/-- The literal output lies in the canonical residue interval in iPRA. -/
theorem product_coordinate_lt (q T D A B l : PTm k) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] lt (productCoordinate q T D A B l) q :=
  rem_lt _ q hq

/-- The open width and open modulus compute the exact natural residue
of the double sum of the actual supplied table entries. -/
theorem eval_product_coordinate (q T D A B l : PTm k) (e : Fin k → ℕ) (hq : 0 < termValue q e) :
    termValue (productCoordinate q T D A B l) e =
      (∑ i : Fin (termValue D e), ∑ j : Fin (termValue D e),
        termValue (entry A (num i.val)) e * termValue (entry B (num j.val)) e *
          termValue (basisProductEntry T (num i.val) (num j.val) l) e) % termValue q e := by
  unfold productCoordinate
  rw [eval_rem _ _ e hq, eval_sumF, ← Fin.sum_univ_eq_sum_range]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  conv_lhs => rw [← eval_numeral i.val e, ← eval_inst2,
    StandardArithmetic.eval_eq e (oB_at body (num i.val) D (data T A B l)),
    eval_sumF, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j _
  rw [term_at]
  simp only [summand, eval_mul]

/-- The same literal term implements the table contraction in the base
residue ring, with no characteristic-zero interpretation. -/
theorem read_product_coordinate (q T D A B l : PTm k) (e : Fin k → ℕ) (hq : 0 < termValue q e) :
    (termValue (productCoordinate q T D A B l) e : ZMod (termValue q e)) =
      ∑ i : Fin (termValue D e), ∑ j : Fin (termValue D e),
        (termValue (entry A (num i.val)) e : ZMod (termValue q e)) *
          (termValue (entry B (num j.val)) e : ZMod (termValue q e)) *
          (termValue (basisProductEntry T (num i.val) (num j.val) l) e : ZMod (termValue q e)) := by
  simp only [eval_product_coordinate _ _ _ _ _ _ e hq, ZMod.natCast_mod, Nat.cast_sum, Nat.cast_mul]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalJetResidueProducts
