import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthPackedMinor
import IPRADerivations.Foundations.FiniteSetExponential
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.StandardArithmetic

/-!
# Evaluate an integral source word from the images of its basis

The source coordinates and the basis images are packed in the same
radix. The basis-image coordinate varies fastest within each row.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSourceBasisEvaluation

open_ipra exports
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open LeanProofs.IPRA.Foundations.FiniteSetExponential (code code_lt ev_curry)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue)
open StandardArithmetic ( eval_sumF eval_inst2 eval_add eval_mul eval_rem holds_lt holds_le)
open StandardGaussianFiniteFolds (eval_numeral)
open HeckeColengthPackedMinor (read_digit)

set_option autoImplicit false
set_option maxHeartbeats 440000

variable {k : ℕ} {Γ : List (Fm PTm k)}

private def input (q d W B : PTm k) : PTm k := pairT (pairT q d) (pairT W B)

ipra_subst input [subst_pairT]

private def term (q d W B i j : PTm k) : PTm k :=
  digit q W i * digit q B (j+d*i)

ipra_subst term [subst_digit]

private def sumBody : PTm 2 :=
  term (fstT (fstT (sndT (var 1)))) (sndT (fstT (sndT (var 1))))
    (fstT (sndT (sndT (var 1)))) (sndT (sndT (sndT (var 1))))
    (var 0) (fstT (var 1))

private theorem sum_body_at (q d W B i j : PTm k) :
    Γ ⊢[PRAAx] inst2 sumBody i (pairT j (input q d W B)) ≐ term q d W B i j := by
  simp only [sumBody, inst2, subst_term, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have all := snd_pair (Γ := Γ) j (input q d W B)
  have qd := (congrFst all).eqTrans (fst_pair (pairT q d) (pairT W B))
  have wb := (congrSnd all).eqTrans (snd_pair (pairT q d) (pairT W B))
  ipra_congr (term (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
    with [(congrFst qd).eqTrans (fst_pair q d), (congrSnd qd).eqTrans (snd_pair q d),
      (congrFst wb).eqTrans (fst_pair W B), (congrSnd wb).eqTrans (snd_pair W B),
      .eqRefl i, fst_pair j (input q d W B)]

/-- The integer sum before reduction at one output coordinate. -/
def sourceBasisCoordinate (q d n W B j : PTm k) : PTm k :=
  ap2 (sumF sumBody) n (pairT j (input q d W B))

ipra_subst sourceBasisCoordinate [subst_ap2, subst_pairT, subst_input]

private def coordinateBody : PTm 2 :=
  ap2 (sumF sumBody) (fstT (var 1)) (pairT (var 0) (sndT (var 1)))

private theorem coordinate_body_at (q d n W B j : PTm k) :
    Γ ⊢[PRAAx] inst2 coordinateBody j (pairT n (input q d W B)) ≐ sourceBasisCoordinate q d n W B j := by
  simp only [coordinateBody, sourceBasisCoordinate, inst2, subst_ap2, subst_pairT, subst_fstT,
    subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact congrAp2 _ (fst_pair n (input q d W B))
    (congrPairT (.eqRefl j) (snd_pair n (input q d W B)))

/-- Compute the bounded residue word by evaluating the source
coordinate word on the supplied images of the global basis. -/
def sourceBasisWord (q d n W B : PTm k) : PTm k :=
  code coordinateBody d q (pairT n (input q d W B))

ipra_subst sourceBasisWord [code, subst_ap2, subst_pairT, subst_input]

theorem source_basis_word_lt (q d n W B : PTm k) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] lt (sourceBasisWord q d n W B) (pw q d) :=
  code_lt coordinateBody (Common.pos_of_one_le hq) _ _

theorem source_basis_word_digit (q d n W B j : PTm k) (hq : Γ ⊢[PRAAx] le one q)
    (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] digit q (sourceBasisWord q d n W B) j ≐ rem (sourceBasisCoordinate q d n W B j) q :=
  (ev_curry coordinateBody (Common.pos_of_one_le hq) hj _).eqTrans
    (congrAp2 remF (coordinate_body_at q d n W B j) (.eqRefl q))

theorem read_source_basis_word_digit (q d n W B j : PTm k) (e : Fin k → ℕ)
    (hq : 0 < termValue q e) (hj : termValue j e < termValue d e) :
    termValue (digit q (sourceBasisWord q d n W B) j) e =
      (∑ i ∈ Finset.range (termValue n e),
        ((termValue W e / (termValue q e)^i) % termValue q e) *
        ((termValue B e / (termValue q e)^(termValue j e+termValue d e*i)) % termValue q e)) %
        termValue q e := by
  let Δ := [lt j d, le one q]
  have hi := (holds_lt j d e).2 hj
  have pos := (holds_le one q e).2 (by
    rw [show termValue (one : PTm k) e = 1 from eval_numeral 1 e]
    exact hq)
  have eq := LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA.naturalTerms_sound
    (source_basis_word_digit (Γ := Δ) q d n W B j Prf.hyp0.wk Prf.hyp0) e (by simp [Δ, hi, pos])
  change termValue (digit q (sourceBasisWord q d n W B) j) e =
    termValue (rem (sourceBasisCoordinate q d n W B j) q) e at eq
  rw [eq, eval_rem _ _ e hq, sourceBasisCoordinate, eval_sumF]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  conv_lhs => rw [← eval_numeral i e, ← eval_inst2, StandardArithmetic.eval_eq e (sum_body_at q d W B (num i) j)]
  rw [term, eval_mul, read_digit _ _ _ e hq, read_digit _ _ _ e hq, eval_add, eval_mul, eval_numeral]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSourceBasisEvaluation
