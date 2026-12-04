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
ipra_subst data [subst_pairT]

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

/-- All live entries of a residue vector are zero. -/
def zeroCoordinates (A D : PTm k) : Fm PTm k :=
  .all (lt (var 0) (Syn.shift D) ⟶ entry (Syn.shift A) (var 0) ≐ zero)

ipra_subst zeroCoordinates [subst_entry, Syn.subst_shift, Syn.shift_subst]

theorem zero_coordinates_at (A D i : PTm k) (h : Γ ⊢[PRAAx] zeroCoordinates A D)
    (hi : Γ ⊢[PRAAx] lt i D) : Γ ⊢[PRAAx] entry A i ≐ zero := by
  have hiEq : Γ ⊢[PRAAx] lt i D ⟶ entry A i ≐ zero := by
    ipra_simpa_inst [zeroCoordinates, Fm.subst_imp, Fm.subst_eq, subst_lt, subst_entry,
      ConciseIPRA.PTm.subst_zero] using
      Prf.allE i h
  exact hiEq.impE hi

theorem zero_coordinates_congr (D : PTm k) {A B : PTm k} (he : Γ ⊢[PRAAx] A ≐ B)
    (h : Γ ⊢[PRAAx] zeroCoordinates A D) : Γ ⊢[PRAAx] zeroCoordinates B D := by
  let G : Fm PTm 2 := zeroCoordinates (var 0) (var 1)
  have hA : Γ ⊢[PRAAx] G.subst ![A,D] := by
    simpa only [G, subst_zeroCoordinates, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one] using h
  have hB := Prf.eqSubst G ![A,D] ![B,D] (fun i ↦ by
    fin_cases i
    · exact he
    · exact .eqRefl D) hA
  simpa only [G, subst_zeroCoordinates, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one] using hB

private theorem row_sum_zero (T A B D i l : PTm k)
    (h : Γ ⊢[PRAAx] (entry A i ≐ zero) ⋎ zeroCoordinates B D) :
    Γ ⊢[PRAAx] ap2 (sumF (rowB body)) D (pairT i (data T A B l)) ≐ zero := by
  apply sum_zero_of_bounded
  refine .allI (.impI ?_)
  let Δ := lt (var 0) (Syn.shift D) :: Γ.map Fm.shift
  have hs : Δ ⊢[PRAAx] (entry (Syn.shift A) (Syn.shift i) ≐ zero) ⋎
      zeroCoordinates (Syn.shift B) (Syn.shift D) := by
    simpa only [Δ, Fm.shift, Fm.subst_or, Fm.subst_eq, subst_entry, subst_zeroCoordinates,
      Syn.shift, ConciseIPRA.PTm.subst_zero] using h.shift.wk
  have hTerm : Δ ⊢[PRAAx] summand (Syn.shift T) (Syn.shift A) (Syn.shift B)
      (Syn.shift i) (var 0) (Syn.shift l) ≐ zero := by
    refine .orE hs ?_ ?_
    · exact mul_eq_zero_of_left (mul_eq_zero_of_left Prf.hyp0)
    · exact mul_eq_zero_of_left (mul_eq_zero_of_right
        (zero_coordinates_at (Syn.shift B) (Syn.shift D) (var 0) Prf.hyp0 Prf.hyp0.wk))
  let x := data (Syn.shift T) (Syn.shift A) (Syn.shift B) (Syn.shift l)
  have eq : Δ ⊢[PRAAx] inst2 (rowB body) (var 0) (pairT (Syn.shift i) x) ≐ zero := by
    rw [inst2_rowB]
    exact ((congrInst3 body (fst_pair _ _) (.eqRefl _) (snd_pair _ _)).eqTrans
      (body_at _ _ _ _ _ _)).eqTrans hTerm
  simpa only [Δ, x, Syn.shift, subst_pairT, subst_data] using eq

/-- The computed multiplication at any coordinate vanishes if either
input vector has zero entries across the residue basis. -/
theorem product_coordinate_zero (q T D A B l : PTm k)
    (h : Γ ⊢[PRAAx] zeroCoordinates A D ⋎ zeroCoordinates B D) :
    Γ ⊢[PRAAx] productCoordinate q T D A B l ≐ zero := by
  have hSum : Γ ⊢[PRAAx] ap2 (sumF (oB body)) D (pairT D (data T A B l)) ≐ zero := by
    apply sum_zero_of_bounded
    refine .allI (.impI ?_)
    let Δ := lt (var 0) (Syn.shift D) :: Γ.map Fm.shift
    have hs : Δ ⊢[PRAAx] zeroCoordinates (Syn.shift A) (Syn.shift D) ⋎
        zeroCoordinates (Syn.shift B) (Syn.shift D) := by
      simpa only [Δ, Fm.shift, Fm.subst_or, subst_zeroCoordinates, Syn.shift] using h.shift.wk
    have hz : Δ ⊢[PRAAx] (entry (Syn.shift A) (var 0) ≐ zero) ⋎
        zeroCoordinates (Syn.shift B) (Syn.shift D) :=
      .orE hs (.orI₁ (zero_coordinates_at (Syn.shift A) (Syn.shift D) (var 0) Prf.hyp0 Prf.hyp0.wk))
        (.orI₂ Prf.hyp0)
    have eq := (oB_at body (var 0) (Syn.shift D)
      (data (Syn.shift T) (Syn.shift A) (Syn.shift B) (Syn.shift l))).eqTrans
      (row_sum_zero _ _ _ _ _ _ hz)
    simpa only [Δ, Syn.shift, subst_pairT, subst_data] using eq
  exact (congrAp2 remF hSum (.eqRefl _)).eqTrans (rem_zero q)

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
