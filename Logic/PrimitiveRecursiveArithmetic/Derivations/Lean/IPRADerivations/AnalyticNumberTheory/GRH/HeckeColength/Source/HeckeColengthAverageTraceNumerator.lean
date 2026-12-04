import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueDeterminant

/-! The Cramer numerator for the original restricted averaging trace,
using the same literal residue determinant on every column replacement. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthAverageTraceNumerator

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Analysis.GaussianRationalFiberVandermonde (table table_lookup subst_table)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open HeckeColengthResidueDeterminant (residueDeterminant subst_residueDeterminant)
open StandardArithmetic (eval_sumF eval_inst2 eval_rem)
open StandardGaussianFiniteFolds (eval_numeral)
open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 420000

variable {k : ℕ} {Γ : List (Fm PTm k)}

private def replacementBody : PTm 3 :=
  let p := var 2
  let a := fstT p
  let b := fstT (sndT p)
  let target := sndT (sndT p)
  sel (eqb (var 1) target) (cell b (var 0) (var 1)) (cell a (var 0) (var 1))

/-- Replace column `j` by the corresponding column of the source action,
leaving every other column of the selected minor unchanged. -/
def replaceActionColumn (A C n j : PTm k) : PTm k := table replacementBody n n (pairT A (pairT C j))
ipra_subst replaceActionColumn [subst_table, subst_pairT]

theorem replace_action_column_at (A C n j i s : PTm k)
    (hi : Γ ⊢[PRAAx] lt i n) (hs : Γ ⊢[PRAAx] lt s n) :
    Γ ⊢[PRAAx] cell (replaceActionColumn A C n j) i s ≐ sel (eqb s j) (cell C i s) (cell A i s) := by
  refine (table_lookup replacementBody n n (pairT A (pairT C j)) i s hi hs).eqTrans ?_
  simp only [replacementBody, sel, PTm.subst_add, PTm.subst_mul, PTm.subst_monus, subst_eqb, subst_cell,
    subst_fstT, subst_sndT, one, ConciseIPRA.PTm.subst_zero, ConciseIPRA.PTm.subst_succ, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  have a := fst_pair (Γ := Γ) A (pairT C j)
  have b := snd_pair (Γ := Γ) A (pairT C j)
  ipra_congr (sel (eqb (var 0) (var 1)) (cell (var 2) (var 3) (var 0)) (cell (var 4) (var 3) (var 0)) : PTm 5)
    with [.eqRefl s, b.sndE, b.fstE, .eqRefl i, a] using [sel, PTm.subst_add, PTm.subst_mul, PTm.subst_monus]

private def numeratorData (q T D U A C n l : PTm k) : PTm k := pairVector 7 ![q,T,D,U,A,C,n,l]
ipra_subst numeratorData [pairVector, subst_pairT]

private def numeratorTerm (q T D U A C n j l : PTm k) : PTm k :=
  entry (residueDeterminant q T D U (replaceActionColumn A C n j) n) l
ipra_subst numeratorTerm [subst_entry, subst_residueDeterminant, subst_replaceActionColumn]

private def numeratorBody : PTm 2 :=
  let x := var 1
  numeratorTerm (pairVectorField 7 x 0) (pairVectorField 7 x 1) (pairVectorField 7 x 2) (pairVectorField 7 x 3)
    (pairVectorField 7 x 4) (pairVectorField 7 x 5) (pairVectorField 7 x 6) (var 0) (pairVectorField 7 x 7)

private theorem numerator_body_at (q T D U A C n j l : PTm k) :
    Γ ⊢[PRAAx] inst2 numeratorBody j (numeratorData q T D U A C n l) ≐ numeratorTerm q T D U A C n j l := by
  simp only [numeratorBody, inst2, subst_numeratorTerm, subst_pairVectorField, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have read (a : Fin 8) : Γ ⊢[PRAAx] pairVectorField 7 (numeratorData q T D U A C n l) a ≐ ![q,T,D,U,A,C,n,l] a :=
    pairVectorField_eq 7 ![q,T,D,U,A,C,n,l] (.eqRefl _) a
  ipra_congr (numeratorTerm (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8) : PTm 9)
    with [read 0, read 1, read 2, read 3, read 4, read 5, read 6, .eqRefl j, read 7]

/-- The trace numerator is the sum of the original determinants with one
column replaced, reduced at the common working precision. -/
def orbitTraceNumerator (q T D U A C n l : PTm k) : PTm k :=
  rem (ap2 (sumF numeratorBody) n (numeratorData q T D U A C n l)) q
ipra_subst orbitTraceNumerator [subst_ap2, subst_numeratorData]

/-- The literal compiled fold reads the same Cramer determinant sum in
standard arithmetic. Every summand retains the common residue basis. -/
theorem orbit_trace_numerator_reads (q T D U A C n l : PTm k) (e : Fin k → ℕ)
    (hq : 0 < termValue q e) :
    termValue (orbitTraceNumerator q T D U A C n l) e =
      (∑ j : Fin (termValue n e), termValue (entry
        (residueDeterminant q T D U (replaceActionColumn A C n (num j.val)) n) l) e) % termValue q e := by
  unfold orbitTraceNumerator
  rw [eval_rem _ _ e hq, eval_sumF, ← Fin.sum_univ_eq_sum_range]
  apply congrArg (fun x : ℕ => x % termValue q e)
  refine Finset.sum_congr rfl fun j _ => ?_
  conv_lhs => rw [← eval_numeral j.val e, ← eval_inst2,
    StandardArithmetic.eval_eq e (numerator_body_at q T D U A C n (num j.val) l)]
  rfl

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthAverageTraceNumerator
