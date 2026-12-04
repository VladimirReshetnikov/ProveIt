import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Gaussian.StandardGaussianFiniteFolds
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Filling.TerminalFillingPolynomialRows
import Mathlib.Algebra.Polynomial.Roots

/-!
# Standard-model coefficients of the original filling table

The marked coefficient reader reverses the stored Horner order, and
returns zero for powers beyond the actual buffer. The theorem reads
the literal coefficient-table entries, including padding.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingCoefficientReading

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.PacketLanguage (value)
open StandardArithmetic (eval_eq_single eval_monus eval_succ holds_le holds_lt)
open StandardGaussian (readGaussian readGaussian_congr)
open StandardGaussianFiniteFolds
  (eval_numeral read_eq_of_value_eq read_qzero bufferPolynomial polynomialPrefix
    prefix_coefficient_inside prefix_coefficient_outside)
open GaussianPolynomialDeterminantTerms (cell)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open TerminalFillingPolynomialProduct (fillingPolynomial filling_polynomial_length)
open TerminalFillingPolynomialRows
  (coefficient coefficient_inside coefficient_outside bufferDegree coefficientTable coefficient_table_at)

open scoped Fm

variable {k : ℕ}

private theorem eval_pred (x : PTm k) (e : Fin k → ℕ) :
    termValue (pred x) e = (termValue x e).pred := by
  change value Sym.pred (fun i : Fin 1 => termValue (![x] i) e) = _
  have h : (fun i : Fin 1 => termValue (![x] i) e) = (fun _ => termValue x e) := by
    funext i
    rw [Subsingleton.elim i 0]
    rfl
  rw [h]
  cases termValue x e <;> rfl

theorem read_buffer_coefficient (C j : PTm k) (e : Fin k → ℕ) (hp : 0 < termValue (length C) e) :
    readGaussian (coefficient C j) e = (bufferPolynomial C e).coeff (termValue j e) := by
  let m := termValue (length C) e
  let a := termValue j e
  have bound : termValue (bufferDegree C) e = m - 1 := eval_pred (length C) e
  by_cases ha : a < m
  · have h := (holds_le j (bufferDegree C) e).2 (by rw [bound]; change a ≤ m - 1; omega)
    have actual := read_eq_of_value_eq e (eval_eq_single e h (coefficient_inside C j Prf.hyp0))
    have idx := read_eq_of_value_eq e (u := entry C (monus (bufferDegree C) j))
      (v := entry C (num (m - 1 - a))) (by
        have want : termValue (monus (bufferDegree C) j) e = termValue (num (m - 1 - a)) e := by
          rw [eval_monus,bound,eval_numeral]
        exact eval_entry_congr C _ _ e want)
    exact actual.trans (idx.trans (prefix_coefficient_inside C e m a ha).symm)
  · have h := (holds_lt (bufferDegree C) j e).2 (by rw [bound]; change m - 1 < a; omega)
    have actual := read_eq_of_value_eq e (eval_eq_single e h (coefficient_outside C j Prf.hyp0))
    exact actual.trans ((read_qzero e).trans (prefix_coefficient_outside C e m a (Nat.le_of_not_gt ha)).symm)
where
  eval_entry_congr {k : ℕ} (C i j : PTm k) (e : Fin k → ℕ) (h : termValue i e = termValue j e) :
      termValue (entry C i) e = termValue (entry C j) e := by
    have inst (v : PTm k) : inst2 (entry (var 0) (var 1)) C v = entry C v := by
      simp only [inst2,LeanProofs.IPRA.Foundations.MasterCertificate.subst_entry,Syn.subst_var,
        Matrix.cons_val_zero,Matrix.cons_val_one]
    rw [← inst i, ← inst j, StandardArithmetic.eval_inst2, StandardArithmetic.eval_inst2, h]

theorem read_coefficient_table (F b d count H i j : PTm k) (e : Fin k → ℕ)
    (hi : termValue i e < termValue count e) (hj : termValue j e ≤ termValue H e) :
    readGaussian (cell (coefficientTable F b d count H) i j) e =
      (bufferPolynomial (fillingPolynomial (entry F i) b d) e).coeff (termValue j e) := by
  let C := fillingPolynomial (entry F i) b d
  have index : ([] : List (Fm PTm k)) ⊢[PRAAx] lt i count ⟶ le j H ⟶
      cell (coefficientTable F b d count H) i j ≐ coefficient C j :=
    .impI (.impI (coefficient_table_at F b d count H i j Prf.hyp1 Prf.hyp0))
  have value := LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA.naturalTerms_sound index e (by simp)
  have actual := read_eq_of_value_eq e (value ((holds_lt i count e).2 hi) ((holds_le j H e).2 hj))
  have positive : 0 < termValue (length C) e := by
    have size := StandardArithmetic.eval_eq e (filling_polynomial_length (entry F i) b d)
    change 0 < termValue (length (fillingPolynomial (entry F i) b d)) e
    rw [size,eval_succ]
    exact Nat.succ_pos _
  exact actual.trans (read_buffer_coefficient C j e positive)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingCoefficientReading
