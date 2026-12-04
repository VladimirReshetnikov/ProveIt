import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.ComplexPhaseReading
import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.GaussianRationalFiniteProduct
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Standard-model interpretation of the finite Gaussian folds

Read the same primitive-recursive sum, product and Horner programs
used to construct the marked filling polynomials.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.StandardGaussianFiniteFolds

open_ipra
open LeanProofs.ConciseIPRA.PTm (app zero succ)
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue term_subst)
open StandardArithmetic (eval_zero eval_succ eval_inst2)
open StandardGaussian (readGaussian readGaussian_subst readGaussian_congr read_ofGaussian readInteger_nat)
open ComplexPhaseReading (read_qadd read_qmul read_qone)
open GaussianRationalHorner (qzero horner evaluate horner_zero horner_succ)
open GaussianRationalFiniteProduct (qprod product_zero product_succ)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)

open scoped Fm BigOperators

variable {k : ℕ}

@[simp] theorem eval_numeral (j : ℕ) (e : Fin k → ℕ) : termValue (num j) e = j := by
  induction j with
  | zero => exact eval_zero e
  | succ j ih => simp only [num,eval_succ,ih]

theorem read_eq_of_value_eq (e : Fin k → ℕ) {u v : PTm k} (h : termValue u e = termValue v e) :
    readGaussian u e = readGaussian v e := by
  have tr (x : PTm k) : readGaussian x e = readGaussian (var 0 : PTm 1) (fun _ => termValue x e) := by
    simpa only [Syn.subst_var] using (readGaussian_subst (var 0 : PTm 1) (fun _ => x) e)
  rw [tr u, tr v, h]

theorem read_app_congr (e : Fin k → ℕ) {j : ℕ} (f : PR j) (u v : Fin j → PTm k)
    (h : ∀ i, termValue (u i) e = termValue (v i) e) :
    readGaussian (app f u) e = readGaussian (app f v) e := by
  apply read_eq_of_value_eq e
  have ev (x : Fin j → PTm k) : termValue (app f x) e =
      LeanProofs.IPRA.AnalyticNumberTheory.Riemann.PacketLanguage.value f (fun i => termValue (x i) e) := rfl
  rw [ev u, ev v, funext h]

@[simp] theorem read_qzero (e : Fin k → ℕ) : readGaussian (qzero : PTm k) e = 0 := by
  rw [qzero,ComplexLogarithmRemainder.zeroCode,
    read_ofGaussian _ _ _ e (le_refl _),readInteger_nat,eval_zero]
  apply Complex.ext <;> simp

theorem read_inst2_congr (t : PTm 2) (e : Fin k → ℕ) {i j x y : PTm k}
    (hi : termValue i e = termValue j e) (hx : termValue x e = termValue y e) :
    readGaussian (inst2 t i x) e = readGaussian (inst2 t j y) e :=
  read_eq_of_value_eq e (by rw [eval_inst2,eval_inst2,hi,hx])

theorem read_product (t : PTm 2) (N x : PTm k) (e : Fin k → ℕ) :
    readGaussian (qprod t N x) e =
      ∏ i ∈ Finset.range (termValue N e), readGaussian (inst2 t (num i) x) e := by
  have numeral (j : ℕ) : readGaussian (qprod t (num j) x) e =
      ∏ i ∈ Finset.range j, readGaussian (inst2 t (num i) x) e := by
    induction j with
    | zero => rw [num, readGaussian_congr e (product_zero t x), read_qone, Finset.prod_range_zero]
    | succ j ih =>
        rw [num, readGaussian_congr e (product_succ t (num j) x), read_qmul, ih, Finset.prod_range_succ]
  refine (read_app_congr e (GaussianRationalFiniteProduct.productF t) ![N,x] ![num (termValue N e),x] ?_).trans
    (numeral (termValue N e))
  intro i
  fin_cases i
  · change termValue N e = termValue (num (termValue N e)) e
    exact (eval_numeral _ e).symm
  · rfl

theorem read_sum (t : PTm 2) (N x : PTm k) (e : Fin k → ℕ) :
    readGaussian (GaussianRationalFiniteSum.sum t N x) e =
      ∑ i ∈ Finset.range (termValue N e), readGaussian (inst2 t (num i) x) e := by
  have numeral (j : ℕ) : readGaussian (GaussianRationalFiniteSum.sum t (num j) x) e =
      ∑ i ∈ Finset.range j, readGaussian (inst2 t (num i) x) e := by
    induction j with
    | zero =>
        rw [num, readGaussian_congr e (GaussianRationalFiniteSum.sum_zero t x), read_qzero, Finset.sum_range_zero]
    | succ j ih =>
        rw [num, readGaussian_congr e (GaussianRationalFiniteSum.sum_succ t (num j) x),
          read_qadd, ih, Finset.sum_range_succ]
  let t0 : PTm 2 := GaussianRationalFiniteSum.sum t (var 0) (var 1)
  have cut := read_inst2_congr t0 e (i := N) (j := num (termValue N e)) (x := x) (y := x)
    (eval_numeral _ e).symm rfl
  have cut' : readGaussian (GaussianRationalFiniteSum.sum t N x) e =
      readGaussian (GaussianRationalFiniteSum.sum t (num (termValue N e)) x) e := by
    simpa only [t0,inst2,GaussianRationalFiniteSum.subst_sum,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
      using cut
  exact cut'.trans (numeral (termValue N e))

/-- Interpret a stored highest-degree-first prefix as a polynomial over the complex numbers. -/
noncomputable def polynomialPrefix (C : PTm k) (e : Fin k → ℕ) : ℕ → Polynomial ℂ
  | 0 => 0
  | j+1 => polynomialPrefix C e j * Polynomial.X + Polynomial.C (readGaussian (entry C (num j)) e)

theorem read_horner (C z m : PTm k) (e : Fin k → ℕ) :
    readGaussian (horner C z m) e
      = (polynomialPrefix C e (termValue m e)).eval (readGaussian z e) := by
  have numeral (j : ℕ) : readGaussian (horner C z (num j)) e =
      (polynomialPrefix C e j).eval (readGaussian z e) := by
    induction j with
    | zero => rw [num, readGaussian_congr e (horner_zero C z), read_qzero, polynomialPrefix, Polynomial.eval_zero]
    | succ j ih =>
        rw [num, readGaussian_congr e (horner_succ C z (num j)),
          read_qadd, read_qmul, ih, polynomialPrefix, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_X, Polynomial.eval_C]
  refine (read_app_congr e GaussianRationalHorner.hornerF ![m,C,z] ![num (termValue m e),C,z] ?_).trans
    (numeral (termValue m e))
  intro i
  fin_cases i
  · change termValue m e = termValue (num (termValue m e)) e
    exact (eval_numeral _ e).symm
  · rfl
  · rfl

/-- Read the whole original coefficient buffer, including the empty buffer. -/
noncomputable def bufferPolynomial (C : PTm k) (e : Fin k → ℕ) : Polynomial ℂ :=
  polynomialPrefix C e (termValue (length C) e)

theorem read_evaluate (C z : PTm k) (e : Fin k → ℕ) :
    readGaussian (evaluate C z) e = (bufferPolynomial C e).eval (readGaussian z e) :=
  read_horner C z (length C) e

theorem prefix_coefficient_inside (C : PTm k) (e : Fin k → ℕ) (m j : ℕ) (hj : j < m) :
    (polynomialPrefix C e m).coeff j = readGaussian (entry C (num (m - 1 - j))) e := by
  induction m generalizing j with
  | zero => omega
  | succ m ih =>
      cases j with
      | zero =>
          rw [polynomialPrefix, Polynomial.coeff_add, Polynomial.coeff_mul_X_zero,
            Polynomial.coeff_C_zero, _root_.zero_add]
          rw [show m + 1 - 1 - 0 = m by omega]
      | succ j =>
          rw [polynomialPrefix,Polynomial.coeff_add,Polynomial.coeff_mul_X]
          simp only [Polynomial.coeff_C, Nat.succ_ne_zero, if_false, _root_.add_zero]
          rw [ih j (by omega), show m + 1 - 1 - (j + 1) = m - 1 - j by omega]

theorem prefix_coefficient_outside (C : PTm k) (e : Fin k → ℕ) (m j : ℕ) (hj : m ≤ j) :
    (polynomialPrefix C e m).coeff j = 0 := by
  induction m generalizing j with
  | zero => simp [polynomialPrefix]
  | succ m ih =>
      have hj0 : 0 < j := by omega
      obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0.ne'
      rw [polynomialPrefix,Polynomial.coeff_add,Polynomial.coeff_mul_X]
      simp only [Polynomial.coeff_C, Nat.succ_ne_zero, if_false, _root_.add_zero]
      exact ih r (by omega)

/-- The original integer query with zero imaginary part and denominator one. -/
def naturalPoint (t : PTm k) : PTm k :=
  GaussianRationalHorner.ofGaussian (ComplexLogarithmRemainder.code (ZT.ofNat t) (ZT.ofNat zero)) one

theorem read_naturalPoint (t : PTm k) (e : Fin k → ℕ) : readGaussian (naturalPoint t) e = (termValue t e : ℂ) := by
  rw [naturalPoint,read_ofGaussian _ _ _ e (le_refl _),readInteger_nat,readInteger_nat,eval_zero]
  have h : termValue (one : PTm k) e = 1 := rfl
  rw [h]
  apply Complex.ext <;> simp

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.StandardGaussianFiniteFolds
