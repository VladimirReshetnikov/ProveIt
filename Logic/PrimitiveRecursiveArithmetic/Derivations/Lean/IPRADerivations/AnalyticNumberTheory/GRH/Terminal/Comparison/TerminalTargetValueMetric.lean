import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.FiniteAlgebra.TerminalFiniteRationalAlgebra
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.StandardEuclideanReading
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# The rational metric of the target value coordinates

Source target coordinates are indexed by a class and a Weyl index. The
metric is the identity on the former times the common rational Weyl Gram
matrix on the latter. Code this block lookup with both indices open.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalTargetValueMetric

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (naturalTerms termValue)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Analysis.GaussianRationalHorner (qzero subst_qzero)
open LeanProofs.IPRA.Analysis.RationalArithmetic (select subst_select select_one select_zero)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open StandardArithmetic (eval_eq_single eval_zero)
open StandardGaussian (readGaussian readGaussian_congr)
open StandardGaussianFiniteFolds (eval_numeral read_eq_of_value_eq read_qzero)
open TerminalFiniteRationalAlgebra (rationalCode read_rational_code)
open TerminalSignedTableReading (vectorCode vector_entry)

open scoped Kronecker

set_option autoImplicit false
set_option maxHeartbeats 350000

variable {k s c : ℕ} {Γ : List (Fm PTm k)}

/-- Read a block of the target value metric at its class pair and Weyl pair. -/
def valueMetricEntry (W p q i j : PTm k) : PTm k := select (eqb p q) qzero (cell W i j)

ipra_subst valueMetricEntry [subst_select, subst_eqb, subst_qzero, subst_cell]

theorem value_metric_same (W p q i j : PTm k) (h : Γ ⊢[PRAAx] p ≐ q) :
    Γ ⊢[PRAAx] valueMetricEntry W p q i j ≐ cell W i j :=
  select_one _ _ _ (eqb_of_eq h)

theorem value_metric_different (W p q i j : PTm k) (h : Γ ⊢[PRAAx] neg (p ≐ q)) :
    Γ ⊢[PRAAx] valueMetricEntry W p q i j ≐ qzero :=
  select_zero _ _ _ (eqb_of_ne h)

/-- Compile the supplied original rational Weyl Gram block. -/
def rationalWeylMetric (G : Matrix (Fin s) (Fin s) ℚ) : PTm k :=
  vectorCode fun i => vectorCode fun j => rationalCode (G i j)

theorem rational_weyl_metric_at (G : Matrix (Fin s) (Fin s) ℚ) (i j : Fin s) :
    ([] : List (Fm PTm k)) ⊢[PRAAx] cell (rationalWeylMetric G) (num i.val) (num j.val) ≐
      rationalCode (G i j) := by
  unfold rationalWeylMetric
  exact (entry_congr (vector_entry (fun i => vectorCode fun j => rationalCode (G i j)) i)
    (.eqRefl (num j.val))).eqTrans (vector_entry (fun j => rationalCode (G i j)) j)

/-- The literal metric lookup is precisely the same block diagonal metric as
the original source, including the zero between distinct classes. -/
theorem read_value_metric_entry (G : Matrix (Fin s) (Fin s) ℚ) (e : Fin k → ℕ)
    (p q : Fin c) (i j : Fin s) :
    readGaussian (valueMetricEntry (rationalWeylMetric G) (num p.val) (num q.val) (num i.val) (num j.val)) e =
      ((((1 : Matrix (Fin c) (Fin c) ℚ) ⊗ₖ G) (p,i) (q,j) : ℚ) : ℂ) := by
  rw [Matrix.kronecker_apply, Matrix.one_apply]
  by_cases same : p = q
  · have h : naturalTerms.Holds ((num p.val : PTm k) ≐ num q.val) e := by
      change termValue (num p.val : PTm k) e = termValue (num q.val : PTm k) e
      simp only [same]
    rw [read_eq_of_value_eq e (eval_eq_single e h (value_metric_same _ _ _ _ _ Prf.hyp0)),
      readGaussian_congr e (rational_weyl_metric_at G i j), read_rational_code, if_pos same, _root_.one_mul]
  · have value : p.val ≠ q.val := fun h => same (Fin.ext h)
    have h : naturalTerms.Holds (neg ((num p.val : PTm k) ≐ num q.val)) e := by
      change (termValue (num p.val : PTm k) e = termValue (num q.val : PTm k) e) → False
      simpa only [eval_numeral] using value
    rw [read_eq_of_value_eq e (eval_eq_single e h (value_metric_different _ _ _ _ _ Prf.hyp0)),
      read_qzero, if_neg same]
    simp

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalTargetValueMetric
