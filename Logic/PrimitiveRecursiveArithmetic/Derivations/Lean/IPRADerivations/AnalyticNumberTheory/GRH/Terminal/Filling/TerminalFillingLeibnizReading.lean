import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Filling.TerminalFillingCoefficientReading
import Mathlib.Algebra.Polynomial.BigOperators

/-!
# Read the filling compiler as a polynomial Leibniz expansion

The standard-model polynomial uses the actual retained words and
their signs, with an ordinary power of X for each original label.
Evaluation compares it directly with the arithmetized determinant.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingLeibnizReading

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms_sound)
open StandardArithmetic (eval_eq holds_lt)
open StandardGaussian (readGaussian readGaussian_congr)
open StandardGaussianFiniteFolds
  (eval_numeral read_eq_of_value_eq read_sum read_product bufferPolynomial read_evaluate naturalPoint read_naturalPoint)
open ComplexPhaseReading (read_qmul read_power)
open GaussianPolynomialDeterminant (wordCode)
open GaussianPolynomialDeterminantTerms (cell signPoint)
open GaussianScalarDeterminant
  (scalarDet scalar_leibniz scalarSum signedTerm signed_body_at factorBody factorData rawProduct factor_body_at)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (count digit digit_bound)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open TerminalFillingPolynomialMinor
  (scalarTable scalar_at exponentAt polynomialMinor horizon horizon_covers minor_specialization)
open TerminalFillingPolynomialProduct
  (scalarBody scalar_column_at fillingValue fillingPolynomial filling_polynomial_value)
open TerminalFillingPolynomialRows (coefficientTable)
open TerminalFillingCoefficientReading (read_coefficient_table)

open scoped Fm BigOperators

variable {k : ℕ}

private theorem eval_lt_numeral (a b : PTm k) (e : Fin k → ℕ)
    (h : termValue a e < termValue b e) :
    LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA.naturalTerms.Holds (lt a b) e :=
  (holds_lt a b e).2 h

/-- The signed sum of monomials at the actual numerical permutation words. -/
noncomputable def minorPolynomial (E b m : PTm k) (e : Fin k → ℕ) : Polynomial ℂ :=
  ∑ s ∈ Finset.range (termValue (count m) e),
    let w := wordCode m (num s)
    Polynomial.C (readGaussian (signPoint m w) e) *
      ∏ i ∈ Finset.range (termValue m e),
        Polynomial.X ^ termValue (exponentAt E b (digit m w (num i)) (num i)) e

private theorem read_scalar_entry (E b m z w : PTm k) (e : Fin k → ℕ) (i : ℕ)
    (hi : i < termValue m e) :
    readGaussian (cell (scalarTable E b m z) (digit m w (num i)) (num i)) e =
      readGaussian z e ^ termValue (exponentAt E b (digit m w (num i)) (num i)) e := by
  have hI := eval_lt_numeral (num i : PTm k) m e (by simpa only [eval_numeral] using hi)
  have hw : ([] : List (Fm PTm k)) ⊢[PRAAx]
      lt (num i : PTm k) m ⟶ lt (digit m w (num i)) m :=
    .impI (digit_bound m w (num i) Prf.hyp0)
  have hr := naturalTerms_sound hw e (by simp) hI
  have cellEq : ([] : List (Fm PTm k)) ⊢[PRAAx]
      lt (digit m w (num i)) m ⟶ lt (num i : PTm k) m ⟶
      cell (scalarTable E b m z) (digit m w (num i)) (num i) ≐
        GaussianRationalReciprocal.power z (exponentAt E b (digit m w (num i)) (num i)) :=
    .impI (.impI (scalar_at E b m z (digit m w (num i)) (num i) Prf.hyp1 Prf.hyp0))
  exact (read_eq_of_value_eq e (naturalTerms_sound cellEq e (by simp) hr hI)).trans
    (read_power _ _ e)

/-- The scalar determinant program evaluates the same signed univariate monomial sum. -/
theorem read_scalar_minor (E b m z : PTm k) (e : Fin k → ℕ) :
    readGaussian (scalarDet (scalarTable E b m z) m) e =
      (minorPolynomial E b m e).eval (readGaussian z e) := by
  let A := scalarTable E b m z
  rw [readGaussian_congr e (scalar_leibniz A m)]
  unfold scalarSum minorPolynomial
  rw [read_sum, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun s _ => ?_
  let w := wordCode m (num s)
  rw [readGaussian_congr e (signed_body_at A m (num s)), signedTerm, read_qmul,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
  congr 1
  unfold rawProduct
  rw [read_product]
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [readGaussian_congr e (factor_body_at A m w (num i)), Polynomial.eval_pow, Polynomial.eval_X]
  exact read_scalar_entry E b m z w e i (Finset.mem_range.mp hi)

private theorem polynomial_eq_of_naturals {P Q : Polynomial ℂ}
    (h : ∀ j : ℕ, P.eval (j : ℂ) = Q.eval (j : ℂ)) : P = Q := by
  classical
  by_contra hn
  have hne : P - Q ≠ 0 := sub_ne_zero.mpr hn
  have subset : Set.range (fun j : ℕ => (j : ℂ)) ⊆ ((P-Q).roots.toFinset : Set ℂ) := by
    rintro _ ⟨j, rfl⟩
    have root : (P-Q).eval (j : ℂ) = 0 := by rw [Polynomial.eval_sub,h,sub_self]
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr root)
  exact (Set.infinite_range_of_injective (Nat.cast_injective (R := ℂ)))
    (((P-Q).roots.toFinset.finite_toSet).subset subset)

theorem read_minor_polynomial (E b m : PTm k) (e : Fin k → ℕ) :
    bufferPolynomial (polynomialMinor E b m (horizon E b m)) e = minorPolynomial E b m e := by
  apply polynomial_eq_of_naturals
  intro j
  let z : PTm k := naturalPoint (num j)
  have eq := (read_evaluate (polynomialMinor E b m (horizon E b m)) z e).symm.trans
    ((readGaussian_congr e (minor_specialization E b m (horizon E b m) z (horizon_covers E b m))).trans
      (read_scalar_minor E b m z e))
  have he : readGaussian z e = (j : ℂ) := by
    change readGaussian (naturalPoint (num j : PTm k)) e = (j : ℂ)
    rw [read_naturalPoint,eval_numeral]
  simpa only [he] using eq

private def selectedColumn (F : PTm k) (s : ℕ) : PTm k := entry F (num s)

/-- Multiply the signed column expansions of the actual marking. -/
noncomputable def fillingReference (F b d : PTm k) (e : Fin k → ℕ) : Polynomial ℂ :=
  ∏ s ∈ Finset.range (termValue d e),
    minorPolynomial (fstT (selectedColumn F s)) b (sndT (selectedColumn F s)) e

theorem read_filling_polynomial (F b d : PTm k) (e : Fin k → ℕ) :
    bufferPolynomial (fillingPolynomial F b d) e = fillingReference F b d e := by
  apply polynomial_eq_of_naturals
  intro j
  let z : PTm k := naturalPoint (num j)
  have he : readGaussian z e = (j : ℂ) := by
    change readGaussian (naturalPoint (num j : PTm k)) e = (j : ℂ)
    rw [read_naturalPoint,eval_numeral]
  rw [← he, ← read_evaluate, readGaussian_congr e (filling_polynomial_value F b d z)]
  unfold fillingValue fillingReference
  rw [read_product, Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun s _ => ?_
  rw [readGaussian_congr e (scalar_column_at F b (num s) z)]
  exact read_scalar_minor _ _ _ z e

/-- In the standard model every literal table entry is the corresponding coefficient of the
signed product of minors using the original selected variable labels. -/
theorem read_filling_table (F b d count H i j : PTm k) (e : Fin k → ℕ)
    (hi : termValue i e < termValue count e) (hj : termValue j e ≤ termValue H e) :
    readGaussian (cell (coefficientTable F b d count H) i j) e =
      (fillingReference (entry F i) b d e).coeff (termValue j e) := by
  rw [read_coefficient_table F b d count H i j e hi hj, read_filling_polynomial]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingLeibnizReading
