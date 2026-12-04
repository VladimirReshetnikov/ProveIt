import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Bordering.TerminalMarkedCoefficientBudget
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Root-of-unity samples of the original filling polynomials

The literal shared coefficient horizon supports an alternative family of
specializations at roots of unity. The same original variable substitution
and the existing integer-grid coefficient table determine these values.
This is a standard-model bridge for the evaluation vectors underlying the
short-column normalization in the source proof.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingCyclotomicReading

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue)
open StandardGaussian (readGaussian)
open StandardGaussianFiniteFolds (eval_numeral bufferPolynomial prefix_coefficient_outside)
open TerminalFillingDeterminantReading
  (fillingLabelsIn markingPolynomial fillingReference_specialize read_marked_coefficient)
open TerminalFillingLeibnizReading (fillingReference read_filling_polynomial)
open TerminalFillingPolynomialProduct (fillingPolynomial)
open TerminalFillingPolynomialRows (commonHorizon coefficientTable)
open TerminalMarkedCoefficientBudget (common_horizon_covers)
open TerminalMarkedKronecker (specialize specialize_X)

open scoped BigOperators

set_option autoImplicit false

variable {k : ℕ}

/-- The node at index `j` is a power of one primitive root of order `H+1`. -/
noncomputable def unitNode (H : ℕ) (j : Fin (H+1)) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (H+1 : ℕ)) ^ j.val

private theorem primitive_base (H : ℕ) :
    IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / (H+1 : ℕ))) (H+1) :=
  Complex.isPrimitiveRoot_exp _ (Nat.succ_ne_zero _)

/-- The number of distinct nodes is exactly the number of kept coefficients. -/
theorem unit_node_injective (H : ℕ) : Function.Injective (unitNode H) := by
  intro i j same
  exact Fin.ext ((primitive_base H).pow_inj i.isLt j.isLt same)

/-- All variable powers in the alternative specialization have norm one after every
ring embedding into a normed field, including the complex and p-adic embeddings. -/
theorem mapped_unit_node_power_norm {K : Type*} [NormedField K] (f : ℂ →+* K)
    (H : ℕ) (j : Fin (H+1)) (e : ℕ) : ‖f ((unitNode H j) ^ e)‖ = 1 := by
  have node : (unitNode H j) ^ (H+1) = 1 := by
    unfold unitNode
    rw [← pow_mul, Nat.mul_comm, pow_mul, (primitive_base H).pow_eq_one, one_pow]
  have mapped : (f ((unitNode H j) ^ e)) ^ (H+1) = 1 := by
    rw [← map_pow, ← pow_mul, Nat.mul_comm e (H+1), pow_mul, node, one_pow, map_one]
  apply (pow_eq_one_iff_of_nonneg (norm_nonneg _) (Nat.succ_ne_zero H)).1
  rw [← norm_pow, mapped, norm_one]

/-- Two polynomials within the shared horizon agree if they agree on these nodes. -/
theorem polynomial_eq_of_unit_samples (H : ℕ) (p q : Polynomial ℂ)
    (hp : p.natDegree ≤ H) (hq : q.natDegree ≤ H)
    (agree : ∀ j : Fin (H+1), p.eval (unitNode H j) = q.eval (unitNode H j)) : p = q := by
  apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq p q (unit_node_injective H) agree
  rw [Fintype.card_fin]
  exact Nat.lt_succ_of_le (max_le hp hq)

/-- Evaluate a whole coefficient vector simultaneously at all the unit nodes. -/
noncomputable def unitSampleMap (H : ℕ) : (Fin (H+1) → ℂ) →ₗ[ℂ] (Fin (H+1) → ℂ) :=
  LinearMap.pi (fun j => (Polynomial.leval (unitNode H j)).comp (Polynomial.ofFn (H+1)))

/-- Evaluating on the complete unit-node grid preserves and recovers the entire coefficient vector. -/
theorem unit_sample_map_injective (H : ℕ) : Function.Injective (unitSampleMap H) := by
  intro a b he
  classical
  apply Polynomial.injective_ofFn (R := ℂ) (H+1)
  refine polynomial_eq_of_unit_samples H _ _ ?_ ?_ (fun j => congrFun he j)
  · exact Nat.le_of_lt_succ (Polynomial.ofFn_natDegree_lt (Nat.succ_pos _) a)
  · exact Nat.le_of_lt_succ (Polynomial.ofFn_natDegree_lt (Nat.succ_pos _) b)

/-- The square table of unit samples is an invertible change of coordinates. -/
noncomputable def unitSampleEquiv (H : ℕ) : (Fin (H+1) → ℂ) ≃ₗ[ℂ] (Fin (H+1) → ℂ) :=
  LinearEquiv.ofInjectiveEndo (unitSampleMap H) (unit_sample_map_injective H)

/-- The map uses the literal finite sum of the original coefficients times powers of the node. -/
theorem unit_sample_map_at (H : ℕ) (a : Fin (H+1) → ℂ) (j : Fin (H+1)) :
    unitSampleMap H a j = ∑ i : Fin (H+1), a i * unitNode H j ^ i.val := by
  classical
  change (Polynomial.ofFn (H+1) a).eval (unitNode H j) = _
  rw [Polynomial.ofFn_eq_sum_monomial, Polynomial.eval_finsetSum]
  exact Finset.sum_congr rfl fun i _ => Polynomial.eval_monomial

private theorem specialize_eval (b : ℕ) (z : ℂ) {N : ℕ} (p : MvPolynomial (Fin N) ℂ) :
    (specialize b p).eval z = MvPolynomial.eval (fun i : Fin N => z ^ b ^ i.val) p := by
  have e : (Polynomial.evalRingHom z).comp (specialize (N := N) b) =
      MvPolynomial.eval (fun i : Fin N => z ^ b ^ i.val) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      rw [RingHom.comp_apply, MvPolynomial.eval_C, MvPolynomial.C_apply,
        TerminalMarkedKronecker.specialize_monomial, map_zero]
      simp
    · intro i
      simp [RingHom.comp_apply, specialize_X]
  exact DFunLike.congr_fun e p

/-- The actual marked polynomial fits within the literal horizon of the shared table. -/
theorem marking_specialization_fits (F B b d r s : PTm k) (e : Fin k → ℕ) {N : ℕ}
    (i : Fin (termValue s e)) (labels : fillingLabelsIn (entry B (num i.val)) d e N) :
    (specialize (termValue b e) (markingPolynomial (entry B (num i.val)) d e labels)).natDegree ≤
      termValue (commonHorizon F B b d r s) e := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [← fillingReference_specialize (entry B (num i.val)) b d e labels, ← read_filling_polynomial]
  exact prefix_coefficient_outside _ e _ j
    ((common_horizon_covers F B b d r s e i).trans (Nat.succ_le_of_lt hj))

/-- The exact existing coefficient entries evaluated at one unit node. -/
noncomputable def coefficientUnitSample (F B b d r s : PTm k) (e : Fin k → ℕ)
    (i : Fin (termValue s e)) (j : Fin (termValue (commonHorizon F B b d r s) e + 1)) : ℂ :=
  ∑ a : Fin (termValue (commonHorizon F B b d r s) e + 1),
    readGaussian (cell (coefficientTable B b d s (commonHorizon F B b d r s)) (num i.val) (num a.val)) e *
      unitNode (termValue (commonHorizon F B b d r s) e) j ^ a.val

/-- This value is the original product of selected minors at the same label powers, with a unit
node in place of the integer node used for coefficient extraction. -/
theorem read_coefficient_unit_sample (F B b d r s : PTm k) (e : Fin k → ℕ) {N : ℕ}
    (i : Fin (termValue s e)) (labels : fillingLabelsIn (entry B (num i.val)) d e N)
    (j : Fin (termValue (commonHorizon F B b d r s) e + 1)) :
    let H := termValue (commonHorizon F B b d r s) e
    let y := fun a : Fin N => unitNode H j ^ (termValue b e) ^ a.val
    coefficientUnitSample F B b d r s e i j = MvPolynomial.eval y (markingPolynomial (entry B (num i.val)) d e labels) := by
  intro H y
  let p := specialize (termValue b e) (markingPolynomial (entry B (num i.val)) d e labels)
  have bound : p.natDegree < H+1 := Nat.lt_succ_of_le (marking_specialization_fits F B b d r s e i labels)
  rw [← specialize_eval]
  change coefficientUnitSample F B b d r s e i j = p.eval (unitNode H j)
  rw [Polynomial.eval_eq_sum_range' bound, ← Fin.sum_univ_eq_sum_range]
  unfold coefficientUnitSample
  apply Finset.sum_congr rfl
  intro a _
  have hi : termValue (num i.val : PTm k) e < termValue s e := by
    simpa only [eval_numeral] using i.isLt
  have ha : termValue (num a.val : PTm k) e ≤ H := by
    simpa only [eval_numeral] using Nat.le_of_lt_succ a.isLt
  have eq := read_marked_coefficient B b d s (commonHorizon F B b d r s) (num i.val) (num a.val) e labels hi ha
  simpa only [p, H, eval_numeral] using congrArg (· * unitNode H j ^ a.val) eq

/-- The alternative sampling leaves the independence of the actual coefficient rows intact. -/
theorem coefficient_unit_sample_independent (F B b d r s : PTm k) (e : Fin k → ℕ)
    (h : LinearIndependent ℂ (fun (i : Fin (termValue s e))
      (j : Fin (termValue (commonHorizon F B b d r s) e + 1)) =>
        readGaussian (cell (coefficientTable B b d s (commonHorizon F B b d r s)) (num i.val) (num j.val)) e)) :
    LinearIndependent ℂ (coefficientUnitSample F B b d r s e) := by
  let H := termValue (commonHorizon F B b d r s) e
  have form : coefficientUnitSample F B b d r s e = unitSampleMap H ∘
      (fun (i : Fin (termValue s e)) (j : Fin (H+1)) =>
        readGaussian (cell (coefficientTable B b d s (commonHorizon F B b d r s)) (num i.val) (num j.val)) e) := by
    funext i j
    simp only [Function.comp_apply, unit_sample_map_at, coefficientUnitSample, H]
  rw [form]
  exact h.map' (unitSampleMap H) (LinearMap.ker_eq_bot_of_injective (unit_sample_map_injective H))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingCyclotomicReading
