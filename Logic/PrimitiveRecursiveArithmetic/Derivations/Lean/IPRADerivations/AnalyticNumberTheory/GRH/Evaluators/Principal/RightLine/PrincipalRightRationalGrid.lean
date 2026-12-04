import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quadratic.QuadraticRightBoxGrid
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Taylor.PrincipalTaylorScheduledTable

/-!
# Rational right-hand certificate for the principal branch

The vertices and squared-norm comparison are rational. The tests read
the actual scheduled principal coefficient table by centered Horner
evaluation, and the result transfers to the full report rectangle.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRightRationalGrid

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms)
open DirichletCharacter StandardArithmetic Polynomial
open StandardGaussian (readInteger_nat)
open StandardGaussianFiniteFolds (eval_numeral)
open StandardGaussianCoefficientError (read_rationalLE)
open RationalIntegerNormalization (normalize)
open RationalArgmin (rationalLE)
open QuadraticRightBoxGrid (centeredVertex normSquare read_normalize read_centeredVertex read_normSquare re_box_lower)
open PrincipalRightBoxGrid (denominator first vertex principal_box_margin_of_vertices)
open PrincipalTaylorScheduledTable (scheduledTableF read_scheduled_program)
open PrincipalTaylorComputedApproximation (computedApproximant computedApproximant_error)
open PrincipalApproximantBounds (derivativeCap)
open QuarticTaylorApproximation (anchor innerRadius mem_inner_disk_of_rectangle)
open ComplexQuarticBoxCover (InBox)

variable {n : ℕ}

/-- Explicit precision paying one quarter of the requested margin. -/
def samplingPrecision (D : ℕ) : ℕ := 2+(Nat.log 2 D).succ

theorem sampling_payment (D : ℕ) (hD : 0 < D) : (1/2 : ℝ)^(samplingPrecision D) ≤ 1/(4*(D : ℝ)) := by
  let l := (Nat.log 2 D).succ
  have hpow : (D : ℝ) ≤ (2 : ℝ)^l := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < (2 : ℕ)) D).le
  have hD' : (0 : ℝ) < D := Nat.cast_pos.2 hD
  calc
    _ = 1/(4*(2 : ℝ)^l) := by
      change (1/2 : ℝ)^(2+l) = _
      simp only [one_div,inv_pow,pow_add,pow_two (2 : ℝ),mul_inv_rev]
      ring
    _ ≤ _ := div_le_div_of_nonneg_left zero_le_one (by positivity)
      (mul_le_mul_of_nonneg_left hpow (by norm_num))

/-- One exact rational comparison for the original compiled table. -/
def vertexGuard (q J k D S H i j : PTm n) : Fm PTm n :=
  rationalLE (normalize (ZT.ofNat one) (D*D))
    (normSquare (GaussianRationalHorner.evaluate
      (ConciseIPRA.PTm.app scheduledTableF ![q,J,k]) (centeredVertex J S H i j)))

/-- The bounded family of comparisons at all active mesh vertices. -/
def GridCertified (q J L H D : ℕ) : Prop :=
  let S := denominator q L H D
  ∀ i : Fin (4*S+1), ∀ j : Fin (2*H*S+1), first q L H D ≤ i.val →
    naturalTerms.Holds (vertexGuard (num q) (num J) (num (samplingPrecision D))
      (num D) (num S) (num H) (num i.val) (num j.val)) (Fin.elim0 : Fin 0 → ℕ)

theorem vertex_margin (q J k D S H i j : ℕ) (hD : 0 < D) (hS : 0 < S)
    (hc : naturalTerms.Holds (vertexGuard (num q) (num J) (num k) (num D)
      (num S) (num H) (num i) (num j)) (Fin.elim0 : Fin 0 → ℕ)) :
    1/(D : ℝ) ≤ ‖(computedApproximant q J k).eval (vertex S H i j)‖ := by
  let e : Fin 0 → ℕ := Fin.elim0
  have h := read_rationalLE _ _ e hc
  have hDen : 0 < termValue ((num D : PTm 0)*num D) e := by
    simp only [eval_mul,eval_numeral]
    exact Nat.mul_pos hD hD
  have hS' : 0 < termValue (num S : PTm 0) e := by rwa [eval_numeral]
  rw [read_normalize _ _ _ hDen,readInteger_nat,read_normSquare,read_scheduled_program,
    read_centeredVertex _ _ _ _ _ _ hS',sub_add_cancel,eval_mul] at h
  have hOne : termValue (one : PTm 0) e = 1 := rfl
  simp only [eval_numeral,hOne,Nat.cast_one,Nat.cast_mul] at h
  have hsq : (1/(D : ℝ))^2 = 1/((D : ℝ)*D) := by rw [div_pow,one_pow,pow_two]
  rw [← hsq] at h
  exact le_of_sq_le_sq h (by positivity)

/-- The literal rational mesh gives the original lower margin for the actual principal function. -/
theorem principal_box_margin (q J L H D : ℕ) [NeZero q] (hL : 0 < L) (hD : 0 < D)
    (hHJ : H ≤ J+8) (hc : GridCertified q J L H D) {z : ℂ} (hz : InBox L H z) :
    1/(2*(D : ℝ)) ≤ ‖LFunctionTrivChar₁ q z‖ := by
  let S := denominator q L H D
  let k := samplingPrecision D
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hS : 0 < S := by unfold S denominator PrincipalRightBoxGrid.meshBase derivativeCap; positivity
  refine principal_box_margin_of_vertices q L H D hL hD (computedApproximant q J k).eval ?_ ?_ hz
  · intro w hw
    have hheight : |w.im| ≤ (J : ℝ)+8 := hw.2.2.trans (by exact_mod_cast hHJ)
    exact (computedApproximant_error q J k (mem_inner_disk_of_rectangle J (re_box_lower hw)
      hw.2.1 hheight)).trans (sampling_payment D hD)
  · change ∀ i : Fin (4*S+1), ∀ j : Fin (2*H*S+1), first q L H D ≤ i.val →
      1/(D : ℝ) ≤ ‖(computedApproximant q J k).eval (vertex S H i.val j.val)‖
    intro i j hi
    exact vertex_margin q J k D S H i.val j.val hD hS (hc i j hi)

/-- Any common disk approximation of the actual principal function receives
its right-box comparison from the literal rational checks. -/
theorem log_derivative_error_of_certified_box (q J L H D : ℕ) [NeZero q] (hL : 0 < L)
    (hD : 0 < D) (hHJ : H ≤ J+8) (hc : GridCertified q J L H D)
    (P : Polynomial ℂ) {ε : ℝ} (hε : ε ≤ 1/(4*(D : ℝ)))
    (happrox : ∀ z, ‖z-(anchor J : ℂ)‖ ≤ innerRadius J →
      ‖P.eval z-LFunctionTrivChar₁ q z‖ ≤ ε) {z : ℂ} (hz : InBox L H z) :
    1/(4*(D : ℝ)) ≤ ‖P.eval z‖ ∧
      ‖P.derivative.eval z/P.eval z-deriv (LFunctionTrivChar₁ q) z/LFunctionTrivChar₁ q z‖ ≤
        (1024*(D : ℝ)+8*(D : ℝ)^2*(derivativeCap q J : ℝ))*ε :=
  PrincipalSplitLogDerivative.log_derivative_error_of_box_margin q J L H D hD hHJ P hε happrox hz
    (principal_box_margin q J L H D hL hD hHJ hc hz)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRightRationalGrid
