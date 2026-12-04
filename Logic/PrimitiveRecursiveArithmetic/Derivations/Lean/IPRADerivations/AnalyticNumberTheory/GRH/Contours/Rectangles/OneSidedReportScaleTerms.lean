import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.OneSidedReportScale
import IPRADerivations.AnalyticNumberTheory.GRH.Certificates.Reports.LiteralPrimeProductReading
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.Taylor.QuarticTaylorBudgets
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.StandardEuclideanReading

/-!
# Executable terms for the report scales

The binary length and ceiling square root are computed by the existing
natural algorithms. The resulting terms read as the exact analytic report
parameters at every valuation.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OneSidedReportScaleTerms

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue)
open StandardGaussianFiniteFolds (eval_numeral)
open StandardArithmetic (eval_add eval_mul eval_monus eval_two eval_pw)
open StandardEuclideanReading (eval_eqb)
open LiteralPrimeProductReading (eval_isqrt)
open QuarticTaylorBudgets (strictBinaryLength read_strictBinaryLength)
open OneSidedReportScale (reportL reportH reportJ)

variable {n : ℕ}

/-- The report binary length at the input cutoff. -/
def reportLT (x : PTm n) : PTm n := strictBinaryLength (two * x)

/-- The floor root, raised by one exactly when the input is not a square. -/
def reportHT (y : PTm n) : PTm n :=
  let s := isqrt y
  s + monus one (eqb (s * s) y)

/-- The report contour height, evaluated using natural arithmetic. -/
def reportJT (q y : PTm n) : PTm n :=
  let H := reportHT y
  H + num 10 + pw (num 10) (num 6) * pw (q + num 20) two * pw (y + H + one) (num 3)

ipra_subst reportLT [QuarticTaylorBudgets.subst_strictBinaryLength]
ipra_subst reportHT [isqrt, subst_ap1, subst_eqb]
ipra_subst reportJT [subst_reportHT, pw, subst_ap2, LeanProofs.IPRA.PTm.subst_num]

theorem read_reportLT (x : PTm n) (e : Fin n → ℕ) :
    termValue (reportLT x) e = reportL (termValue x e) := by
  simp only [reportLT, reportL, read_strictBinaryLength, eval_mul, eval_two]

private theorem reportH_eq_root_adjustment (y : ℕ) :
    reportH y = y.sqrt + (1 - if y.sqrt * y.sqrt = y then 1 else 0) := by
  let s := y.sqrt
  change reportH y = s + (1 - if s * s = y then 1 else 0)
  by_cases h : s * s = y
  · have hs : (y : ℝ) = (s : ℝ) ^ 2 := by
      exact_mod_cast (show y = s ^ 2 by simpa only [pow_two] using h.symm)
    rw [reportH, hs, Real.sqrt_sq (Nat.cast_nonneg s), Nat.ceil_natCast, if_pos h]
    omega
  · have hlo : s * s < y := lt_of_le_of_ne (Nat.le_sqrt.1 (le_rfl : s ≤ y.sqrt)) h
    have hhi : y < (s + 1) * (s + 1) := Nat.sqrt_lt.1 (Nat.lt_succ_self y.sqrt)
    have hloR : (s : ℝ) ^ 2 < y := by
      exact_mod_cast (show s ^ 2 < y by simpa only [pow_two] using hlo)
    have hhiR : (y : ℝ) < ((s + 1 : ℕ) : ℝ) ^ 2 := by
      exact_mod_cast (show y < (s + 1) ^ 2 by simpa only [pow_two] using hhi)
    rw [if_neg h, Nat.sub_zero, reportH]
    exact Nat.le_antisymm
      (Nat.ceil_le.2 ((Real.sqrt_lt (Nat.cast_nonneg y) (Nat.cast_nonneg (s + 1))).2 hhiR).le)
      (Nat.lt_ceil.2 ((Real.lt_sqrt (Nat.cast_nonneg s)).2 hloR))

theorem read_reportHT (y : PTm n) (e : Fin n → ℕ) :
    termValue (reportHT y) e = reportH (termValue y e) := by
  simp only [reportHT, eval_add, eval_mul, eval_monus, eval_eqb, eval_isqrt,
    reportH_eq_root_adjustment]
  rfl

theorem read_reportJT (q y : PTm n) (e : Fin n → ℕ) :
    termValue (reportJT q y) e = reportJ (termValue q e) (termValue y e) := by
  simp only [reportJT, reportJ, eval_add, eval_mul, eval_pw, eval_numeral, eval_two, read_reportHT]
  rfl

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OneSidedReportScaleTerms
