import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Nonprincipal.Taylor.NonprincipalExponentTaylorDiskError
import IPRADerivations.AnalyticNumberTheory.GRH.Perron.Schedule.NonprincipalOneSidedPrimeBound

/-!
# The report bound from the literal nonprincipal exponent splitter

The ordinary contour theorem receives the actual scheduled rational
split. A supplied finite right-box grid is tested with the same
exponent table as the splitter.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.NonprincipalExponentPrimeBound

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open StandardGaussian (readGaussian)
open NonprincipalExponentCoefficient (TableMatches)
open NonprincipalExponentRightBox (GridCertified)
open NonprincipalExponentTaylorSplit (reportRoots leading)
open NonprincipalExponentTaylorDiskError (reportPolynomial_error)
open QuadraticTaylorRightContour (precision read_precision)
open OneSidedRightEdgeError (rightErrorStage)
open OneSidedReportScale (reportJ reportL reportH)
open scoped BigOperators

variable {n : ℕ}

set_option maxRecDepth 4096 in
/-- The exact exponent-table splitter gives the original prime-power
bound at either cutoff for the represented nonprincipal character. -/
theorem report_primePower_bound (C q h J L rightHeight D Y : PTm n)
    (e : Fin n → ℕ) (n₀ y : ℕ) [NeZero (termValue q e)]
    (χ : DirichletCharacter ℂ (termValue q e)) (hχ : χ ≠ 1)
    (hh : 0 < termValue h e) (hrows : TableMatches C q h e χ)
    (hn : 100 ≤ n₀) (hy : y = n₀ ∨ y = 2*n₀) (hq₀ : termValue q e ≤ n₀)
    (hJ : termValue J e = reportJ (termValue q e) y)
    (hL : termValue L e = reportL n₀) (hR : termValue rightHeight e = termValue J e+8)
    (hD : 0 < termValue D e) (hY : termValue Y e = y+reportH y)
    (hc : GridCertified C q h J L rightHeight D e) :
    ‖∑ r ∈ Finset.range (y+1), χ r*(ArithmeticFunction.vonMangoldt r : ℝ)‖ ≤
      6500*Real.sqrt y*(termValue L e : ℝ)^2 := by
  let k := precision q J D (rightErrorStage J Y)
  let R := reportRoots C q h J k
  let ids := Finset.range (termValue (length R) e)
  let α := fun i => readGaussian (entry R (num i)) e
  let lead := readGaussian (leading C q h J k) e
  have hk : 2 ≤ termValue k e := by
    dsimp only [k]
    rw [read_precision,QuarticSplitLogDerivative.comparisonPrecision]
    omega
  exact NonprincipalOneSidedPrimeBound.report_primePower_bound ids α lead C q h J L rightHeight D Y
    e n₀ y χ hχ hh hrows hn hy hq₀ hJ hL hR hD hY hc
    (fun _ hz => reportPolynomial_error C q h J k e χ hχ hh hrows hk hz)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.NonprincipalExponentPrimeBound
