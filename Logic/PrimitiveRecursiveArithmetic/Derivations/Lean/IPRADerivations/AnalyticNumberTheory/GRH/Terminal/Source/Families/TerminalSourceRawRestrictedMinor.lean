import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Bordering.TerminalRectangularLeftInverse
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Families.TerminalSourceRawRestrictedRank
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Rows.TerminalRowCauchyBinet
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Bordering.TerminalMinorInertPrimeValuation
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.GaussianRationalNonzeroSummand

/-!
# A computed supported minor of the exact restricted source grid

The computed left inverse turns the rectangular Cauchy–Binet sum into one.
The first nonzero increasing summand therefore gives a retained maximal minor
of the original restricted grid, below the same row-word bound.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceRawRestrictedMinor

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qzero)
open GaussianRationalCurveFibers (gaussian_one_nonzero)
open GaussianRationalNonzeroSummand (firstNonzero first_nonzero_of_sum)
open GaussianRationalPivotRowBasis (pivotRows)
open GaussianRationalRankNullityCriterion (rank)
open GaussianRationalRightMapRank (rightMap right_map_shape)
open GaussianRationalRowElimination (shape)
open GaussianRationalRowIndependence (transpose)
open GaussianRationalSyntheticDivision (qone qmul_congr qmul_zero_right)
open GaussianScalarRectangularDeterminant (orderedData)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open TerminalMinorInertPrimeValuation (retainedMinor)
open TerminalRectangularLeftInverse (rectangularLeftInverse rectangular_left_inverse_det)
open TerminalRowCauchyBinet
  (groupedBody groupedSum grouped_body_kept grouped_body_skipped rectangular_cauchy_binet_all)
open TerminalRowIncreasing (increasingWordBit increasing_rows_bit_cases increasing_word_bit_reflection)
open TerminalRowMinorSupport (minorSupportBit minor_support_reflection)
open TerminalSourceFamilyTable (familyAt)
open TerminalSourceRawCoefficientTrace (rawCoefficientHorizon)
open TerminalSourceRawGridGram (rawSourceGrid)
open TerminalSourceRawRestrictedRank (raw_source_grid_restricted_rank)

set_option autoImplicit false
set_option maxHeartbeats 350000

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- First increasing minor product with nonzero value in the rectangular Cauchy–Binet sum. -/
def supportedMinorIndex (A R N : PTm n) : PTm n :=
  firstNonzero groupedBody (pw R N) (orderedData (rectangularLeftInverse A R N) A R N)

/-- On a full-column-rank matrix the bounded search yields an actual retained maximal minor. -/
theorem supported_minor_of_full_rank (A R N : PTm n) (hA : Γ ⊢[PRAAx] shape A R N)
    (hr : Γ ⊢[PRAAx] rank A R N ≐ N) :
    let j := supportedMinorIndex A R N
    Γ ⊢[PRAAx] lt j (pw R N) ⋏ (minorSupportBit A R N j ≐ one ⋏ neg (retainedMinor A R N j ≐ qzero)) := by
  intro j
  let C := rectangularLeftInverse A R N
  let x := orderedData C A R N
  have total : Γ ⊢[PRAAx] groupedSum C A R N ≐ qone :=
    (rectangular_cauchy_binet_all C A R N).eqSymm.eqTrans (rectangular_left_inverse_det A R N hA hr)
  have nonzero : Γ ⊢[PRAAx] neg (groupedSum C A R N ≐ qzero) := by
    refine .impI ?_
    exact Prf.impE gaussian_one_nonzero (total.wk.eqSymm.eqTrans Prf.hyp0)
  have found := first_nonzero_of_sum groupedBody (pw R N) x nonzero
  have offOrOn := increasing_rows_bit_cases (Γ := Γ) (TerminalRowMultiplicity.digitRows R N j) N
  have increasing : Γ ⊢[PRAAx] increasingWordBit R N j ≐ one := by
    refine .orE offOrOn ?_ Prf.hyp0
    exact .botE _ (.impE found.andE₂.wk (grouped_body_skipped C A R N j Prf.hyp0))
  have nonzeroMinor : Γ ⊢[PRAAx] neg (retainedMinor A R N j ≐ qzero) := by
    refine .impI ?_
    have term := grouped_body_kept C A R N j increasing
    exact .impE found.andE₂.wk
      (term.wk.eqTrans ((qmul_congr (.eqRefl _) Prf.hyp0).eqTrans (qmul_zero_right _)))
  have incRows := Prf.impE (increasing_word_bit_reflection R N j).andE₁ increasing
  exact found.andE₁.andI (((minor_support_reflection A R N j).iffMpr (incRows.andI nonzeroMinor)).andI nonzeroMinor)

/-- The same restricted source grid used in the ambient Gram bound supplies a supported minor. -/
theorem raw_source_grid_restricted_minor (D U S r c : PTm n) :
    let R := length (familyAt S (succ r) c)
    let V := succ (rawCoefficientHorizon D U S r c)
    let B := rawSourceGrid D U S r c
    let N := rank B R V
    let A := rightMap B (transpose (pivotRows B R V) N V) R V N
    let j := supportedMinorIndex A R N
    Γ ⊢[PRAAx] lt j (pw R N) ⋏ (minorSupportBit A R N j ≐ one ⋏ neg (retainedMinor A R N j ≐ qzero)) :=
  supported_minor_of_full_rank _ _ _ (right_map_shape _ _ _ _ _) (raw_source_grid_restricted_rank D U S r c)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceRawRestrictedMinor
