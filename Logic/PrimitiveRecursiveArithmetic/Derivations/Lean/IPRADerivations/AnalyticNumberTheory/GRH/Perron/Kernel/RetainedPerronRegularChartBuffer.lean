import IPRADerivations.AnalyticNumberTheory.GRH.Perron.Closure.RetainedPerronTwoPoleAlgebra
import IPRADerivations.AnalyticNumberTheory.GRH.Perron.Closure.RetainedPerronRationalWinding
import IPRADerivations.Analysis.RationalArithmetic.Translations.GaussianRationalTranslation
import IPRADerivations.Analysis.Polynomials.Representation.GaussianRationalPolynomialDilation
import IPRADerivations.Analysis.Polynomials.Determinants.GaussianPolynomialDeterminantTerms

/-! Affine transport of the regular polynomial remaining after the two
physical Perron poles have been divided out. -/

set_option autoImplicit false
set_option maxHeartbeats 460000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPerronRegularChartBuffer

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalHorner (qmul evaluate)
open GaussianRationalMetric (qnegative qsub)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianRationalSyntheticDivision (qmul_congr canonicalCoefficients)
open GaussianReciprocalHorner (qadd_commutative)
open GaussianRationalTranslation (translated translated_length translation_evaluation evaluate_congr)
open GaussianRationalPolynomialDilation (dilated dilated_length dilated_canonical dilation_evaluation)
open GaussianRationalCoefficientScaling (scaled scaled_length evaluation_linearity)
open RetainedPerronTwoPoleAlgebra (regularBuffer regular_buffer_length)
open RetainedPerronRationalWinding (chartDilation chartDenominator chartPoleNumerator)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Positive intercept magnitude in z = K*w−shift. -/
def physicalShift (M : PTm n) (left : Bool) : PTm n := if left then two*succ M else M

/-- The literal inverse affine chart, in Gaussian rational arithmetic. -/
def physicalArgument (M w : PTm n) (left : Bool) : PTm n :=
  qsub (qmul (naturalPoint (chartDilation M left)) w) (naturalPoint (physicalShift M left))

/-- The chart numerator of the zero pole is the translated real origin. -/
theorem pole_zero_numerator (M S₀ : PTm n) (left : Bool) :
    Γ ⊢[PRAAx] chartPoleNumerator M S₀ left true ≐ S₀*physicalShift M left := by
  cases left
  · exact .eqRefl _
  · change Γ ⊢[PRAAx] S₀*((M+two)+M) ≐ S₀*(two*succ M)
    ipra_ring

/-- Polynomial for K*Q(K*w−shift), where Q is the twice-divided
regular part and K supplies the original oriented differential. -/
def chartRegularBuffer (C d M : PTm n) (left : Bool) : PTm n :=
  let K := naturalPoint (chartDilation M left)
  let A := qnegative (naturalPoint (physicalShift M left))
  scaled (dilated (translated (regularBuffer C d) (pred d) A) (pred d) K) K

theorem chart_regular_length (C d M : PTm n) (left : Bool) :
    Γ ⊢[PRAAx] length (chartRegularBuffer C d M left) ≐ succ (pred d) :=
  (scaled_length _ _).eqTrans (dilated_length _ _ _)

theorem chart_regular_canonical (C d M : PTm n) (left : Bool) :
    Γ ⊢[PRAAx] canonicalCoefficients (chartRegularBuffer C d M left) :=
  GaussianPolynomialDeterminantTerms.scaled_canonical _ _

/-- The chart buffer evaluates to the actual physical regular quotient
with the exact change of differential. -/
theorem chart_regular_at (C d M w : PTm n) (left : Bool) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] evaluate (chartRegularBuffer C d M left) w ≐
      qmul (naturalPoint (chartDilation M left)) (evaluate (regularBuffer C d) (physicalArgument M w left)) := by
  let K := naturalPoint (chartDilation M left)
  let A := qnegative (naturalPoint (physicalShift M left))
  let Q := regularBuffer C d
  let R := translated Q (pred d) A
  have len : Γ ⊢[PRAAx] length Q ≐ succ (pred d) :=
    (regular_buffer_length C d).eqTrans (Common.pos_of_one_le hd)
  have ev := (dilation_evaluation R (pred d) K w (translated_length _ _ _)).eqTrans
    ((translation_evaluation Q (pred d) A (qmul K w) len).eqTrans
      (evaluate_congr (.eqRefl _) (qadd_commutative A (qmul K w))))
  exact (evaluation_linearity _ _ _).eqTrans (qmul_congr (.eqRefl K) ev)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPerronRegularChartBuffer
