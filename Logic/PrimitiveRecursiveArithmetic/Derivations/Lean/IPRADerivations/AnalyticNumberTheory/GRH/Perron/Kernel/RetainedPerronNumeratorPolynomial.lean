import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Kernel.RetainedKernelNumeratorBuffer
import IPRADerivations.Analysis.Polynomials.Products.GaussianRationalPolynomialProduct

/-! A single Horner buffer for the common exponential numerator in the Perron contour. -/

set_option autoImplicit false
set_option maxHeartbeats 525000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPerronNumeratorPolynomial

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalCoefficientScaling (scaled scaled_length evaluation_linearity)
open GaussianRationalFiniteSum (sum_index_congr)
open GaussianRationalHorner (evaluate qmul qmul_canonical)
open GaussianRationalMetric (qnegative qnegative_canonical qsub)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianRationalPolynomialExponential (polynomial polynomial_evaluation polynomial_length scalarBody)
open GaussianRationalPolynomialProduct (product product_evaluation product_length)
open GaussianRationalRoundedPower (multiplication_difference)
open GaussianRationalSyntheticDivision (qmul_congr)
open QuarticTaylorCoefficientProgram (negativeLog)
open RawCharacterCommonTaylorRow (commonRow)
open RawCharacterNamedAnchorExponential (inversePower)
open RetainedKernelNumeratorBuffer (affine affine_at affine_length powerBuffer power_at power_length)
open RetainedKernelNumeratorPolynomial (polynomialPower)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def inverseAffine (j N : PTm n) : PTm n :=
  let L := negativeLog j N
  affine L (qnegative (qmul L (naturalPoint two)))

/-- Expand the inverse power at real abscissa two. The polynomial
variable is the original complex contour coordinate. -/
def inverseBuffer (j M N : PTm n) : PTm n :=
  scaled (polynomial (inverseAffine j N) one (pred M)) (inversePower two N)

theorem inverse_length (j M N : PTm n) (hM : Γ ⊢[PRAAx] le one M) :
    Γ ⊢[PRAAx] length (inverseBuffer j M N) ≐ M :=
  (scaled_length _ _).eqTrans ((polynomial_length _ _ _).eqTrans
    ((congrSucc (Common.mul_one_right (pred M))).eqTrans (Common.pos_of_one_le hM).eqSymm))

theorem inverse_at (j M N z : PTm n) (hM : Γ ⊢[PRAAx] le one M) :
    Γ ⊢[PRAAx] evaluate (inverseBuffer j M N) z ≐ commonRow j M N two (qsub z (naturalPoint two)) := by
  let L := negativeLog j N
  let A := inverseAffine j N
  have exactAffine : Γ ⊢[PRAAx] evaluate A z ≐ qmul L (qsub z (naturalPoint two)) :=
    (affine_at L (qnegative (qmul L (naturalPoint two))) z (qmul_canonical _ _) (qnegative_canonical _)).eqTrans
      (multiplication_difference L z (naturalPoint two))
  have P := (polynomial_evaluation (Γ := Γ) A one (pred M) z (affine_length _ _)).eqTrans
    (sum_index_congr scalarBody (Common.pos_of_one_le hM).eqSymm exactAffine)
  exact (evaluation_linearity (polynomial A one (pred M)) (inversePower two N) z).eqTrans
    (qmul_congr (.eqRefl _) P)

/-- Multiply the original cutoff-power buffer and the inverse Euler
power before applying the two-pole division in the original coordinate. -/
def numeratorBuffer (j M B N : PTm n) : PTm n :=
  product (powerBuffer j M B) (inverseBuffer j M N) (pred M) (pred M)

ipra_subst numeratorBuffer [inverseBuffer,inverseAffine,RetainedKernelNumeratorBuffer.powerBuffer,
  RetainedKernelNumeratorBuffer.affine,RawCharacterNamedAnchorExponential.inversePower,pw,one,two,PTm.subst_num]

theorem numerator_length (j M B N : PTm n) :
    Γ ⊢[PRAAx] length (numeratorBuffer j M B N) ≐ succ (pred M+pred M) :=
  product_length _ _ _ _

theorem numerator_at (j M B N z : PTm n) (hM : Γ ⊢[PRAAx] le one M) :
    Γ ⊢[PRAAx] evaluate (numeratorBuffer j M B N) z ≐
      qmul (polynomialPower j M B z) (commonRow j M N two (qsub z (naturalPoint two))) :=
  (product_evaluation _ _ _ _ z
    ((power_length j M B hM).eqTrans (Common.pos_of_one_le hM))
    ((inverse_length j M N hM).eqTrans (Common.pos_of_one_le hM))).eqTrans
    (qmul_congr (power_at j M B z hM) (inverse_at j M N z hM))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPerronNumeratorPolynomial
