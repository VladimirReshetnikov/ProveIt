import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Kernel.RetainedKernelNumeratorPolynomial
import IPRADerivations.Analysis.Polynomials.Interpolation.GaussianRationalGridCoefficientEquality
import IPRADerivations.Analysis.Integration.Moments.GaussianMomentReflection

/-! # Exact coefficient buffer of the common smoothing numerator polynomial -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedKernelNumeratorBuffer

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalHorner (qadd qmul qzero canonical evaluate qmul_canonical)
open GaussianRationalMetric (qsub qnegative qnegative_canonical)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr qzero_canonical)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalReconstruction (qsub_zero_right)
open GaussianReciprocalHorner (qmul_associative)
open GaussianRationalNaturalScale (naturalPoint natScale_as_product)
open GaussianRationalMonicReduction (singleton singleton_length singleton_evaluation)
open GaussianTranslatedNonconstant (recode_eq)
open GaussianRationalPolynomialBuffers (appendZero leftPad added append_length pad_length added_length
  append_evaluation pad_evaluation added_evaluation)
open GaussianRationalPolynomialExponential (polynomial polynomial_length polynomial_evaluation scalarBody scalarSum)
open GaussianRationalCoefficientScaling (scaled scaled_length evaluation_linearity)
open GaussianRationalGridCoefficientEquality (difference difference_length difference_evaluation)
open GaussianRationalFiniteSum (sum_index_congr)
open GaussianMomentReflection (negative_right_product)
open RawCharacterNamedAnchorExponential (inversePower)
open RawCharacterCommonTaylorRow (commonRow)
open QuarticTaylorCoefficientProgram (negativeLog)
open RetainedKernelNumeratorPolynomial (polynomialPower polynomialNumerator)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The descending-degree buffer of the specified affine polynomial. -/
def affine (b a : PTm n) : PTm n :=
  added (appendZero (singleton b)) (leftPad (singleton a) one) two

theorem affine_length (b a : PTm n) : Γ ⊢[PRAAx] length (affine b a) ≐ two :=
  added_length _ _ _

theorem affine_at (b a z : PTm n) (hb : Γ ⊢[PRAAx] canonical b) (ha : Γ ⊢[PRAAx] canonical a) :
    Γ ⊢[PRAAx] evaluate (affine b a) z ≐ qadd (qmul b z) a := by
  let A := appendZero (singleton b)
  let B := leftPad (singleton a) one
  have hA : Γ ⊢[PRAAx] length A ≐ two :=
    (append_length _).eqTrans (congrSucc (singleton_length b))
  have hB : Γ ⊢[PRAAx] length B ≐ two :=
    (pad_length _ _).eqTrans ((congrAdd (.eqRefl one) (singleton_length a)).eqTrans (by ipra_ring))
  have E (t : PTm n) (ht : Γ ⊢[PRAAx] canonical t) : Γ ⊢[PRAAx] evaluate (singleton t) z ≐ t :=
    (singleton_evaluation t z).eqTrans (recode_eq t ht)
  exact (added_evaluation A B two z hA hB).eqTrans
    (qadd_congr ((append_evaluation (singleton b) z).eqTrans (qmul_congr (E b hb) (.eqRefl _)))
      ((pad_evaluation (singleton a) one z).eqTrans (E a ha)))

private theorem negative_congr {z w : PTm n} (he : Γ ⊢[PRAAx] z ≐ w) :
    Γ ⊢[PRAAx] qnegative z ≐ qnegative w := by
  ipra_congr (qnegative (var 0) : PTm 1) with [he]

theorem negative_move (a b : PTm n) : Γ ⊢[PRAAx] qmul (qnegative a) b ≐ qmul a (qnegative b) :=
  (qmul_commutative _ _).eqTrans ((negative_right_product b a).eqTrans
    ((negative_congr (qmul_commutative b a)).eqTrans (negative_right_product a b).eqSymm))

def powerBuffer (j M N : PTm n) : PTm n :=
  let A := affine (qnegative (negativeLog j N)) qzero
  let P := polynomial A one (pred M)
  scaled P (qmul (naturalPoint (pw N (num 3))) (inversePower two N))

theorem power_length (j M N : PTm n) (hM : Γ ⊢[PRAAx] le one M) :
    Γ ⊢[PRAAx] length (powerBuffer j M N) ≐ M :=
  (scaled_length _ _).eqTrans ((polynomial_length _ _ _).eqTrans
    ((congrSucc (Common.mul_one_right (pred M))).eqTrans (Common.pos_of_one_le hM).eqSymm))

theorem power_at (j M N z : PTm n) (hM : Γ ⊢[PRAAx] le one M) :
    Γ ⊢[PRAAx] evaluate (powerBuffer j M N) z ≐ polynomialPower j M N z := by
  let U := negativeLog j N
  let A := affine (qnegative U) qzero
  let P := polynomial A one (pred M)
  let t := naturalPoint (pw N (num 3))
  let s := inversePower two N
  let v := qmul U (qnegative z)
  let sum := GaussianRationalExponentialTail.scalarPrefix v M
  have l : Γ ⊢[PRAAx] length A ≐ succ one := affine_length _ _
  have aff : Γ ⊢[PRAAx] evaluate A z ≐ v :=
    (affine_at (qnegative U) qzero z (qnegative_canonical U) qzero_canonical).eqTrans
      ((GaussianRationalLinearProduct.qadd_zero_right _ (qmul_canonical _ _)).eqTrans (negative_move U z))
  have E : Γ ⊢[PRAAx] evaluate P z ≐ sum :=
    (polynomial_evaluation A one (pred M) z l).eqTrans
      (sum_index_congr scalarBody (Common.pos_of_one_le hM).eqSymm aff)
  exact (evaluation_linearity P (qmul t s) z).eqTrans
    ((qmul_congr (.eqRefl _) E).eqTrans
      ((qmul_associative t s sum).eqTrans (natScale_as_product (pw N (num 3)) (commonRow j M N two (qnegative z))).eqSymm))

/-- Both power buffers use the shared degree, so ordinary coefficientwise
subtraction gives the literal polynomial numerator. -/
def buffer (j M y h : PTm n) : PTm n :=
  difference (powerBuffer j M (y+h)) (powerBuffer j M y) (pred M)

theorem buffer_length (j M y h : PTm n) : Γ ⊢[PRAAx] length (buffer j M y h) ≐ succ (pred M) :=
  difference_length _ _ _

theorem buffer_at (j M y h z : PTm n) (hM : Γ ⊢[PRAAx] le one M) :
    Γ ⊢[PRAAx] evaluate (buffer j M y h) z ≐ polynomialNumerator j M y h z :=
  (difference_evaluation _ _ _ z ((power_length j M (y+h) hM).eqTrans (Common.pos_of_one_le hM))
    ((power_length j M y hM).eqTrans (Common.pos_of_one_le hM))).eqTrans
      (GaussianRationalSyntheticDivision.qsub_congr (power_at j M (y+h) z hM) (power_at j M y z hM))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedKernelNumeratorBuffer
