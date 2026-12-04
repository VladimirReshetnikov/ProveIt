import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalLogDerivativeSeries
import IPRADerivations.Analysis.Polynomials.Products.Convolution.GaussianRationalLowCoefficientConvolution

/-! Coefficients of the finite polynomial used in the horizontal derivative kernel. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalLogDerivativeCoefficients

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate
  (entry sequence sequence_decode sequence_length subst_sequence)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalHorner (evaluate hornerF qmul)
open GaussianRationalSyntheticDivision (qone qone_canonical qmul_congr subst_qone)
open GaussianReciprocalHorner (qmul_one_right)
open GaussianRationalMetric (qnormSq)
open GaussianRationalConjugation (point)
open GaussianEuclideanDistanceName (fraction)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianRationalReciprocal (power power_canonical subst_power)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalOrbitMoments (powerBody powerSum)
open GaussianRationalRiemannRefinement (constantBody constant_entry constant_sum)
open GaussianRationalNaturalScale (naturalPoint natScale_as_product)
open GaussianRationalPolynomialProduct (product product_evaluation product_length)
open GaussianRationalLowCoefficientConvolution (exponentCoefficient product_exponent term_at)
open GaussianRationalSumSegments (prefix_entries_congr)
open GaussianRationalPowerExpansion (terms terms_length terms_lookup power_expansion)
open RetainedHorizontalLogDerivativeSeries (argument partialKernel partial_kernel_series)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def geometricTable (d : PTm n) : PTm n := sequence constantBody (succ d) qone
ipra_subst geometricTable

def squareTable (d : PTm n) : PTm n := product (geometricTable d) (geometricTable d) d d
ipra_subst squareTable

theorem square_length (d : PTm n) : Γ ⊢[PRAAx] length (squareTable d) ≐ succ (d+d) :=
  product_length _ _ d d

private theorem geometric_entry (d i : PTm n) (hi : Γ ⊢[PRAAx] le i d) :
    Γ ⊢[PRAAx] entry (geometricTable d) i ≐ qone := by
  simpa only [geometricTable, constant_entry] using
    (sequence_decode (Γ := Γ) constantBody (N := succ d) (x := qone)
      (Order.lt_succ_of_le hi))

private theorem geometric_expansion (d z : PTm n) :
    Γ ⊢[PRAAx] evaluate (terms (geometricTable d) d z) qone ≐ powerSum z (succ d) := by
  let C := geometricTable d
  let P := terms C d z
  let Q := sequence powerBody (succ d) z
  have read := congrAp3 (Γ := Γ) hornerF (terms_length C d z) (.eqRefl P) (.eqRefl qone)
  refine read.eqTrans (prefix_entries_congr P Q (succ d) (succ d) (.allI (.impI ?_)) (le_refl _))
  let Δ := lt (var 0) (succ (Syn.shift d)) :: Γ.map Fm.shift
  let D := Syn.shift d
  let Z := Syn.shift z
  let i : PTm (n+1) := var 0
  have range : Δ ⊢[PRAAx] lt i (succ D) := Prf.hyp0
  have term : Δ ⊢[PRAAx] GaussianOffDominantTerms.term (geometricTable D) D Z i ≐ power Z i :=
    (qmul_congr (geometric_entry D (monus D i) (Common.monus_le_self D i)) (.eqRefl _)).eqTrans
      ((qmul_commutative qone (power Z i)).eqTrans (qmul_one_right _ (power_canonical Z i)))
  have rhs : Δ ⊢[PRAAx] entry (sequence powerBody (succ D) Z) i ≐ power Z i := by
    simpa only [powerBody, inst2, subst_power, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one] using
      (sequence_decode (Γ := Δ) powerBody (x := Z) range)
  simpa only [Δ, C, P, Q, D, Z, i, Syn.shift, GaussianRationalPowerExpansion.subst_terms,
    GaussianRationalReciprocal.subst_qone, subst_geometricTable, subst_sequence,
    ConciseIPRA.PTm.subst_succ] using
    ((terms_lookup (geometricTable D) D Z i (Order.le_of_lt_succ range)).eqTrans (term.eqTrans rhs.eqSymm))

theorem geometric_value (d z : PTm n) :
    Γ ⊢[PRAAx] evaluate (geometricTable d) z ≐ powerSum z (succ d) :=
  (power_expansion _ d z (sequence_length _ _ _)).eqTrans (geometric_expansion d z)

theorem square_value (d z : PTm n) :
    Γ ⊢[PRAAx] evaluate (squareTable d) z ≐ qmul (powerSum z (succ d)) (powerSum z (succ d)) :=
  (product_evaluation _ _ d d z (sequence_length _ _ _) (sequence_length _ _ _)).eqTrans
    (qmul_congr (geometric_value d z) (geometric_value d z))

theorem partial_kernel_table (ξ z d : PTm n)
    (hξ : Γ ⊢[PRAAx] qnormSq ξ ≐ fraction one one) :
    Γ ⊢[PRAAx] partialKernel ξ z (succ d) ≐
      qmul (qmul (radiusPoint two one) (point ξ)) (evaluate (squareTable d) (argument ξ z)) :=
  (partial_kernel_series ξ z (succ d) hξ).eqTrans
    (qmul_congr (.eqRefl _) (square_value d (argument ξ z)).eqSymm)

/-- Degrees through the cutoff have exactly (e+1) contributing
ordered pairs in the squared geometric series. -/
theorem square_low_coefficient (d e : PTm n) (he : Γ ⊢[PRAAx] le e d) :
    Γ ⊢[PRAAx] exponentCoefficient (squareTable d) (d+d) e ≐ naturalPoint (succ e) := by
  let C := geometricTable d
  have exactCount : Γ ⊢[PRAAx] GaussianRationalLowCoefficientConvolution.cauchySum C C d d e ≐
      GaussianRationalFiniteSum.sum constantBody (succ e) qone := by
    refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
    let Δ := lt (var 0) (Syn.shift (succ e)) :: Γ.map Fm.shift
    let D := Syn.shift d
    let E := Syn.shift e
    let i : PTm (n+1) := var 0
    have termValue : Δ ⊢[PRAAx] qmul (entry (geometricTable D) (monus D i))
        (entry (geometricTable D) (monus D (monus E i))) ≐ qone :=
      (qmul_congr (geometric_entry D _ (Common.monus_le_self _ _))
        (geometric_entry D _ (Common.monus_le_self _ _))).eqTrans (qmul_one_right _ qone_canonical)
    simpa only [Δ, C, D, E, i, Syn.shift, subst_geometricTable,
      GaussianRationalLowCoefficientConvolution.subst_data, subst_qone, constant_entry] using
      (term_at (Γ := Δ) (geometricTable D) (geometricTable D) D D E i).eqTrans termValue
  exact (product_exponent C C d d e he he).eqTrans
    (exactCount.eqTrans ((constant_sum qone (succ e)).eqTrans
      ((natScale_as_product (succ e) qone).eqTrans
        (qmul_one_right _ (GaussianRationalHorner.ofGaussian_canonical _ _ (le_refl one))))))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalLogDerivativeCoefficients
