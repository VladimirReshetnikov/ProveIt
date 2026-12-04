import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Certificates.CountedDiskCircularPowerExpansion
import IPRADerivations.Analysis.Integration.RiemannSums.GaussianRationalRiemannRefinement

/-! # The center error from positive-degree circular moments -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskCircularMeanError

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr length)
open GaussianRationalHorner (evaluate hornerF horner_succ qzero qadd qmul ofGaussian positive_product)
open GaussianRationalSyntheticDivision (qone qadd_congr qmul_congr qmul_zero_right qsub_congr)
open GaussianRationalSyntheticCoefficientValues (qmul_recode_left)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalCoefficientScaling (qmul_add)
open GaussianRationalMetric (distanceBounded qsub)
open GaussianRationalReciprocal (power_zero bound_congr)
open GaussianRationalNaturalScale (naturalPoint natScale_as_product)
open GaussianReciprocalHorner (qmul_associative qmul_one_right qsub_add_cancel)
open GaussianTranslatedNonconstant (recode recode_canonical)
open GaussianBalancedRadiusSyntax (coefficient)
open GaussianRationalFiniteSum (sum)
open GaussianRationalRiemannRefinement (constantBody constant_entry constant_sum)
open GaussianUniformFiniteSumBound (summandsBounded uniform_sum_bound)
open CountedDiskBlaschkeCircularMean (circularMean)
open CountedDiskCircularPowerExpansion
  (momentBody momentSum moment_at weightedBody weightedData weighted_at mean_by_degree)
open ComplexLogarithmRemainder (oneCode)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Every circle observation contributes one to the zeroth moment. -/
theorem zeroth_sum (S m : PTm n) : Γ ⊢[PRAAx] momentSum S m zero ≐ naturalPoint m := by
  have read : Γ ⊢[PRAAx] momentSum S m zero ≐ sum constantBody m qone := by
    refine GaussianRationalFiniteSum.sum_congr_bounded momentBody constantBody m (pairT S zero) qone ?_
    refine .allI (.impI ?_)
    simp only [Syn.shift, subst_pairT, ConciseIPRA.PTm.subst_zero,
      GaussianRationalSyntheticDivision.subst_qone, constant_entry]
    exact (moment_at (Syn.shift S) (var 0) zero).eqTrans (power_zero _)
  exact read.eqTrans ((constant_sum qone m).eqTrans
    ((natScale_as_product _ _).eqTrans (qmul_one_right _
      (GaussianRationalHorner.ofGaussian_canonical _ _ (le_refl one)))))

private theorem read_center (C d : PTm n) (hlen : Γ ⊢[PRAAx] length C ≐ succ d) :
    Γ ⊢[PRAAx] evaluate C qzero ≐ recode (coefficient C d zero) := by
  have zeroSlot : Γ ⊢[PRAAx] entry C d ≐ coefficient C d zero :=
    entry_congr (.eqRefl _) (monus_zero d).eqSymm
  exact (congrAp3 hornerF hlen (.eqRefl _) (.eqRefl _)).eqTrans
    ((horner_succ C qzero d).eqTrans (qadd_congr (qmul_zero_right _) zeroSlot))

private theorem normalize_zeroth_row (C d S m : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] qmul (ofGaussian oneCode m) (inst2 weightedBody zero (weightedData C d S m)) ≐
      recode (coefficient C d zero) := by
  let a := coefficient C d zero
  let r := ofGaussian oneCode m
  let u := naturalPoint m
  have num : Γ ⊢[PRAAx] GaussianRationalNaturalScale.natScale m r ≐ qone :=
    GaussianRationalHorner.canonical_unique _ _ (ComplexLogarithmRemainder.scale m oneCode) m
      (GaussianRationalNaturalScale.natScale_canonical _ _) GaussianRationalSyntheticDivision.qone_canonical hm
      (GaussianRationalNaturalScale.natScale_represents _ _ _ _ hm
        (GaussianRationalHorner.ofGaussian_represents _ _ hm))
      (GaussianRationalReciprocal.qone_represents_scaled m)
  have reciprocal : Γ ⊢[PRAAx] qmul u r ≐ qone :=
    (natScale_as_product m r).eqSymm.eqTrans num
  have read : Γ ⊢[PRAAx] inst2 weightedBody zero (weightedData C d S m) ≐ qmul a u :=
    (weighted_at C d S m zero).eqTrans (qmul_congr (.eqRefl a) (zeroth_sum S m))
  have arrange : Γ ⊢[PRAAx] qmul r (qmul a u) ≐ qmul a (qmul u r) :=
    (qmul_commutative r (qmul a u)).eqTrans (qmul_associative a u r)
  exact (qmul_congr (.eqRefl r) read).eqTrans (arrange.eqTrans
    ((qmul_congr (.eqRefl a) reciprocal).eqTrans
      ((qmul_recode_left a qone).eqSymm.eqTrans (qmul_one_right _ (recode_canonical a)))))

def positiveDegreeSum (C d S m : PTm n) : PTm n :=
  sum (shiftBody weightedBody) d (weightedData C d S m)

def centerDefect (C d S m : PTm n) : PTm n :=
  qmul (ofGaussian oneCode m) (positiveDegreeSum C d S m)

/-- The degree-zero term is precisely the Horner value at zero.
Every higher-degree term remains in the actual rational mean error. -/
theorem mean_eq_center_add_defect (C d S m : PTm n)
    (hlen : Γ ⊢[PRAAx] length C ≐ succ d) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] circularMean C S m ≐ qadd (evaluate C qzero) (centerDefect C d S m) := by
  let data := weightedData C d S m
  let r := ofGaussian oneCode m
  have separate : Γ ⊢[PRAAx] sum weightedBody (succ d) data ≐
      qadd (inst2 weightedBody zero data) (positiveDegreeSum C d S m) :=
    GaussianRationalFiniteSum.sum_shift_first weightedBody d data
  exact (mean_by_degree C d S m hlen).eqTrans ((qmul_congr (.eqRefl r) separate).eqTrans
    ((qmul_add r _ _).eqTrans
      (qadd_congr ((normalize_zeroth_row C d S m hm).eqTrans (read_center C d hlen).eqSymm) (.eqRefl _))))

/-- A uniform bound on the literal positive-degree summands pays the
original center error with its exact degree and sample count. -/
theorem center_distance (C d S m E D : PTm n)
    (hlen : Γ ⊢[PRAAx] length C ≐ succ d) (hm : Γ ⊢[PRAAx] le one m) (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] summandsBounded (shiftBody weightedBody) d (weightedData C d S m) E D) :
    Γ ⊢[PRAAx] distanceBounded (evaluate C qzero) (circularMean C S m) (d*E) (m*D) := by
  let z := evaluate C qzero
  let err := centerDefect C d S m
  have total : Γ ⊢[PRAAx] GaussianRationalMetric.bounded err (d*E) (m*D) :=
    GaussianRationalDivisionByNatural.division_bound _ (d*E) D m hm hD
      (uniform_sum_bound _ d (weightedData C d S m) E D hD h)
  have read : Γ ⊢[PRAAx] qsub (circularMean C S m) z ≐ err :=
    (qsub_congr (mean_eq_center_add_defect C d S m hlen hm) (.eqRefl z)).eqTrans
      ((qsub_congr (GaussianReciprocalHorner.qadd_commutative z err) (.eqRefl z)).eqTrans
        (qsub_add_cancel err z (GaussianRationalHorner.qmul_canonical _ _)))
  have reverse : Γ ⊢[PRAAx] distanceBounded (circularMean C S m) z (d*E) (m*D) :=
    bound_congr read.eqSymm (.eqRefl (d*E)) (.eqRefl (m*D)) total
  exact GaussianRationalDistanceOrder.distance_symmetric (circularMean C S m) z (d*E) (m*D)
    (positive_product m D hm hD) reverse

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskCircularMeanError
