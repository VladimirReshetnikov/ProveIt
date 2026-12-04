import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.Taylor.QuarticTaylorSplitError
import IPRADerivations.Analysis.Polynomials.Horner.GaussianRationalUnitDiskHornerNorm
import IPRADerivations.Analysis.Polynomials.RootFinding.Reconstruction.MonicReduction.GaussianRationalMonicCompanion

/-!
# Object-language value error of the actual tagged rational split

The computed coefficient L1 error pays for evaluation on a disk without an
additional degree factor. The successful degree-zero case is exact.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.GaussianTaylorSplitValueError

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.PhiLower (le_mul_mono)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalVariableHornerBudget (size size_zero size_succ denominator denominator_positive size_prefix)
open GaussianRationalHorner (evaluate positive_product)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianCoefficientL1 (coefficientNorm subCoefficients)
open GaussianEuclideanDistanceName (fraction fraction_represents)
open GaussianRationalL1 (qL1)
open GaussianPositiveRealArithmetic (numerator natural_representation)
open RationalSupMetric (denominatorOf)
open RationalArgmin (rationalLE)
open RationalArithmetic (multiply)
open GaussianTaylorSplitCore
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def sizeGrowth (C R k : PTm n) : Fm PTm n :=
  le (size C R k) (pw R k*size C one k)

ipra_subst sizeGrowth

private theorem size_growth_step (C R k : PTm n) (hR : Γ ⊢[PRAAx] le one R)
    (ih : Γ ⊢[PRAAx] sizeGrowth C R k) : Γ ⊢[PRAAx] sizeGrowth C R (succ k) := by
  let a := GaussianRationalVariableHornerBudget.coefficient C k
  have power := GaussianFactorBudget.power_positive R (succ k) hR
  have scaled : Γ ⊢[PRAAx] le a (pw R (succ k)*a) :=
    le_congr (one_mul a) (.eqRefl _) (le_mul_mono power (le_refl a))
  have first : Γ ⊢[PRAAx] le (R*size C R k) (pw R (succ k)*size C one k) :=
    le_congr (.eqRefl _) (by
      exact (by ipra_ring : Γ ⊢[PRAAx] R*(pw R k*size C one k) ≐ (pw R k*R)*size C one k).eqTrans
        (congrMul (pw_succ R k).eqSymm (.eqRefl _)))
      (le_mul_mono (le_refl R) ih)
  change Γ ⊢[PRAAx] le (size C R (succ k)) (pw R (succ k)*size C one (succ k))
  exact le_congr (size_succ C R k).eqSymm
    ((by ipra_ring : Γ ⊢[PRAAx] pw R (succ k)*size C one k+pw R (succ k)*a ≐
      pw R (succ k)*(size C one k+a)).eqTrans
        (congrMul (.eqRefl _) ((size_succ C one k).eqTrans (congrAdd (one_mul _) (.eqRefl _))).eqSymm))
    (Common.add_le_add first scaled)

private theorem size_growth (C R k : PTm n) (hR : Γ ⊢[PRAAx] le one R) :
    Γ ⊢[PRAAx] sizeGrowth C R k := by
  have all : Γ ⊢[PRAAx] .all (sizeGrowth (Syn.shift C) (Syn.shift R) (var 0)) := by
    ipra_qfind (le_QF _ _) [subst_sizeGrowth]
    · exact le_congr (size_zero C R).eqSymm
        ((congrMul (.eqRefl _) (size_zero C one)).eqTrans (mul_zero _)).eqSymm (le_refl _)
    · exact size_growth_step _ _ _ (Order.shift_one_le hR).wk Prf.hyp0
  simpa only [subst_sizeGrowth,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] using all.allE k

/-- Clear the L1 coefficient bound against the literal Horner size budget. -/
theorem size_l1_cleared (C L R A B : PTm n) (hL : Γ ⊢[PRAAx] length C ≐ L)
    (hR : Γ ⊢[PRAAx] le one R) (hB : Γ ⊢[PRAAx] le one B)
    (hC : Γ ⊢[PRAAx] rationalLE (coefficientNorm C) (fraction A B)) :
    Γ ⊢[PRAAx] le (size C R (length C)*B) ((pw R L*A)*denominator C) := by
  let k := length C
  have total := GaussianRationalMetric.comparison_to_cleared _ _ _ _ _ _
    (GaussianRationalUnitDiskHornerNorm.prefix_represents C k (le_refl _))
    (fraction_represents A B hB) hC
  have growth : Γ ⊢[PRAAx] le (size C R k) (pw R k*size C one k) := size_growth C R k hR
  have hmul : Γ ⊢[PRAAx] le (size C R k*B) (pw R k*(B*size C one k)) :=
    le_congr (mul_comm _ _) (by ipra_ring) (le_mul_mono (le_refl B) growth)
  have hpow : Γ ⊢[PRAAx] pw R k ≐ pw R L := by
    ipra_congr (pw (var 0) (var 1) : PTm 2) with [.eqRefl R,hL]
  exact le_trans hmul
      (le_congr (.eqRefl _)
        ((by ipra_ring : Γ ⊢[PRAAx] pw R k*(A*denominator C) ≐ (pw R k*A)*denominator C).eqTrans
          (congrMul (congrMul hpow (.eqRefl A)) (.eqRefl _)))
        (le_mul_mono (le_refl (pw R k)) total))

/-- The true coefficient sum controls the literal Gaussian Horner value on
any integer-radius disk. Only the usual coefficient-length power occurs. -/
theorem evaluation_l1_bound (C z L R A B : PTm n) (hL : Γ ⊢[PRAAx] length C ≐ L)
    (hR : Γ ⊢[PRAAx] le one R) (hB : Γ ⊢[PRAAx] le one B)
    (hC : Γ ⊢[PRAAx] rationalLE (coefficientNorm C) (fraction A B))
    (hz : Γ ⊢[PRAAx] bounded z R one) : Γ ⊢[PRAAx]
    bounded (evaluate C z) (pw R L*A) B :=
  GaussianCoefficientNameBounds.bounded_radius_mono _ _ _ _ _ (denominator_positive C) hB
    (size_l1_cleared C L R A B hL hR hB hC) (size_prefix C R z (length C) hz (le_refl _))

/-- Positive dyadic denominator multiplied by the literal denominator of
the computed leading-coefficient L1 norm. -/
def errorDenominator (S bound t : PTm n) : PTm n :=
  denominatorOf (qL1 (lead S bound))*pw two t

def errorNumerator (S bound R : PTm n) : PTm n :=
  pw R (succ (degree S bound))*numerator (qL1 (lead S bound))

theorem error_denominator_positive (S bound t : PTm n) :
    Γ ⊢[PRAAx] le one (errorDenominator S bound t) :=
  positive_product _ _ (RationalArgmin.denominator_positive _) (GaussianFactorBudget.power_positive _ _ (le_succ_self one))

/-- The whole split coefficient tolerance, with its exact cleared denominator. -/
theorem lead_budget_fraction (S bound t : PTm n) :
    Γ ⊢[PRAAx] multiply (qL1 (lead S bound)) (GaussianFactorBudget.eta one (pw two t)) ≐
      fraction (numerator (qL1 (lead S bound))) (errorDenominator S bound t) := by
  let a := qL1 (lead S bound)
  let D := errorDenominator S bound t
  let u := GaussianFactorBudget.eta (one : PTm n) (pw two t)
  have hd := error_denominator_positive (Γ := Γ) S bound t
  have rep := RationalRepresentations.represents_multiply (Γ := Γ) a u _ _ _ _
    (natural_representation a (GaussianRationalL1.qL1_nonnegative _))
    (GaussianFactorBudget.eta_represents one (pw two t) (GaussianFactorBudget.power_positive _ _ (le_succ_self one)))
  apply RationalFiniteSum.canonical_equal _ _ _ _ D D (RationalArithmetic.multiply_guard _ _)
    (RationalNormalForm.normalize_well_formed _ _ hd) rep
    (fraction_represents (numerator a) D hd) hd hd
  ipra_lc

/-- The certified factorization error of the actual returned polynomial
after trimming and unscaling, at any literal centered Gaussian query. -/
theorem buffer_error (S bound t z R : PTm n)
    (hlen : Γ ⊢[PRAAx] length S ≐ succ bound)
    (h : Γ ⊢[PRAAx] status S bound ≐ one)
    (hR : Γ ⊢[PRAAx] le one R) (hz : Γ ⊢[PRAAx] bounded z R one) :
    Γ ⊢[PRAAx] distanceBounded (evaluate S z) (evaluate (returnedPolynomial S bound t) z)
      (errorNumerator S bound R) (errorDenominator S bound t) := by
  let C := trim S bound
  let P := returnedPolynomial S bound t
  let d := degree S bound
  let Q := subCoefficients C P (succ d)
  have hden := error_denominator_positive (Γ := Γ) S bound t
  refine .orE (zero_or_succ d) ?_ ?_
  · have hd0 : ((d ≐ zero) :: Γ) ⊢[PRAAx] d ≐ zero := Prf.hyp0
    have he := constant_evaluation S bound t z hlen.wk h.wk hd0
    exact GaussianRationalDistanceOrder.distance_radius_mono _ _ _ _ _ _ hden.wk hden.wk
      (le_congr (zero_mul _).eqSymm (.eqRefl _) (zero_le _))
      (distance_congr (.eqRefl _) he.eqSymm (.eqRefl _) (.eqRefl _)
        (GaussianRationalPowerDifference.distance_refl_zero (evaluate S z) _ hden.wk))
  · let Δ := (d ≐ succ (pred d)) :: Γ
    have hd : Δ ⊢[PRAAx] le one d := le_congr (.eqRefl _) Prf.hyp0.eqSymm (zero_lt_succ _)
    have hsum : Δ ⊢[PRAAx] rationalLE (coefficientNorm Q)
        (fraction (numerator (qL1 (lead S bound))) (errorDenominator S bound t)) :=
      RationalArgmin.rationalLE_congr (.eqRefl _) (lead_budget_fraction S bound t)
        (QuarticTaylorSplitError.returned_coefficient_error_for S bound t h.wk hd)
    have hC : Δ ⊢[PRAAx] length C ≐ succ d := GaussianRationalPolynomialDegree.trimmed_length _ _
    have hP : Δ ⊢[PRAAx] length P ≐ succ d := (GaussianRationalCoefficientScaling.scaled_length _ _).eqTrans
      (returned_monic_length S bound t h.wk)
    have hb := evaluation_l1_bound Q z (succ d) R _ _
      (GaussianRationalMonicCompanion.sub_length C P (succ d)) hR.wk hden.wk hsum hz.wk
    have he := GaussianRationalMonicCompanion.difference_evaluation C P (succ d) z hC hP
    exact GaussianRationalReciprocal.bound_congr
      (he.eqTrans (GaussianRationalSyntheticDivision.qsub_congr
        (GaussianRationalPolynomialDegree.trimmed_evaluation S bound z hlen.wk) (.eqRefl _)))
      (.eqRefl _) (.eqRefl _) hb

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.GaussianTaylorSplitValueError
