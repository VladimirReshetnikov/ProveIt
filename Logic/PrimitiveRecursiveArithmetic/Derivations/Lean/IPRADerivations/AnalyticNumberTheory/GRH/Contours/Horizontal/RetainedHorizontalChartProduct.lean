import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.GaussianTaylorSplitCore
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalDiskCountFromFullProduct
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalWideChart
import IPRADerivations.Analysis.Names.Arithmetic.GaussianNameArithmetic
import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.FactorOperations.GaussianRationalProductReverse
import IPRADerivations.Analysis.RationalArithmetic.Norms.GaussianBounds.GaussianRationalInvertibleNorm
import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianPowers.GaussianRationalRoundedPower

/-! The actual returned split in the original signed horizontal chart. -/

set_option autoImplicit false
set_option maxHeartbeats 530000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalChartProduct

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianNameArithmetic (sum_difference_cancel_left)
open GaussianRationalCoefficientScaling (scaled_length)
open GaussianRationalFiniteProduct (qprod product_zero product_succ product_index_congr)
open GaussianRationalHorner (qadd qmul evaluate canonical)
open GaussianRationalLinearProduct (add_sub_right)
open GaussianRationalMetric (qsub qsub_canonical)
open GaussianRationalPowerAlgebra (qmul_commutative qmul_shuffle)
open GaussianRationalProductReverse (reversed reverseBody reverse_at reverse_product)
open GaussianRationalReciprocal (power power_zero power_succ)
open GaussianRationalReconstruction (factors factors_zero factors_succ)
open GaussianRationalSyntheticDivision
  (qone qone_canonical canonicalCoefficients subst_canonicalCoefficients canonical_coefficient_at qmul_congr qsub_congr)
open GaussianRationalTravelScaling (inverse inverse_radius)
open GaussianReciprocalHorner (qmul_one_right qmul_associative)
open RetainedHorizontalCostDiskMask (center)
open RetainedHorizontalDiskCountFromFullProduct (fullProductLaw)
open RetainedHorizontalDiskFactorPartition (factorBody factorData factor_body_at fullLinearProduct)
open RetainedHorizontalDiskSelectedRoots (normalizedRoot)
open RetainedHorizontalWideChart
  (diskRadius atPoint chart binAtPoint binChart bin_chart_value subst_binChart)
open GaussianTaylorSplitCore
  (status degree returnedRoots returnedLead returnedMonic returnedPolynomial
   returned_monic_length returned_product_evaluation returned_roots_canonical root_count)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

@[simp] private theorem subst_radius {m : ℕ} (s : Fin n → PTm m) :
    Syn.subst s (diskRadius : PTm n) = diskRadius := by
  simp [diskRadius, GaussianRationalTravelScaling.radius, GaussianDominantPairAlgebra.radiusPoint,
    GaussianDominantPairAlgebra.radiusNumerator]

ipra_subst atPoint [RetainedHorizontalCostDiskMask.subst_center, subst_radius]

/-- Each original factor is the chart radius times the normalized factor. -/
theorem affine_factor_at_center (c r z : PTm n)
    (hr : Γ ⊢[PRAAx] canonical r) :
    Γ ⊢[PRAAx] qsub (qadd c (qmul diskRadius z)) r ≐
      qmul diskRadius (qsub z (qmul (inverse (num 63) (num 32)) (qsub r c))) := by
  let u : PTm n := inverse (num 63) (num 32)
  have inv : Γ ⊢[PRAAx] qmul diskRadius u ≐ qone :=
    (qmul_commutative _ _).eqTrans
      (inverse_radius _ _ (Common.one_le_succ (num 62)) (Common.one_le_succ (num 31)))
  have scale := GaussianRationalInvertibleNorm.qmul_roundtrip diskRadius u
    (qsub r c) inv (qsub_canonical r c)
  exact (qsub_congr (.eqRefl _) (add_sub_right c r hr).eqSymm).eqTrans
    ((sum_difference_cancel_left c (qmul diskRadius z) (qsub r c)).eqTrans
      ((qsub_congr (.eqRefl _) scale.eqSymm).eqTrans
        (GaussianRationalRoundedPower.multiplication_difference _ _ _)))

/-- Each original factor is the chart radius times the normalized factor. -/
theorem affine_factor (J r z : PTm n) (top : Bool)
    (hr : Γ ⊢[PRAAx] canonical r) :
    Γ ⊢[PRAAx] qsub (atPoint J z top) r ≐ qmul diskRadius (qsub z (normalizedRoot J r top)) :=
  affine_factor_at_center (center J top) r z hr

private theorem factor_step (J R N z i : PTm n) (top : Bool)
    (hR : Γ ⊢[PRAAx] canonicalCoefficients R) (hN : Γ ⊢[PRAAx] length R ≐ N)
    (hi : Γ ⊢[PRAAx] lt i N)
    (ih : Γ ⊢[PRAAx] factors R N (atPoint J z top) i ≐
      qmul (power diskRadius i) (reversed (factorBody top) N (factorData J R z) i)) :
    Γ ⊢[PRAAx] factors R N (atPoint J z top) (succ i) ≐
      qmul (power diskRadius (succ i)) (reversed (factorBody top) N (factorData J R z) (succ i)) := by
  let j := monus N (succ i)
  let t := factorBody top
  let x := factorData J R z
  let a := reversed t N x i
  let b := inst2 (reverseBody t) i (pairT N x)
  have hindex := lt_congr (.eqRefl _) hN.eqSymm (Common.monus_succ_lt N i hi)
  have root := canonical_coefficient_at R j hR hindex
  have row : Γ ⊢[PRAAx] b ≐ qsub z (normalizedRoot J (entry R j) top) :=
    (reverse_at t N x i).eqTrans (factor_body_at J R z j top)
  have f := (affine_factor J (entry R j) z top root).eqTrans (qmul_congr (.eqRefl _) row.eqSymm)
  exact (factors_succ R N (atPoint J z top) i).eqTrans
    ((qmul_congr f ih).eqTrans
      ((qmul_shuffle diskRadius b (power diskRadius i) a).eqTrans
        (qmul_congr ((qmul_commutative _ _).eqTrans (power_succ _ _).eqSymm)
          ((qmul_commutative _ _).eqTrans (product_succ (reverseBody t) i (pairT N x)).eqSymm))))

/-- The exact reconstruction fold agrees with the normalized factors in
the original forward occurrence order, with one radius per occurrence. -/
theorem normalized_product (J R N z : PTm n) (top : Bool)
    (hR : Γ ⊢[PRAAx] canonicalCoefficients R) (hN : Γ ⊢[PRAAx] length R ≐ N) :
    Γ ⊢[PRAAx] GaussianRationalReconstruction.product R N (atPoint J z top) ≐
      qmul (power diskRadius N) (fullLinearProduct J R z top) := by
  let t := factorBody top
  let x := factorData J R z
  let s (v : PTm n) := Syn.shift v
  let i : PTm (n+1) := var 0
  let law := factors (s R) (s N) (atPoint (s J) (s z) top) i ≐
    qmul (power diskRadius i) (reversed (factorBody top) (s N) (factorData (s J) (s R) (s z)) i)
  have h : Γ ⊢[PRAAx] law.subst (Syn.inst N) := by
    refine qfIndUpTo N trivial ?_ ?_
    · have e := (factors_zero (Γ := Γ) R N (atPoint J z top)).eqTrans
        ((qmul_congr (power_zero diskRadius) (product_zero (reverseBody t) (pairT N x))).eqTrans
          (qmul_one_right qone qone_canonical)).eqSymm
      simpa [law,s,i,reversed,t,x] using e
    · simp [law,s,i]
      refine .impI ?_
      let Δ := lt i (s N) :: law :: Γ.map Fm.shift
      have cr : Δ ⊢[PRAAx] canonicalCoefficients (s R) := by
        simpa only [s,Fm.shift,Syn.shift,subst_canonicalCoefficients] using hR.shift.wk.wk
      have len : Δ ⊢[PRAAx] length (s R) ≐ s N := by
        simpa only [s,Fm.shift,Syn.shift,Fm.subst_eq,subst_length] using hN.shift.wk.wk
      exact factor_step (s J) (s R) (s N) (s z) i top cr len
        (Prf.hyp0 : Δ ⊢[PRAAx] lt i (s N)) (Prf.hyp1 : Δ ⊢[PRAAx] law)
  have start : Γ ⊢[PRAAx] GaussianRationalReconstruction.product R N (atPoint J z top) ≐
      qmul (power diskRadius N) (reversed t N x N) := by
    simpa [law,s,i,t,x,GaussianRationalReconstruction.product] using h
  exact start.eqTrans (qmul_congr (.eqRefl _)
    ((reverse_product t N x).eqTrans (product_index_congr t hN.eqSymm (.eqRefl x))))

/-- The literal leading coefficient on the normalized horizontal chart. -/
def chartLeading (S B T : PTm n) : PTm n :=
  qmul (returnedLead S B T) (power diskRadius (degree S B))

ipra_subst chartLeading [subst_radius, GaussianRationalReciprocal.subst_power,
  GaussianTaylorSplitCore.subst_returnedLead, GaussianTaylorSplitCore.subst_degree]

def splitChart (S B T J : PTm n) (top : Bool) : PTm n :=
  chart (returnedPolynomial S B T) (degree S B) J top

/-- The original returned split on a signed bin at the same report anchor. -/
def binSplitChart (S B T J j : PTm n) (top : Bool) : PTm n :=
  binChart (returnedPolynomial S B T) (degree S B) J j top

ipra_subst binSplitChart [subst_binChart, GaussianTaylorSplitCore.subst_returnedPolynomial,
  GaussianTaylorSplitCore.subst_degree]

/-- Evaluation of the exact returned split at any affine chart point. -/
theorem bin_split_chart_value (S B T J j z : PTm n) (top : Bool)
    (hs : Γ ⊢[PRAAx] status S B ≐ one) :
    Γ ⊢[PRAAx] evaluate (binSplitChart S B T J j top) z ≐
      evaluate (returnedPolynomial S B T) (binAtPoint J j z top) := by
  have hlen : Γ ⊢[PRAAx] length (returnedPolynomial S B T) ≐ succ (degree S B) :=
    (scaled_length (returnedMonic S B T) (returnedLead S B T)).eqTrans (returned_monic_length S B T hs)
  exact bin_chart_value _ _ J j z top hlen

theorem split_chart_value (S B T J z : PTm n) (top : Bool)
    (hs : Γ ⊢[PRAAx] status S B ≐ one) :
    Γ ⊢[PRAAx] evaluate (splitChart S B T J top) z ≐
      evaluate (returnedPolynomial S B T) (atPoint J z top) :=
  bin_split_chart_value S B T J J z top hs

theorem split_chart_product_at (S B T J z : PTm n) (top : Bool)
    (hs : Γ ⊢[PRAAx] status S B ≐ one) :
    Γ ⊢[PRAAx] evaluate (splitChart S B T J top) z ≐
      qmul (chartLeading S B T) (fullLinearProduct J (returnedRoots S B T) z top) := by
  have factors := normalized_product J (returnedRoots S B T) (degree S B) z top
    (returned_roots_canonical S B T hs) (root_count S B T hs)
  exact (split_chart_value S B T J z top hs).eqTrans ((returned_product_evaluation _ _ _ _ hs).eqTrans
    ((qmul_congr (.eqRefl _) factors).eqTrans (qmul_associative _ _ _).eqSymm))

theorem split_chart_product (S B T J : PTm n) (top : Bool)
    (hs : Γ ⊢[PRAAx] status S B ≐ one) :
    Γ ⊢[PRAAx] fullProductLaw (splitChart S B T J top) J (returnedRoots S B T) (chartLeading S B T) top := by
  refine .allI ?_
  let s (v : PTm n) := Syn.shift v
  have h : Γ.map Fm.shift ⊢[PRAAx] status (s S) (s B) ≐ one := by
    simpa [s,Fm.shift,Syn.shift] using hs.shift
  simpa [s,Syn.shift,splitChart,chartLeading,chart,subst_radius, RetainedHorizontalCostDiskMask.subst_center,
    GaussianRationalPolynomialDilation.subst_dilated, GaussianRationalTranslation.subst_translated] using
    split_chart_product_at (s S) (s B) (s T) (s J) (var 0) top h

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalChartProduct
