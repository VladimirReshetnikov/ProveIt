import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedPrincipalCircleCap
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Left.RetainedLeftBinDiskFactorization

/-! The full product of the returned roots on each signed bin chart. -/

set_option autoImplicit false
set_option maxHeartbeats 530000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLeftBinChartProduct

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianRationalFiniteProduct (product_zero product_succ product_index_congr)
open GaussianRationalHorner (qmul evaluate)
open GaussianRationalMetric (qsub)
open GaussianRationalPowerAlgebra (qmul_commutative qmul_shuffle)
open GaussianRationalProductReverse (reversed reverseBody reverse_at reverse_product)
open GaussianRationalReciprocal (power power_zero power_succ)
open GaussianRationalReconstruction (factors factors_zero factors_succ)
open GaussianRationalSyntheticDivision
  (qone qone_canonical canonicalCoefficients subst_canonicalCoefficients canonical_coefficient_at qmul_congr)
open GaussianReciprocalHorner (qmul_one_right qmul_associative)
open GaussianTaylorSplitCore
  (status degree returnedRoots returnedPolynomial returned_product_evaluation returned_roots_canonical root_count)
open RetainedHorizontalChartProduct
  (chartLeading subst_chartLeading binSplitChart subst_binSplitChart bin_split_chart_value affine_factor_at_center)
open RetainedHorizontalWideChart (binCenter subst_binCenter binAtPoint subst_binAtPoint diskRadius)
open RetainedLeftBinDiskCount
  (factorBody factorData subst_factorData factor_body_at normalizedRoot fullLinearProduct binCount binaryMask selectedRadius)
open RetainedLeftBinDiskFactorization (fullProductLaw native_count_of_full_chart)
open CountedDiskPrincipalSplitChart (reportSplitStage)
open RetainedHorizontalPrincipalChart (principalBinChart bin_center_lower)
open RetainedHorizontalReportCharge (denominator upperNumerator)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem factor_step (J j R N z i : PTm n) (top : Bool)
    (hR : Γ ⊢[PRAAx] canonicalCoefficients R) (hN : Γ ⊢[PRAAx] length R ≐ N)
    (hi : Γ ⊢[PRAAx] lt i N)
    (ih : Γ ⊢[PRAAx] factors R N (binAtPoint J j z top) i ≐
      qmul (power diskRadius i) (reversed factorBody N (factorData R (binCenter J j top) z) i)) :
    Γ ⊢[PRAAx] factors R N (binAtPoint J j z top) (succ i) ≐
      qmul (power diskRadius (succ i)) (reversed factorBody N (factorData R (binCenter J j top) z) (succ i)) := by
  let c := binCenter J j top
  let x := factorData R c z
  let k := monus N (succ i)
  let a := reversed factorBody N x i
  let b := inst2 (reverseBody factorBody) i (pairT N x)
  have hindex := lt_congr (.eqRefl _) hN.eqSymm (Common.monus_succ_lt N i hi)
  have root := canonical_coefficient_at R k hR hindex
  have row : Γ ⊢[PRAAx] b ≐ qsub z (normalizedRoot c (entry R k)) :=
    (reverse_at factorBody N x i).eqTrans (factor_body_at R c z k)
  have f := (affine_factor_at_center c (entry R k) z root).eqTrans (qmul_congr (.eqRefl _) row.eqSymm)
  exact (factors_succ R N (binAtPoint J j z top) i).eqTrans
    ((qmul_congr f ih).eqTrans
      ((qmul_shuffle diskRadius b (power diskRadius i) a).eqTrans
        (qmul_congr ((qmul_commutative _ _).eqTrans (power_succ _ _).eqSymm)
          ((qmul_commutative _ _).eqTrans (product_succ (reverseBody factorBody) i (pairT N x)).eqSymm))))

/-- Each original returned factor contributes the same affine radius,
with the literal left-bin factors taken in their original order. -/
theorem normalized_product (J j R N z : PTm n) (top : Bool)
    (hR : Γ ⊢[PRAAx] canonicalCoefficients R) (hN : Γ ⊢[PRAAx] length R ≐ N) :
    Γ ⊢[PRAAx] GaussianRationalReconstruction.product R N (binAtPoint J j z top) ≐
      qmul (power diskRadius N) (fullLinearProduct R (binCenter J j top) z) := by
  let t := factorBody
  let x := factorData R (binCenter J j top) z
  let s (v : PTm n) := Syn.shift v
  let i : PTm (n+1) := var 0
  let law := factors (s R) (s N) (binAtPoint (s J) (s j) (s z) top) i ≐
    qmul (power diskRadius i)
      (reversed t (s N) (factorData (s R) (binCenter (s J) (s j) top) (s z)) i)
  have h : Γ ⊢[PRAAx] law.subst (Syn.inst N) := by
    refine qfIndUpTo N trivial ?_ ?_
    · have e := (factors_zero (Γ := Γ) R N (binAtPoint J j z top)).eqTrans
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
      exact factor_step (s J) (s j) (s R) (s N) (s z) i top cr len
        (Prf.hyp0 : Δ ⊢[PRAAx] lt i (s N)) (Prf.hyp1 : Δ ⊢[PRAAx] law)
  have start : Γ ⊢[PRAAx] GaussianRationalReconstruction.product R N (binAtPoint J j z top) ≐
      qmul (power diskRadius N) (reversed t N x N) := by
    simpa [law,s,i,t,x,GaussianRationalReconstruction.product] using h
  exact start.eqTrans (qmul_congr (.eqRefl _)
    ((reverse_product t N x).eqTrans (product_index_congr t hN.eqSymm (.eqRefl x))))

theorem bin_split_product_at (S B T J j z : PTm n) (top : Bool)
    (hs : Γ ⊢[PRAAx] status S B ≐ one) :
    Γ ⊢[PRAAx] evaluate (binSplitChart S B T J j top) z ≐
      qmul (chartLeading S B T) (fullLinearProduct (returnedRoots S B T) (binCenter J j top) z) := by
  have f := normalized_product J j (returnedRoots S B T) (degree S B) z top
    (returned_roots_canonical S B T hs) (root_count S B T hs)
  exact (bin_split_chart_value S B T J j z top hs).eqTrans ((returned_product_evaluation _ _ _ _ hs).eqTrans
    ((qmul_congr (.eqRefl _) f).eqTrans (qmul_associative _ _ _).eqSymm))

/-- The finite bin chart is exactly the full normalized returned split. -/
theorem bin_split_product (S B T J j : PTm n) (top : Bool)
    (hs : Γ ⊢[PRAAx] status S B ≐ one) :
    Γ ⊢[PRAAx] fullProductLaw (binSplitChart S B T J j top) (returnedRoots S B T)
      (binCenter J j top) (chartLeading S B T) := by
  refine .allI ?_
  let s (t : PTm n) := Syn.shift t
  have h : Γ.map Fm.shift ⊢[PRAAx] status (s S) (s B) ≐ one := by
    simpa [s,Fm.shift,Syn.shift] using hs.shift
  simpa only [s,Syn.shift,subst_binSplitChart,GaussianTaylorSplitCore.subst_returnedRoots,
    subst_binCenter,subst_chartLeading] using
    bin_split_product_at (s S) (s B) (s T) (s J) (s j) (var 0) top h

/-- A mask certified on the actual principal bin disk pays the native
count charge using the same returned root table and split stage. -/
theorem principal_native_count (mask : PTm 2) (q J j L p : PTm n) (top : Bool)
    (hj : Γ ⊢[PRAAx] le j J) (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (binary : Γ ⊢[PRAAx] binaryMask mask (PrincipalTaylorSplit.roots q J (reportSplitStage q J L)) p)
    (radius : Γ ⊢[PRAAx] selectedRadius mask (PrincipalTaylorSplit.roots q J (reportSplitStage q J L))
      p (binCenter J j top)) :
    Γ ⊢[PRAAx] le (denominator q j (num 16)*binCount mask (PrincipalTaylorSplit.roots q J (reportSplitStage q J L)) p)
      (num 45*upperNumerator q j (num 16)) := by
  let k := reportSplitStage q J L
  let S := PrincipalTaylorSplit.source q J (succ k)
  let B := QuadraticTaylorSplit.horizon q J (succ k)
  let T := QuadraticTaylorSplit.splitStage q J k
  let R := PrincipalTaylorSplit.roots q J k
  let P := principalBinChart q J j k top
  have hs : Γ ⊢[PRAAx] status S B ≐ one :=
    (GaussianTaylorSplitCore.returned_status S B T).eqSymm.eqTrans
      (CountedDiskPrincipalSplitCenter.report_split_success q J L hq hL)
  exact native_count_of_full_chart mask q j R p (binCenter J j top) P (chartLeading S B T)
    hq binary radius (bin_split_product S B T J j top hs)
    (RetainedPrincipalCircleCap.actual_bin_circle_cap q J j L top hj hq hL)
    (bin_center_lower q J j L top hj hq hL)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLeftBinChartProduct
