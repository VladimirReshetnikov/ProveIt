import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalDiskOutsidePolynomial
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalComputedReflectedCenter

/-! # Use the full normalized product to pay the computed disk count -/

set_option autoImplicit false
set_option maxHeartbeats 530000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalDiskCountFromFullProduct

open_ipra
open LeanProofs.IPRA.Analysis
open CountedDiskBlaschkeFactorization (linearProduct)
open CountedDiskCauchyUnitCircle (unitCircleCap)
open GaussianRationalHorner (qmul qzero evaluate canonical subst_evaluate subst_qmul)
open GaussianRationalMetric (qnormSq)
open GaussianRationalLowerBounds (lower)
open GaussianEuclideanDistanceName (fraction)
open RetainedHorizontalCostFold (diskCount)
open RetainedHorizontalDiskSelectedRoots (selectedRoots)
open RetainedHorizontalDiskFactorPartition (fullLinearProduct subst_fullLinearProduct)
open RetainedHorizontalDiskOutsidePolynomial
  (outsidePolynomial subst_outsidePolynomial omittedCount outside_length selected_factorization_of_full_product)
open RetainedHorizontalReflectedCenter (sourceFactorization)
open RetainedHorizontalComputedReflectedCenter (computed_count_power_of_circle)
open RetainedHorizontalReportCharge (chargeArgument)
open RetainedRadiusMark (radiusMark)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The normalized source polynomial has its full returned factorization. -/
def fullProductLaw (P J R lead : PTm n) (top : Bool) : Fm PTm n :=
  .all (evaluate (Syn.shift P) (var 0) ≐
    qmul (Syn.shift lead) (fullLinearProduct (Syn.shift J) (Syn.shift R) (var 0) top))

theorem full_product_at (P J R lead z : PTm n) (top : Bool)
    (h : Γ ⊢[PRAAx] fullProductLaw P J R lead top) :
    Γ ⊢[PRAAx] evaluate P z ≐ qmul lead (fullLinearProduct J R z top) := by
  simpa only [fullProductLaw,Fm.subst_eq,subst_evaluate,subst_qmul,subst_fullLinearProduct,
    Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] using h.allE z

theorem selected_factorization_on_circle (P J R a lead : PTm n) (top : Bool)
    (h : Γ ⊢[PRAAx] fullProductLaw P J R lead top) :
    Γ ⊢[PRAAx] sourceFactorization P (outsidePolynomial J R a lead top) (selectedRoots J R a top) (diskCount J R a top) := by
  refine .allI (.impI ?_)
  let s (t : PTm n) := Syn.shift t
  let z : PTm (n+1) := var 0
  let Δ := (canonical z ⋏ qnormSq z ≐ fraction one one) :: Γ.map Fm.shift
  have e := selected_factorization_of_full_product (Γ := Δ) (s J) (s R) (s a) (s lead) (evaluate (s P) z) z top
    h.allOpen.wk
  simpa only [Δ,z,s,Syn.shift,subst_outsidePolynomial,RetainedHorizontalDiskSelectedRoots.subst_selectedRoots,
    RetainedHorizontalCostFold.subst_diskCount] using e

/-- For the original computed radius, the full source product, exact
outer-circle cap and source center lower bound imply the finite count
power comparison. The complementary polynomial is computed internally. -/
theorem computed_count_power_of_full_product (q J R P lead : PTm n) (top : Bool)
    (h : Γ ⊢[PRAAx] fullProductLaw P J R lead top)
    (hcap : Γ ⊢[PRAAx] unitCircleCap P (num 200*q*(J+num 8)*(J+num 8)))
    (hlo : Γ ⊢[PRAAx] lower (evaluate P qzero) one (num 8)) :
    let N := diskCount J R (radiusMark J R top) top
    Γ ⊢[PRAAx] le (pw (num 45) N) (chargeArgument q J*pw (num 44) N) := by
  intro N
  let a := radiusMark J R top
  let C := outsidePolynomial J R a lead top
  let d := omittedCount J R a top
  have hz := selected_factorization_of_full_product J R a lead (evaluate P qzero) qzero top
    (full_product_at P J R lead qzero top h)
  exact computed_count_power_of_circle q J R P C d top (outside_length J R a lead top)
    (selected_factorization_on_circle P J R a lead top h) hz hcap hlo

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalDiskCountFromFullProduct
