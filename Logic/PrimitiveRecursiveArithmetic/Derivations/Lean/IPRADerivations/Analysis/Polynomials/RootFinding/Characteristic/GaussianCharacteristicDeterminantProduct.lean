import IPRADerivations.Analysis.Polynomials.RootFinding.Characteristic.GaussianCharacteristicRootSupport
import IPRADerivations.Analysis.LinearAlgebra.Determinants.GaussianDeterminantSignTransport
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.SlackRemoval.GaussianRationalSlackRemoval

/-!
# The computed determinant as a product of characteristic roots

The actual reconstruction at zero is the product of the negatives of
the stored approximate roots of the negative matrix. A single
coefficient error controls its discrepancy from the literal determinant.
-/

namespace LeanProofs.IPRA.Analysis.GaussianCharacteristicDeterminantProduct

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalHorner (evaluate hornerF horner_succ positive_product qzero)
open GaussianRationalSyntheticDivision (qmul_zero_left qmul_zero_right qadd_congr qzero_add)
open GaussianRationalMetric (bounded distanceBounded qnegative qnegative_canonical)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono norm_from_distance_same)
open GaussianTranslatedNonconstant (recode recode_canonical recode_eq)
open GaussianRationalValueEquality (equal_values_of_recode_equal)
open GaussianScalarDeterminant (scalarDet subst_scalarDet scalarCellsEqual scalarRowEqual scalar_det_congr)
open GaussianRationalCharacteristicPolynomial (shiftedTable shifted_lookup subst_shiftedTable)
open GaussianCharacteristicRootSupport (stage_entry_binding actualPolynomial sourcePrecision)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- A constant matrix name whose entries are the negatives of the actual
source entries. The original matrix is the data of the name. -/
def entryF : PR 4 := PTm.toPR (qnegative (cell (var 3) (var 0) (var 1)) : PTm 4)

private theorem sample_cell (A m s r j : PTm n)
    (hr : Γ ⊢[PRAAx] lt r m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (GaussianMatrixNames.sample entryF m s A) r j ≐ qnegative (cell A r j) := by
  have compute : Γ ⊢[PRAAx] GaussianMatrixNames.entry entryF r j s A ≐ qnegative (cell A r j) := by
    simpa [entryF,GaussianMatrixNames.entry] using
      toPR_eq (Γ := Γ) (qnegative (cell (var 3) (var 0) (var 1)) : PTm 4) ![r,j,s,A]
  exact (GaussianMatrixNames.sample_lookup _ _ _ _ _ _ hr hj).eqTrans compute

private theorem double_negative_cells (A m s : PTm n) : Γ ⊢[PRAAx] scalarCellsEqual
    (shiftedTable (GaussianMatrixNames.sample entryF m s A) m qzero) A m := by
  unfold scalarCellsEqual scalarRowEqual
  refine .allI (.impI (.allI (.impI ?_)))
  let A₂ := Syn.shift (Syn.shift A)
  let m₂ := Syn.shift (Syn.shift m)
  let s₂ := Syn.shift (Syn.shift s)
  let Δ := lt (var 0) (Syn.shift m) :: Γ.map Fm.shift
  let E := lt (var 0) m₂ :: Δ.map Fm.shift
  let C := GaussianMatrixNames.sample entryF m₂ s₂ A₂
  have ri : Δ ⊢[PRAAx] lt (var 0) (Syn.shift m) := Prf.hyp0
  have rr : E ⊢[PRAAx] lt (var 1) m₂ := by
    simpa only [E,m₂,Syn.shift,subst_lt,Syn.subst_var,Fin.succ_zero_eq_one] using (Order.shift_lt ri).wk
  have compute : E ⊢[PRAAx] cell (shiftedTable C m₂ qzero) (var 1) (var 0) ≐ qnegative (qnegative (cell A₂ (var 1) (var 0))) := by
    have negative := sample_cell (Γ := E) A₂ m₂ s₂ (var 1) (var 0) rr Prf.hyp0
    have neg : E ⊢[PRAAx] qnegative (cell C (var 1) (var 0)) ≐ qnegative (qnegative (cell A₂ (var 1) (var 0))) := by
      ipra_congr (qnegative (var 0) : PTm 1) with [negative]
    exact (shifted_lookup (Γ := E) C m₂ qzero (var 1) (var 0) rr Prf.hyp0).eqTrans
      ((qadd_congr (qmul_zero_left _) (.eqRefl _)).eqTrans ((qzero_add _ (qnegative_canonical _)).eqTrans neg))
  let q := cell A₂ (var 1) (var 0)
  have e := compute.eqTrans (GaussianDeterminantSignTransport.negative_involution_recode q)
  simpa only [E,Δ,C,A₂,m₂,s₂,q,Syn.shift,subst_cell,subst_shiftedTable,GaussianMatrixNames.subst_sample,
    GaussianRationalHorner.subst_qzero,Syn.subst_var,Fin.succ_zero_eq_one] using
    equal_values_of_recode_equal _ _ ((GaussianTranslatedNonconstant.recode_congr e).eqTrans
      (recode_eq _ (recode_canonical q)))

private theorem evaluate_zero (P m : PTm n) (h : Γ ⊢[PRAAx] length P ≐ succ m) :
    Γ ⊢[PRAAx] evaluate P qzero ≐ recode (entry P m) :=
  (congrAp3 hornerF h (.eqRefl P) (.eqRefl qzero)).eqTrans
    ((horner_succ P qzero m).eqTrans (qadd_congr (qmul_zero_right _) (.eqRefl _)))

/-- The constant coefficient of the negative matrix’s computed
characteristic polynomial reads the original determinant. -/
theorem characteristic_constant (A m s : PTm n) : Γ ⊢[PRAAx]
    entry (GaussianRationalCharacteristicPolynomial.run (GaussianMatrixNames.sample entryF m s A) m) m ≐ scalarDet A m := by
  let C := GaussianMatrixNames.sample entryF m s A
  let P := GaussianRationalCharacteristicPolynomial.run C m
  have len : Γ ⊢[PRAAx] length P ≐ succ m := GaussianRationalCharacteristicPolynomial.returned_length C m
  have canonical := GaussianRationalSyntheticDivision.canonical_coefficient_at (Γ := Γ) P m
    (GaussianRationalCharacteristicPolynomial.returned_canonical C m) (lt_congr (.eqRefl _) len.eqSymm (le_refl _))
  exact (recode_eq _ canonical).eqSymm.eqTrans ((evaluate_zero P m len).eqSymm.eqTrans
    ((GaussianRationalCharacteristicPolynomial.returned_evaluation C m qzero).eqTrans
      (scalar_det_congr _ _ _ (double_negative_cells A m s))))

/-- The actual product of the negated characteristic root samples. -/
def rootProduct (A m t : PTm n) : PTm n :=
  GaussianRationalReconstruction.product (GaussianCharacteristicRootSupport.roots entryF m t A) m qzero

def tolerance (A m t : PTm n) : PTm n :=
  GaussianRootSchedule.toleranceDenominator m (GaussianCharacteristicRootSupport.radius entryF m A) t

ipra_subst rootProduct
ipra_subst tolerance

theorem determinant_product (A m t : PTm n) (hm : Γ ⊢[PRAAx] le one m) : Γ ⊢[PRAAx]
    distanceBounded (scalarDet A m) (rootProduct A m t) one (tolerance A m t) := by
  let a := GaussianCharacteristicNames.coefficientF entryF
  let x := GaussianCharacteristicRootSupport.data m A
  let C := GaussianMonicRootSupport.polynomial a m t x
  let P := GaussianMonicRootSupport.product a m t x
  let T := GaussianRootSchedule.toleranceDenominator m (GaussianCoefficientNameBounds.R a m x) t
  have left : Γ ⊢[PRAAx] entry C m ≐ scalarDet A m := by
    simpa only [C,GaussianCharacteristicRootSupport.polynomial,a,x] using
      (stage_entry_binding (Γ := Γ) entryF m t A m (le_refl m)).eqTrans
        (characteristic_constant A m (sourcePrecision entryF m t A))
  have len : Γ ⊢[PRAAx] length P ≐ succ m := GaussianMonicRootSupport.product_length a m t x
  let S := GaussianMonicRootSupport.roots a m t x
  have guard : Γ ⊢[PRAAx] GaussianRationalSyntheticDivision.canonicalCoefficients P := by
    simpa only [P,S,GaussianMonicRootSupport.product,GaussianMonicRootSupport.roots,
      GaussianRootRadius.product,GaussianRootRadius.roots,GaussianRootSamples.productPolynomial,
      GaussianRootSamples.rootList,GaussianApproximateFactorization.productPolynomial] using
      (GaussianRationalReconstruction.reconstruct_canonical (Γ := Γ) S m m)
  have last := GaussianRationalSyntheticDivision.canonical_coefficient_at P m guard
    (lt_congr (.eqRefl _) len.eqSymm (le_refl _))
  have right : Γ ⊢[PRAAx] entry P m ≐ GaussianRationalReconstruction.product S m qzero :=
    (recode_eq _ last).eqSymm.eqTrans
      ((evaluate_zero P m len).eqSymm.eqTrans (GaussianMonicRootSupport.product_evaluation a m t x qzero))
  have error : Γ ⊢[PRAAx] distanceBounded (entry C m) (entry P m) one T :=
    GaussianMonicRootSupport.coefficient_error a m t x m hm (le_refl _)
  have out := distance_congr left right (.eqRefl one) (.eqRefl T) error
  simpa only [rootProduct,tolerance,GaussianCharacteristicRootSupport.roots,GaussianCharacteristicRootSupport.radius,
    a,x,S,T] using out

/-- Each computed product is within the proposed bound up to a
prescribed dyadic allowance. -/
def rootProductBounds (A m U V K : PTm n) : Fm PTm n := .all
  (GaussianRationalSlackRemoval.slack (rootProduct (Syn.shift A) (Syn.shift m) (var 0))
    (Syn.shift U) (Syn.shift V) (Syn.shift K) (var 0))

ipra_subst rootProductBounds [Syn.subst_shift, Syn.shift_subst]

private theorem root_product_bound_at (A m U V K t : PTm n) (h : Γ ⊢[PRAAx] rootProductBounds A m U V K) :
    Γ ⊢[PRAAx] GaussianRationalSlackRemoval.slack (rootProduct A m t) U V K t := by
  simpa only [rootProductBounds,GaussianRationalSlackRemoval.subst_slack,subst_rootProduct,
    Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] using h.allE t

private theorem determinant_with_slack (A m U V K t : PTm n) (hm : Γ ⊢[PRAAx] le one m) (hv : Γ ⊢[PRAAx] le one V)
    (hb : Γ ⊢[PRAAx] GaussianRationalSlackRemoval.slack (rootProduct A m t) U V K t) : Γ ⊢[PRAAx]
    GaussianRationalSlackRemoval.slack (scalarDet A m) U V (succ K) t := by
  let X := scalarDet A m
  let P := rootProduct A m t
  let T := tolerance A m t
  let D := pw two t
  have dt : Γ ⊢[PRAAx] le D T :=
    GaussianFactorBudget.power_monotone_length _ _ _ (le_succ_self one)
      (GaussianRootSchedule.precision_ge_index _ _ _ hm)
  have dp : Γ ⊢[PRAAx] le one D := GaussianFactorBudget.power_positive _ _ (le_succ_self one)
  have tp : Γ ⊢[PRAAx] le one T := GaussianRootSchedule.tolerance_positive _ _ _
  have common := positive_product V D hv dp
  have closeness := distance_radius_mono X P one T V (V*D) tp common
    (le_congr (one_mul _).eqSymm (.eqRefl _) (mul_le_mul_left V dt)) (determinant_product A m t hm)
  have joined : Γ ⊢[PRAAx] bounded X (V+(U*D+K*V)) (V*D) := norm_from_distance_same common closeness hb
  exact GaussianRationalReciprocal.bound_congr (.eqRefl _) (by ipra_ring) (.eqRefl _) joined

/-- Cofinal estimates on the computed characteristic-root products
bound the original determinant, with the approximation error removed. -/
theorem determinant_bound (A m U V K : PTm n) (hm : Γ ⊢[PRAAx] le one m) (hv : Γ ⊢[PRAAx] le one V)
    (h : Γ ⊢[PRAAx] rootProductBounds A m U V K) : Γ ⊢[PRAAx] bounded (scalarDet A m) U V := by
  apply GaussianRationalSlackRemoval.slack_removal _ _ _ (succ K) hv
  refine .allI ?_
  let E := Γ.map Fm.shift
  let A₁ := Syn.shift A
  let m₁ := Syn.shift m
  let U₁ := Syn.shift U
  let V₁ := Syn.shift V
  let K₁ := Syn.shift K
  have mm : E ⊢[PRAAx] le one m₁ := Order.shift_one_le hm
  have vv : E ⊢[PRAAx] le one V₁ := Order.shift_one_le hv
  have hs : E ⊢[PRAAx] rootProductBounds A₁ m₁ U₁ V₁ K₁ := by
    simpa only [E,A₁,m₁,U₁,V₁,K₁,Fm.shift,Syn.shift,subst_rootProductBounds] using h.shift
  simpa only [E,A₁,m₁,U₁,V₁,K₁,GaussianRationalSlackRemoval.allSlack,Syn.shift,subst_scalarDet,
    ConciseIPRA.PTm.subst_succ] using
    determinant_with_slack A₁ m₁ U₁ V₁ K₁ (var 0) mm vv (root_product_bound_at A₁ m₁ U₁ V₁ K₁ (var 0) hs)

theorem actual_characteristic_constant_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 3
    (entry (GaussianRationalCharacteristicPolynomial.run (GaussianMatrixNames.sample entryF (var 1) (var 2) (var 0))
        (var 1)) (var 1) ≐ scalarDet (var 0) (var 1)) :=
  closeUniv 3 (characteristic_constant _ _ _)

theorem actual_determinant_product_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 3
    (le one (var 1) ⟶ distanceBounded (scalarDet (var 0) (var 1))
      (rootProduct (var 0) (var 1) (var 2)) one (tolerance (var 0) (var 1) (var 2))) :=
  closeUniv 3 (.impI (determinant_product _ _ _ Prf.hyp0))

theorem actual_determinant_bound_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 5
    (le one (var 1) ⟶ le one (var 3) ⟶ rootProductBounds (var 0) (var 1) (var 2) (var 3) (var 4) ⟶
      bounded (scalarDet (var 0) (var 1)) (var 2) (var 3)) :=
  closeUniv 5 (.impI (.impI (.impI (determinant_bound _ _ _ _ _ hyp2 Prf.hyp1 Prf.hyp0))))

end LeanProofs.IPRA.Analysis.GaussianCharacteristicDeterminantProduct
