import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalSharpExteriorRow
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalExteriorClearance

/-! The sharp exterior pole estimate on the literal horizontal grid and
the common original four-edge rectangle. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalSharpExteriorFold

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open LeanProofs.IPRA.Probability.Variance (ad)
open GaussianCoefficientNameBounds (bounded_radius_mono)
open GaussianRationalHorner (positive_product qmul subst_qmul)
open GaussianRationalMetric (bounded qsub subst_bounded)
open CountedDiskMercatorDerivativeCap (affineCircleCap subst_affineCircleCap)
open RetainedHorizontalContourFold (queryRows weightRows subst_queryRows subst_weightRows)
open RetainedHorizontalContourGeometry (rowCount subst_rowCount top_span bottom_span)
open RetainedHorizontalCostDiskMask (center)
open RetainedHorizontalCostFold (diskCount subst_diskCount)
open RetainedHorizontalCostSample (subst_reportHeightDivisions)
open RetainedHorizontalDiskOutsidePolynomial (omittedPhysicalPoleSum subst_omittedPhysicalPoleSum)
open RetainedHorizontalExteriorClearance (marked_row_center_bound subst_meshDenominator subst_leftNumerator subst_heightNumerator)
open RetainedHorizontalExteriorFold (exterior_fold_of_weighted_row_caps)
open RetainedHorizontalMarkedResidual (height_mesh_positive)
open RetainedHorizontalMarkSearch (findMark subst_findMark)
open RetainedHorizontalReportCharge (denominator upperNumerator subst_denominator subst_upperNumerator)
open RetainedHorizontalReturnedCost (exteriorFold horizontal_weight_bounds subst_weightBounds)
open RetainedHorizontalSelectedDiskScorerCap (scorerCap subst_scorerCap)
open RetainedHorizontalSelectedDiskSourceCap (chargeExponent subst_chargeExponent)
open RetainedHorizontalSharpExteriorRow (sharp_weighted_exterior_row)
open RetainedLeftBinLogSlopes (slopesAt subst_slopesAt)
open RetainedLeftCommonCharge (chargeDenominator chargeNumerator subst_chargeNumerator)
open RetainedRadiusMark (radiusMark)
open RetainedRectangleRootSelection (meshDenominator leftNumerator heightNumerator)
open RetainedSelectedMeshSchedule (reportHeightDivisions)
open RetainedSelectedSignedRectangleClock (selected_height_interval)

variable {n : ℕ} {Γ : List (Fm PTm n)}

@[simp] private theorem subst_radiusMark {m : ℕ} (σ : Fin n → PTm m) (J R : PTm n) (top : Bool) :
    Syn.subst σ (radiusMark J R top) = radiusMark (Syn.subst σ J) (Syn.subst σ R) top := by
  simp only [radiusMark,Search.mu,subst_ap2,subst_length,subst_pairT,PTm.subst_succ]

private theorem subst_split_coordinate {m : ℕ} (σ : Fin n → PTm m) (T U : PTm n) (top : Bool) :
    Syn.subst σ (if top then T else U) = (if top then Syn.subst σ T else Syn.subst σ U) := by
  cases top <;> rfl

/-- The original complement fold on either marked edge has a
logarithmic numerator and the full original smoothing denominator. -/
theorem marked_horizontal_sharp_exterior_bound (p y h q J R N a atop abot A : PTm n) (top : Bool)
    (hy : Γ ⊢[PRAAx] le one y) (hh : Γ ⊢[PRAAx] le one h) (hq : Γ ⊢[PRAAx] le one q)
    (hJ : Γ ⊢[PRAAx] le one J) (hA : Γ ⊢[PRAAx] le one A) (hN : Γ ⊢[PRAAx] le one N)
    (hb : Γ ⊢[PRAAx] le (findMark q J R atop abot) (reportHeightDivisions R))
    (hL : let M := reportHeightDivisions R
      Γ ⊢[PRAAx] le (A*leftNumerator N M a) (two*(A*meshDenominator N M)))
    (hcap : Γ ⊢[PRAAx] affineCircleCap (slopesAt (center J top) R) (length R) (chargeExponent (scorerCap q J)))
    (hcount : Γ ⊢[PRAAx] le (denominator q J (num 16)*diskCount J R (radiusMark J R top) top)
      (num 45*upperNumerator q J (num 16))) :
    let b := findMark q J R atop abot
    let M := reportHeightDivisions R
    let S := A*meshDenominator N M
    let L := A*leftNumerator N M a
    let U := A*heightNumerator J N M b
    let tpos := if top then U else zero
    let tneg := if top then zero else U
    let V := queryRows J S L tpos tneg
    let W := weightRows p y h S L tpos tneg
    Γ ⊢[PRAAx] bounded (exteriorFold J R (radiusMark J R top) V W (rowCount S L) top)
      (num 5100*chargeNumerator q J*(pw (y+h) (num 3)+pw y (num 3))) (chargeDenominator*(h*(J*J))) := by
  let b := findMark q J R atop abot
  let M := reportHeightDivisions R
  let S := A*meshDenominator N M
  let L := A*leftNumerator N M a
  let U := A*heightNumerator J N M b
  let tpos := if top then U else zero
  let tneg := if top then zero else U
  let V := queryRows J S L tpos tneg
  let W := weightRows p y h S L tpos tneg
  let T := rowCount S L
  let K := num 3*(pw (y+h) (num 3)+pw y (num 3))
  let E := h*(J*J)
  let C := num 850*chargeNumerator q J
  let P : PTm n := chargeDenominator
  have hS : Γ ⊢[PRAAx] le one S := positive_product _ _ hA (positive_product _ _
    (positive_product _ _ (Common.one_le_succ (num 7)) hN) (height_mesh_positive R))
  have hP : Γ ⊢[PRAAx] le one P := Common.one_le_succ (num 15)
  have hE := positive_product (Γ := Γ) h (J*J) hh (positive_product _ _ hJ hJ)
  have hSE := positive_product _ _ hS hE
  have floor : Γ ⊢[PRAAx] le (S*J) U :=
    le_congr (mul_assoc A (meshDenominator N M) J).eqSymm (.eqRefl U)
      (mul_le_mul_left A (selected_height_interval J N M b hb).andE₁)
  have height : Γ ⊢[PRAAx] le (S*J) (ad tpos tneg) := by
    cases top
    · exact le_congr (.eqRefl _) (bottom_span U).eqSymm floor
    · exact le_congr (.eqRefl _) (top_span U).eqSymm floor
  have weights := horizontal_weight_bounds p y h S J L tpos tneg hy hh hS hJ height
  have full := exterior_fold_of_weighted_row_caps J R (radiusMark J R top) V W T (K*C) (P*(S*E)) top
    (positive_product _ _ hP hSE) (.allI (.impI (by
    let s (v : PTm n) := Syn.shift v
    let j : PTm (n+1) := var 0
    let Δ := lt j (s T) :: Γ.map Fm.shift
    have live : Δ ⊢[PRAAx] lt j (s T) := Prf.hyp0
    have hm : Δ ⊢[PRAAx] le (findMark (s q) (s J) (s R) (s atop) (s abot))
        (reportHeightDivisions (s R)) := by
      simpa only [Δ,s,Fm.shift,Syn.shift,subst_le,subst_findMark,subst_reportHeightDivisions] using hb.shift.wk
    have hl : Δ ⊢[PRAAx] le ((s A)*leftNumerator (s N) (reportHeightDivisions (s R)) (s a))
        (two*((s A)*meshDenominator (s N) (reportHeightDivisions (s R)))) := by
      simpa only [Δ,s,Fm.shift,Syn.shift,subst_le,PTm.subst_mul,PTm.subst_succ,PTm.subst_zero,
        subst_leftNumerator,subst_meshDenominator,subst_reportHeightDivisions] using hL.shift.wk
    have index : Δ ⊢[PRAAx] lt j (rowCount ((s A)*meshDenominator (s N) (reportHeightDivisions (s R)))
          ((s A)*leftNumerator (s N) (reportHeightDivisions (s R)) (s a))) := by
      simpa only [T,S,L,M,s,Syn.shift,PTm.subst_mul,subst_rowCount,subst_leftNumerator,
        subst_meshDenominator,subst_reportHeightDivisions] using live
    have marked := marked_row_center_bound (s q) (s J) (s R) (s N) (s a) (s atop) (s abot) (s A) j top
      (Order.shift_one_le hA).wk (Order.shift_one_le hN).wk hm hl index
    have near : Δ ⊢[PRAAx] bounded (qsub (entry (s V) j) (center (s J) top)) (num 233) (num 128) := by
      simpa only [Δ,V,tpos,tneg,S,L,U,M,b,s,Syn.shift,subst_queryRows,subst_split_coordinate,
        PTm.subst_mul,PTm.subst_zero,subst_meshDenominator,subst_leftNumerator,subst_heightNumerator,
        subst_reportHeightDivisions,subst_findMark] using marked
    have weight : Δ ⊢[PRAAx] bounded (entry (s W) j) (s K) (s (S*E)) := by
      have u := (weights : Γ ⊢[PRAAx] RetainedHorizontalReturnedCost.weightBounds W T K (S*E)).allOpen.wk (ψ := lt j (s T))
      exact u.impE live
    have disk : Δ ⊢[PRAAx] affineCircleCap (slopesAt (center (s J) top) (s R))
        (length (s R)) (chargeExponent (scorerCap (s q) (s J))) := by
      simpa only [Δ,s,Syn.shift,Fm.shift,subst_affineCircleCap,subst_slopesAt,
        RetainedHorizontalCostDiskMask.subst_center,subst_length,subst_chargeExponent,subst_scorerCap] using hcap.shift.wk
    have count : Δ ⊢[PRAAx] le (denominator (s q) (s J) (num 16)*diskCount (s J) (s R)
        (radiusMark (s J) (s R) top) top) (num 45*upperNumerator (s q) (s J) (num 16)) := by
      simpa only [Δ,s,Syn.shift,Fm.shift,subst_le,PTm.subst_mul,PTm.subst_num,subst_denominator,
        subst_upperNumerator,subst_diskCount,subst_radiusMark] using hcount.shift.wk
    have row := sharp_weighted_exterior_row (s q) (s J) (s R) (s V) (s W) j (s K) (s (S*E)) top
      (Order.shift_one_le hq).wk (Order.shift_one_le hSE).wk near weight disk count
    simpa only [Δ,C,P,s,Syn.shift,PTm.subst_mul,PTm.subst_num,subst_omittedPhysicalPoleSum,
      subst_radiusMark,subst_chargeNumerator,chargeDenominator] using row)))
  have narrow : Γ ⊢[PRAAx] le T (two*S) := GaussianRationalMonicReconstruction.monus_le_left _ _
  have pay : Γ ⊢[PRAAx] le ((T*(K*C))*(P*E))
      ((num 5100*chargeNumerator q J*(pw (y+h) (num 3)+pw y (num 3)))*(P*(S*E))) :=
    le_congr (by ipra_ring) (by unfold K C; ipra_ring) (mul_le_mul_right (K*C*(P*E)) narrow)
  exact bounded_radius_mono _ _ _ _ _ (positive_product _ _ hP hSE) (positive_product _ _ hP hE) pay full

/-- The sharp signed complement estimate with both original disk radii
and the common marked height computed internally. -/
def markedExteriorBound (p y h q J R N a A : PTm n) (top : Bool) : Fm PTm n :=
  let b := findMark q J R (radiusMark J R true) (radiusMark J R false)
  let M := reportHeightDivisions R
  let S := A*meshDenominator N M
  let L := A*leftNumerator N M a
  let U := A*heightNumerator J N M b
  let tpos := if top then U else zero
  let tneg := if top then zero else U
  let V := queryRows J S L tpos tneg
  let W := weightRows p y h S L tpos tneg
  bounded (exteriorFold J R (radiusMark J R top) V W (rowCount S L) top)
    (num 5100*chargeNumerator q J*(pw (y+h) (num 3)+pw y (num 3))) (chargeDenominator*(h*(J*J)))

open RetainedHorizontalSelectedDiskScorerCap (principalRoots nonprincipalRoots)
open GeneratedExponentTables (count)

/-- Both marks and disk estimates use the actual prescribed principal split. -/
theorem principal_marked_sharp_exterior_bound (p y h q J L N a A : PTm n) (top : Bool)
    (hy : Γ ⊢[PRAAx] le one y) (hh : Γ ⊢[PRAAx] le one h) (hq : Γ ⊢[PRAAx] le one q)
    (hJ : Γ ⊢[PRAAx] le one J) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hA : Γ ⊢[PRAAx] le one A) (hN : Γ ⊢[PRAAx] le one N)
    (row : let M := reportHeightDivisions (principalRoots q J L)
      Γ ⊢[PRAAx] le (A*leftNumerator N M a) (two*(A*meshDenominator N M))) :
    Γ ⊢[PRAAx] markedExteriorBound p y h q J (principalRoots q J L) N a A top :=
  marked_horizontal_sharp_exterior_bound p y h q J (principalRoots q J L) N a _ _ A top
    hy hh hq hJ hA hN (RetainedPrincipalCircleCap.actual_principal_mark q J L hq hL).andE₁ row
    (RetainedLeftBinAffineCap.principal_affine_circle_cap q J J L top (le_refl J) hq hL)
    (RetainedHorizontalSharpExteriorRow.principal_disk_count q J L top hq hL)

/-- Every live nonprincipal split pays the sharp complement along the
original computed common horizontal mark. -/
theorem nonprincipal_marked_sharp_exterior_bound (p y h q ordinal J k N a A : PTm n) (top : Bool)
    (hy : Γ ⊢[PRAAx] le one y) (hh : Γ ⊢[PRAAx] le one h) (hq : Γ ⊢[PRAAx] le one q)
    (hJ : Γ ⊢[PRAAx] le one J) (ho : Γ ⊢[PRAAx] lt ordinal (count q)) (hk : Γ ⊢[PRAAx] le (num 550) k)
    (hA : Γ ⊢[PRAAx] le one A) (hN : Γ ⊢[PRAAx] le one N)
    (row : let M := reportHeightDivisions (nonprincipalRoots q ordinal J k)
      Γ ⊢[PRAAx] le (A*leftNumerator N M a) (two*(A*meshDenominator N M))) :
    Γ ⊢[PRAAx] markedExteriorBound p y h q J (nonprincipalRoots q ordinal J k) N a A top :=
  marked_horizontal_sharp_exterior_bound p y h q J (nonprincipalRoots q ordinal J k) N a _ _ A top
    hy hh hq hJ hA hN (RetainedNonprincipalCircleCap.actual_nonprincipal_mark q ordinal J k hq ho hk).andE₁ row
    (RetainedLeftBinAffineCap.nonprincipal_affine_circle_cap q ordinal J J k top (le_refl J) hq ho hk)
    (RetainedHorizontalSharpExteriorRow.nonprincipal_disk_count q ordinal J k top hq ho hk)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalSharpExteriorFold
