import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalMarkOfSplit
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalDiskCountFromFullProduct
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalDiskOutsidePolynomial
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Left.RetainedLeftExactLogRemainder
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Left.RetainedLeftCommonCharge
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Left.RetainedLeftBinAffineCap

/-! Read the sharp physical complement estimate on the original marked
horizontal mask, using the same signed affine remainder as the left bins. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalSharpExteriorRow

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianRationalFiniteSum (sum sum_multiply multiply_body_at)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (bounded qsub)
open GaussianRationalReciprocal (bound_congr reciprocal)
open GaussianRationalNaturalScale (natScale natScale_congr natScale_product)
open GaussianRationalSyntheticDivision (qmul_congr)
open RetainedCenteredRadiusMark (radiusMarkAt subst_radiusMarkAt original_radius_mark)
open RetainedHorizontalCostDiskMask (center subst_center)
open RetainedHorizontalCostFold (diskCount diskData countBody count_body_at subst_diskData)
open RetainedHorizontalDiskOutsidePolynomial (omittedPhysicalPoleSum omitted_physical_pole_at subst_chartPoleData)
open RetainedHorizontalReportCharge (denominator upperNumerator)
open RetainedHorizontalSelectedDiskScorerCap (scorerCap principalRoots nonprincipalRoots)
open RetainedHorizontalSelectedDiskSourceCap (chargeExponent)
open RetainedLeftBinDiskCount (binCount)
open RetainedLeftBinLogSlopes (slopesAt)
open RetainedLeftBinMask (data mask mask_at subst_data)
open RetainedLeftCommonCharge (chargeNumerator chargeDenominator count_le_common_charge)
open RetainedLeftMaskedPoleFold (complement maskedWeightedRow maskedBody masked_at)
open RetainedRightContourRootSum (foldData subst_foldData cell_at)
open CountedDiskMercatorDerivativeCap (affineCircleCap)
open RetainedRadiusMark (radiusMark)

variable {n : ℕ} {Γ : List (Fm PTm n)}

@[simp] private theorem subst_radiusMark {m : ℕ} (σ : Fin n → PTm m) (J R : PTm n) (top : Bool) :
    Syn.subst σ (radiusMark J R top) = radiusMark (Syn.subst σ J) (Syn.subst σ R) top := by
  simp only [radiusMark,Search.mu,subst_ap2,subst_length,subst_pairT,PTm.subst_succ]

private theorem bin_mask_read (J R i : PTm n) (top : Bool) :
    Γ ⊢[PRAAx] inst2 mask i (data R (center J top) (radiusMarkAt (center J top) R)) ≐
      RetainedHorizontalCostDiskMask.diskBit J R (radiusMark J R top) (entry R i) top := by
  refine (mask_at R (center J top) _ i).eqTrans ?_
  change Γ ⊢[PRAAx] RetainedHorizontalCostDiskMask.diskBit J R (radiusMarkAt (center J top) R) (entry R i) top ≐ _
  ipra_congr (RetainedHorizontalCostDiskMask.diskBit (var 0) (var 1) (var 2) (var 3) top : PTm 4)
    with [.eqRefl J,.eqRefl R,original_radius_mark J R top,.eqRefl (entry R i)]
    using [RetainedHorizontalCostDiskMask.subst_diskBit]

/-- Both native folds count exactly the same selected occurrences. -/
theorem original_disk_count (J R : PTm n) (top : Bool) :
    Γ ⊢[PRAAx] binCount mask R (data R (center J top) (radiusMarkAt (center J top) R)) ≐
      diskCount J R (radiusMark J R top) top := by
  unfold binCount diskCount
  refine LeanProofs.IPRA.sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
  let s (x : PTm n) := Syn.shift x
  let i : PTm (n+1) := var 0
  let Δ := lt i (s (length R)) :: Γ.map Fm.shift
  have read := bin_mask_read (Γ := Δ) (s J) (s R) i top
  simpa only [Δ,s,i,Syn.shift,subst_data,subst_diskData,subst_center,subst_radiusMarkAt,subst_radiusMark]
    using read.eqTrans (count_body_at (s J) (s R) (radiusMark (s J) (s R) top) i top).eqSymm

/-- Read one complement row on the literal original disk radius. -/
theorem original_weighted_exterior_row (J R V T j : PTm n) (top : Bool) :
    Γ ⊢[PRAAx] maskedWeightedRow (complement mask) R V T j
        (data R (center J top) (radiusMarkAt (center J top) R)) ≐
      qmul (entry T j) (omittedPhysicalPoleSum J R (radiusMark J R top) (entry V j) top) := by
  let c := center J top
  let a := radiusMark J R top
  let b := radiusMarkAt c R
  let A := data R c b
  let w := entry T j
  unfold maskedWeightedRow omittedPhysicalPoleSum GaussianRationalBlockSums.maskedPrefix
  refine (GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))).eqTrans
    (sum_multiply _ w _ _)
  let s (x : PTm n) := Syn.shift x
  let i : PTm (n+1) := var 0
  let Δ := lt i (s (length R)) :: Γ.map Fm.shift
  let u := monus one (RetainedHorizontalCostDiskMask.diskBit (s J) (s R)
    (radiusMark (s J) (s R) top) (entry (s R) i) top)
  let w' := entry (s T) (s j)
  let z := reciprocal (qsub (entry (s V) (s j)) (entry (s R) i))
  let A' := data (s R) (center (s J) top) (radiusMarkAt (center (s J) top) (s R))
  have bit := bin_mask_read (Γ := Δ) (s J) (s R) i top
  have cm : Δ ⊢[PRAAx] inst2 (complement mask) i A' ≐ u := by
    simpa only [complement,inst2,PTm.subst_monus,PTm.subst_succ,PTm.subst_zero,one,u]
      using congrMonus (.eqRefl one) bit
  have cell := (masked_at (Γ := Δ) (complement mask) (s R) (s V) (s T) (s j) A' i).eqTrans
    ((natScale_congr cm (cell_at (s R) (s V) (s T) (s j) i)).eqTrans
      (natScale_product u w' z).eqSymm)
  have read := omitted_physical_pole_at (Γ := Δ) (s J) (s R) (radiusMark (s J) (s R) top)
      (entry (s V) (s j)) i top
  have lift {f : PTm 2} {d v : PTm (n+1)} (eq : Δ ⊢[PRAAx] inst2 f i d ≐ v) :
      Δ ⊢[PRAAx] inst2 (GaussianRationalFiniteSum.multiplyBody f) i (pairT w' d) ≐ qmul w' v :=
    (multiply_body_at f w' i d).eqTrans (qmul_congr (.eqRefl _) eq)
  simpa only [Δ,A,A',a,b,c,w,w',s,i,Syn.shift,subst_pairT,subst_entry,subst_foldData,
    subst_data,subst_center,subst_radiusMarkAt,subst_radiusMark,subst_diskData,subst_chartPoleData] using
    cell.eqTrans (lift read).eqSymm

/-- The original horizontal complement row costs 850 times the
report charge and the literal magnitude of its kernel weight. -/
theorem sharp_weighted_exterior_row (q J R V T j K E : PTm n) (top : Bool)
    (hq : Γ ⊢[PRAAx] le one q) (hE : Γ ⊢[PRAAx] le one E)
    (hp : Γ ⊢[PRAAx] bounded (qsub (entry V j) (center J top)) (num 233) (num 128))
    (hw : Γ ⊢[PRAAx] bounded (entry T j) K E)
    (hcap : Γ ⊢[PRAAx] affineCircleCap (slopesAt (center J top) R) (length R)
      (chargeExponent (scorerCap q J)))
    (hcount : Γ ⊢[PRAAx] le (denominator q J (num 16)*diskCount J R (radiusMark J R top) top)
      (num 45*upperNumerator q J (num 16))) :
    Γ ⊢[PRAAx] bounded (qmul (entry T j) (omittedPhysicalPoleSum J R (radiusMark J R top) (entry V j) top))
      (K*(num 850*chargeNumerator q J)) (chargeDenominator*E) := by
  have count := count_le_common_charge q J _ hcount
  have count' := le_congr (congrMul (.eqRefl chargeDenominator) (original_disk_count J R top).eqSymm)
    (.eqRefl _) count
  have cap := RetainedLeftExactLogRemainder.exterior_row_bound_850 q J (center J top) R V T j K E
    hq hE hp hw hcap count'
  exact bound_congr (original_weighted_exterior_row J R V T j top) (.eqRefl _) (.eqRefl _) cap

/-- The actual returned split pays its horizontal selected count by the
original upper harmonic charge. -/
private theorem count_of_split (q J S B T : PTm n) (top : Bool)
    (hq : Γ ⊢[PRAAx] le one q) (hs : Γ ⊢[PRAAx] GaussianTaylorSplitCore.status S B ≐ one)
    (hb : Γ ⊢[PRAAx] RetainedHorizontalMarkOfSplit.normBounds q J
      (RetainedHorizontalChartProduct.splitChart S B T J top)) :
    let R := GaussianTaylorSplitCore.returnedRoots S B T
    Γ ⊢[PRAAx] le (denominator q J (num 16)*diskCount J R (radiusMark J R top) top)
      (num 45*upperNumerator q J (num 16)) :=
  RetainedDiskCountCharge.disk_count_le_upper_charge q J _ hq
    (RetainedHorizontalDiskCountFromFullProduct.computed_count_power_of_full_product q J _ _ _ top
      (RetainedHorizontalChartProduct.split_chart_product S B T J top hs) hb.andE₁ hb.andE₂)

open QuadraticTaylorSplit (horizon splitStage)
open GaussianTaylorSplitCore (returned_status)
open CountedDiskPrincipalSplitChart (reportSplitStage)
open GeneratedExponentTables (block count)

/-- The original horizontal disk count for the prescribed principal split. -/
theorem principal_disk_count (q J L : PTm n) (top : Bool)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L) :
    let R := principalRoots q J L
    Γ ⊢[PRAAx] le (denominator q J (num 16)*diskCount J R (radiusMark J R top) top)
      (num 45*upperNumerator q J (num 16)) := by
  let k := reportSplitStage q J L
  have hs := (returned_status (Γ := Γ) (PrincipalTaylorSplit.source q J (succ k))
    (horizon q J (succ k)) (splitStage q J k)).eqSymm.eqTrans
    (CountedDiskPrincipalSplitCenter.report_split_success q J L hq hL)
  exact count_of_split q J _ _ _ top hq hs (.andI (RetainedPrincipalCircleCap.actual_circle_cap q J L top hq hL)
    (RetainedHorizontalPrincipalChart.center_lower q J L top hq hL))

/-- The exact count of the original horizontal disk of a live nonprincipal split. -/
theorem nonprincipal_disk_count (q ordinal J k : PTm n) (top : Bool)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hk : Γ ⊢[PRAAx] le (num 550) k) :
    let R := nonprincipalRoots q ordinal J k
    Γ ⊢[PRAAx] le (denominator q J (num 16)*diskCount J R (radiusMark J R top) top)
      (num 45*upperNumerator q J (num 16)) := by
  let A := entry (block q) ordinal
  have hs := (returned_status (Γ := Γ)
    (NonprincipalExponentTaylorSplit.source (sndT A) q (fstT A) J (succ k))
    (horizon q J (succ k)) (splitStage q J k)).eqSymm.eqTrans
    (RetainedHorizontalNonprincipalCenter.split_success q ordinal J k hq ho hk)
  exact count_of_split q J _ _ _ top hq hs (RetainedNonprincipalCircleCap.actual_bin_norm_bounds q ordinal J J k
    top (le_refl J) hq ho hk)

/-- Principal rows use the original prescribed split and its analytic
boundary cap on the very same horizontal disk. -/
theorem principal_weighted_exterior_row (q J L V T j K E : PTm n) (top : Bool)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L) (hE : Γ ⊢[PRAAx] le one E)
    (hp : Γ ⊢[PRAAx] bounded (qsub (entry V j) (center J top)) (num 233) (num 128))
    (hw : Γ ⊢[PRAAx] bounded (entry T j) K E) :
    let R := principalRoots q J L
    Γ ⊢[PRAAx] bounded (qmul (entry T j) (omittedPhysicalPoleSum J R (radiusMark J R top) (entry V j) top))
      (K*(num 850*chargeNumerator q J)) (chargeDenominator*E) := by
  exact sharp_weighted_exterior_row q J (principalRoots q J L) V T j K E top hq hE hp hw
    (RetainedLeftBinAffineCap.principal_affine_circle_cap q J J L top (le_refl J) hq hL)
    (principal_disk_count q J L top hq hL)

/-- Every live nonprincipal ordinal supplies the cap for its own
returned roots at the original declared precision. -/
theorem nonprincipal_weighted_exterior_row (q ordinal J k V T j K E : PTm n) (top : Bool)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hk : Γ ⊢[PRAAx] le (num 550) k) (hE : Γ ⊢[PRAAx] le one E)
    (hp : Γ ⊢[PRAAx] bounded (qsub (entry V j) (center J top)) (num 233) (num 128))
    (hw : Γ ⊢[PRAAx] bounded (entry T j) K E) :
    let R := nonprincipalRoots q ordinal J k
    Γ ⊢[PRAAx] bounded (qmul (entry T j) (omittedPhysicalPoleSum J R (radiusMark J R top) (entry V j) top))
      (K*(num 850*chargeNumerator q J)) (chargeDenominator*E) := by
  exact sharp_weighted_exterior_row q J (nonprincipalRoots q ordinal J k) V T j K E top hq hE hp hw
    (RetainedLeftBinAffineCap.nonprincipal_affine_circle_cap q ordinal J J k top (le_refl J) hq ho hk)
    (nonprincipal_disk_count q ordinal J k top hq ho hk)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalSharpExteriorRow
