import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Left.RetainedLeftBinChartProduct
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Left.RetainedLeftBinMask
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Left.RetainedLeftComputedBinMask
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Left.RetainedLeftOriginalChargeBudget
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedNonprincipalCircleCap

/-! # The native left-bin count on the original nonprincipal split -/

set_option autoImplicit false
set_option maxHeartbeats 480000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLeftNonprincipalBinCount

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianTaylorSplitCore (status returned_status)
open GeneratedExponentTables (block count subst_block subst_count)
open NonprincipalExponentTaylorSplit (source roots subst_roots)
open QuadraticTaylorSplit (horizon splitStage)
open RetainedHorizontalChartProduct (chartLeading)
open RetainedHorizontalNonprincipalCenter (split_success)
open RetainedHorizontalNonprincipalChart (nonprincipalBinChart)
open RetainedHorizontalReportCharge (denominator upperNumerator)
open RetainedHorizontalWideChart (binCenter)
open RetainedLeftBinChartProduct (bin_split_product)
open RetainedLeftBinDiskCount (binCount binaryMask selectedRadius)
open RetainedLeftBinDiskFactorization (native_count_of_full_chart)
open RetainedNonprincipalCircleCap (actual_bin_norm_bounds)
open RetainedLeftBinMask (mask data dataTable data_at subst_dataTable radiusTableInRange)
open RetainedLeftCommonCharge (chargeBody chargeDenominator)
open RetainedLeftComputedBinMask (radiusTable radius_table_in_range)
open RetainedLeftMarkAggregate (findMark)
open RetainedLeftOriginalChargeBudget (nativeCountCaps find_mark_of_native_count_caps)
open RetainedLeftWeightedScore (reportScoreBody reportScoreData reportBudget)
open RetainedRectangleRootSelection (leftNumerator meshDenominator)
open RetainedSelectedMeshSchedule (reportLeftDivisions reportHeightDivisions safetyDenominator)
open RetainedVerticalContourClearance (realGuard)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- A certified mask on the actual nonprincipal bin pays the native charge
at the same split stage, local center, and returned root occurrences. -/
theorem nonprincipal_native_count (mask : PTm 2) (q ordinal J j k p : PTm n) (top : Bool)
    (hj : Γ ⊢[PRAAx] le j J)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hk : Γ ⊢[PRAAx] le (num 550) k)
    (binary : let A := entry (block q) ordinal
      Γ ⊢[PRAAx] binaryMask mask (roots (sndT A) q (fstT A) J k) p)
    (radius : let A := entry (block q) ordinal
      Γ ⊢[PRAAx] selectedRadius mask (roots (sndT A) q (fstT A) J k) p (binCenter J j top)) :
    let A := entry (block q) ordinal
    let R := roots (sndT A) q (fstT A) J k
    Γ ⊢[PRAAx] le (denominator q j (num 16)*binCount mask R p) (num 45*upperNumerator q j (num 16)) := by
  intro A R
  let S := source (sndT A) q (fstT A) J (succ k)
  let B := horizon q J (succ k)
  let T := splitStage q J k
  let P := nonprincipalBinChart (sndT A) q (fstT A) J j k top
  have hs : Γ ⊢[PRAAx] status S B ≐ one :=
    (returned_status S B T).eqSymm.eqTrans (split_success q ordinal J k hq ho hk)
  have norms := actual_bin_norm_bounds q ordinal J j k top hj hq ho hk
  exact native_count_of_full_chart mask q j R p (binCenter J j top) P (chartLeading S B T)
    hq binary radius (bin_split_product S B T J j top hs) norms.andE₁ norms.andE₂

/-- Every live bin of the original signed mask table pays its native charge
when the table records a valid radius choice for that bin. -/
theorem nonprincipal_native_count_caps (q ordinal J k A : PTm n) (top : Bool)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hk : Γ ⊢[PRAAx] le (num 550) k)
    (radii : let T := entry (block q) ordinal
      Γ ⊢[PRAAx] radiusTableInRange J (roots (sndT T) q (fstT T) J k) A) :
    let T := entry (block q) ordinal
    let R := roots (sndT T) q (fstT T) J k
    Γ ⊢[PRAAx] nativeCountCaps mask q J R (dataTable J R A top) := by
  intro T R
  refine .allI (.impI ?_)
  let s (v : PTm n) := Syn.shift v
  let j : PTm (n+1) := var 0
  let live := lt j (succ (s J))
  let Δ := live :: Γ.map Fm.shift
  let T' := entry (block (s q)) (s ordinal)
  let R' := roots (sndT T') (s q) (fstT T') (s J) (s k)
  let c := binCenter (s J) j top
  let a := entry (s A) j
  have hj : Δ ⊢[PRAAx] live := Prf.hyp0
  have qo : Δ ⊢[PRAAx] le one (s q) := (Order.shift_one_le hq).wk
  have ho' : Δ ⊢[PRAAx] lt (s ordinal) (count (s q)) := by
    simpa only [Δ,s,Fm.shift,Syn.shift,subst_lt,subst_count] using ho.shift.wk
  have hk' : Δ ⊢[PRAAx] le (num 550) (s k) := by
    simpa only [Δ,s,Fm.shift,Syn.shift,subst_le,PTm.subst_num] using hk.shift.wk
  have hR : s R = R' := by
    simp only [T,R,T',R',s,Syn.shift,subst_roots,subst_fstT,subst_sndT,subst_entry,subst_block]
  have ha : Δ ⊢[PRAAx] le a (length (s R)) := radii.allOpen.wk.impE hj
  rw [hR] at ha
  have table : s (dataTable J R A top) = dataTable (s J) R' (s A) top := by
    simpa only [s,Syn.shift,subst_dataTable] using
      congrArg (fun z => dataTable (s J) z (s A) top) hR
  have hit := data_at (s J) R' (s A) j top hj
  have countEq := congrAp2 (sumF mask) (.eqRefl (length R')) hit
  have native := nonprincipal_native_count mask (s q) (s ordinal) (s J) j (s k) (data R' c a) top
    (Order.le_of_lt_succ hj) qo ho' hk' (RetainedLeftBinMask.binary_mask R' c a)
    (RetainedLeftBinMask.selected_radius R' c a ha)
  change Δ ⊢[PRAAx] le (denominator (s q) j (num 16)*binCount mask (s R) (entry (s (dataTable J R A top)) j))
    (num 45*upperNumerator (s q) j (num 16))
  rw [hR, table]
  exact le_congr (congrMul (.eqRefl _) countEq.eqSymm) (.eqRefl _) native

/-- The original weighted left mark for a generated nonprincipal split,
using the computed radius choices at both signed bin centers. -/
theorem computed_nonprincipal_left_mark (q ordinal J H k y h : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hk : Γ ⊢[PRAAx] le (num 550) k) :
    let T := entry (block q) ordinal
    let R := roots (sndT T) q (fstT T) J k
    let N := reportLeftDivisions R J y h
    let A := reportScoreBody mask chargeBody
    let pTop := dataTable J R (radiusTable J R true) true
    let pBot := dataTable J R (radiusTable J R false) false
    let x := reportScoreData J H R N chargeDenominator q pTop pBot
    let B := reportBudget chargeBody J H R q
    let a := findMark A x J R N B
    Γ ⊢[PRAAx] le a N ⋏ (realGuard R J (leftNumerator N (reportHeightDivisions R) a)
      (meshDenominator N (reportHeightDivisions R)) one (safetyDenominator R) ⋏ le (inst2 A a x) B) := by
  let T := entry (block q) ordinal
  let R := roots (sndT T) q (fstT T) J k
  let aTop := radiusTable J R true
  let aBot := radiusTable J R false
  exact find_mark_of_native_count_caps mask q J H R y h (dataTable J R aTop true) (dataTable J R aBot false) hq
    (nonprincipal_native_count_caps q ordinal J k aTop true hq ho hk (radius_table_in_range J R true))
    (nonprincipal_native_count_caps q ordinal J k aBot false hq ho hk (radius_table_in_range J R false))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLeftNonprincipalBinCount
