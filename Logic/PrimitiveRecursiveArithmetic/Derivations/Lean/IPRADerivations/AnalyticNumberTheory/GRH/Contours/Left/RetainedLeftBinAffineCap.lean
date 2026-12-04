import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Left.RetainedLeftBinSelectedSplit
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalSelectedDiskScorerCap
import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Mercator.CountedDiskMercatorDerivativeCap
import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Mercator.CountedDiskMercatorDeficitDerivative

/-! The actual source score and center margin on each signed bin pay the
original marked affine logarithm boundary product. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLeftBinAffineCap

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianRationalHorner (canonical evaluate qzero)
open GaussianRationalMetric (bounded qnormSq qnegative)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalLowerBounds (lower)
open GaussianEuclideanDistanceName (fraction)
open GaussianBalancedRadiusSyntax (unit)
open GeneratedExponentTables (block count)
open QuadraticTaylorSplit (horizon splitStage)
open CountedDiskPrincipalSplitChart (reportSplitStage)
open CountedDiskPrincipalSplitCenter (report_split_success)
open CountedDiskAffineLogFold (product subst_product)
open RetainedHorizontalWideChart (binCenter subst_binCenter)
open RetainedHorizontalChartProduct (binSplitChart)
open RetainedHorizontalSelectedDiskSourceCap (chargeExponent subst_chargeExponent affine_bound_of_normalized_values)
open RetainedHorizontalSelectedDiskScorerCap
  (scorerCap principal_budget_exact nonprincipal_budget_exact wide_query_unit principalRoots nonprincipalRoots
    subst_scorerCap subst_principalRoots subst_nonprincipalRoots)
open RetainedCenteredRadiusMark (translatedRoots translated_length)
open RetainedLeftBinLogSlopes
  (slopesAt commonDenominatorAt common_denominator_at_two slopes_at_bounded subst_slopesAt)
open CountedDiskMercatorDerivativeCap (affineCircleCap derivative_cap)
open CountedDiskMercatorDeficit (deficit degree)
open RetainedHorizontalLogDerivativePolynomial (derivative)
open RetainedLeftBinSelectedSplit (binWideQuery binLeading bin_selected_value bin_selected_center)
open GaussianTaylorSplitCore (status returned_status returnedRoots)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Pay the logarithmic radius for the marked product by the exact
Taylor-bin upper norm and its original center lower margin. -/
theorem affine_bound_at (S B T J j M ξ : PTm n) (top : Bool)
    (hs : Γ ⊢[PRAAx] status S B ≐ one)
    (hc : Γ ⊢[PRAAx] lower (evaluate (binSplitChart S B T J j top) qzero) one (num 8))
    (hξ : Γ ⊢[PRAAx] canonical ξ ⋏ qnormSq ξ ≐ fraction one one)
    (hm : let R := returnedRoots S B T
      Γ ⊢[PRAAx] bounded (evaluate (binSplitChart S B T J j top) (binWideQuery J j R ξ top)) M one) :
    let R := returnedRoots S B T
    Γ ⊢[PRAAx] bounded (product (slopesAt (binCenter J j top) R) (length R) ξ) (unit (chargeExponent M)) one := by
  let c := binCenter J j top
  let R := returnedRoots S B T
  let X := translatedRoots c R
  let w := binWideQuery J j R ξ top
  let C := binSplitChart S B T J j top
  let f := binLeading S B T J j top
  let A := slopesAt c R
  have bound : Γ ⊢[PRAAx] bounded (product A (length X) ξ) (unit (chargeExponent M)) one :=
    affine_bound_of_normalized_values zero X f C M w ξ true
      (bin_selected_center S B T J j top hs) (bin_selected_value S B T J j ξ top hs) hc hξ hm
  have rows : Γ ⊢[PRAAx] product A (length X) ξ ≐ product A (length R) ξ := by
    ipra_congr (product (var 0) (var 1) (var 2) : PTm 3)
      with [.eqRefl A,translated_length c R,.eqRefl ξ] using [subst_product]
  exact bound_congr rows (.eqRefl _) (.eqRefl _) bound

/-- The literal prescribed principal split pays its actual marked bin
affine cap, at the original height-dependent chart budget. -/
theorem principal_affine_bound_at (q J j L ξ : PTm n) (top : Bool)
    (hj : Γ ⊢[PRAAx] le j J) (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hξ : Γ ⊢[PRAAx] canonical ξ ⋏ qnormSq ξ ≐ fraction one one) :
    let R := principalRoots q J L
    Γ ⊢[PRAAx] bounded (product (slopesAt (binCenter J j top) R) (length R) ξ)
      (unit (chargeExponent (scorerCap q j))) one := by
  let k := reportSplitStage q J L
  let S := PrincipalTaylorSplit.source q J (succ k)
  let B := horizon q J (succ k)
  let T := splitStage q J k
  let R := principalRoots q J L
  let c := binCenter J j top
  let w := binWideQuery J j R ξ top
  let M := scorerCap q j
  have hs : Γ ⊢[PRAAx] status S B ≐ one :=
    (returned_status S B T).eqSymm.eqTrans (report_split_success q J L hq hL)
  have hw : Γ ⊢[PRAAx] bounded w one one := wide_query_unit zero (translatedRoots c R) ξ true hξ.andE₂
  have proof := RetainedHorizontalPrincipalChart.bin_split_cap_at q J j L _ w top hj hq hL hw
    (RetainedPrincipalCircleCap.bin_scorer_cap_at q J j L w top hj hq hL hw)
  exact affine_bound_at S B T J j M ξ top hs (RetainedHorizontalPrincipalChart.bin_center_lower q J j L top hj hq hL)
    hξ (bound_congr (.eqRefl _) (principal_budget_exact q j hq) (.eqRefl _) proof)

/-- The same original cap applies to every live nonprincipal ordinal
using its actual bin center and the same computed radius. -/
theorem nonprincipal_affine_bound_at (q ordinal J j k ξ : PTm n) (top : Bool)
    (hj : Γ ⊢[PRAAx] le j J)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (count q)) (hk : Γ ⊢[PRAAx] le (num 550) k)
    (hξ : Γ ⊢[PRAAx] canonical ξ ⋏ qnormSq ξ ≐ fraction one one) :
    let R := nonprincipalRoots q ordinal J k
    Γ ⊢[PRAAx] bounded (product (slopesAt (binCenter J j top) R) (length R) ξ)
      (unit (chargeExponent (scorerCap q j))) one := by
  let A := entry (block q) ordinal
  let S := NonprincipalExponentTaylorSplit.source (sndT A) q (fstT A) J (succ k)
  let B := horizon q J (succ k)
  let T := splitStage q J k
  let R := nonprincipalRoots q ordinal J k
  let c := binCenter J j top
  let w := binWideQuery J j R ξ top
  let M := scorerCap q j
  have hs : Γ ⊢[PRAAx] status S B ≐ one :=
    (returned_status S B T).eqSymm.eqTrans (RetainedHorizontalNonprincipalCenter.split_success q ordinal J k hq ho hk)
  have hw : Γ ⊢[PRAAx] bounded w one one := wide_query_unit zero (translatedRoots c R) ξ true hξ.andE₂
  have proof := RetainedHorizontalNonprincipalChart.bin_split_cap_at q ordinal J j k _ w top hj hq ho hk hw
    (RetainedNonprincipalCircleCap.bin_scorer_cap_at q ordinal J j k w top hj hq ho hk hw)
  exact affine_bound_at S B T J j M ξ top hs (RetainedHorizontalNonprincipalCenter.bin_center_lower q ordinal J j k top hj hq ho hk)
    hξ (bound_congr (.eqRefl _) (nonprincipal_budget_exact q j hq) (.eqRefl _) proof)

theorem principal_affine_circle_cap (q J j L : PTm n) (top : Bool)
    (hj : Γ ⊢[PRAAx] le j J) (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L) :
    let R := principalRoots q J L
    Γ ⊢[PRAAx] affineCircleCap (slopesAt (binCenter J j top) R) (length R)
      (chargeExponent (scorerCap q j)) := by
  refine .allI (.impI ?_)
  let s (x : PTm n) := Syn.shift x
  let ξ : PTm (n+1) := var 0
  let Δ := (canonical ξ ⋏ qnormSq ξ ≐ fraction one one) :: Γ.map Fm.shift
  have hh : Δ ⊢[PRAAx] le (s j) (s J) := by simpa [Δ,s,Fm.shift,Syn.shift] using hj.shift.wk
  have qq : Δ ⊢[PRAAx] le one (s q) := by simpa [Δ,s,Fm.shift,Syn.shift] using hq.shift.wk
  have ll : Δ ⊢[PRAAx] le (num 8) (s L) := by simpa [Δ,s,Fm.shift,Syn.shift] using hL.shift.wk
  simpa only [Δ,s,ξ,Syn.shift,subst_principalRoots,subst_scorerCap,subst_chargeExponent,
    subst_slopesAt,subst_length,subst_binCenter] using
    principal_affine_bound_at (s q) (s J) (s j) (s L) ξ top hh qq ll
      (Prf.hyp0 : Δ ⊢[PRAAx] canonical ξ ⋏ qnormSq ξ ≐ fraction one one)

theorem nonprincipal_affine_circle_cap (q ordinal J j k : PTm n) (top : Bool)
    (hj : Γ ⊢[PRAAx] le j J) (hq : Γ ⊢[PRAAx] le one q)
    (ho : Γ ⊢[PRAAx] lt ordinal (count q)) (hk : Γ ⊢[PRAAx] le (num 550) k) :
    let R := nonprincipalRoots q ordinal J k
    Γ ⊢[PRAAx] affineCircleCap (slopesAt (binCenter J j top) R) (length R)
      (chargeExponent (scorerCap q j)) := by
  refine .allI (.impI ?_)
  let s (x : PTm n) := Syn.shift x
  let ξ : PTm (n+1) := var 0
  let Δ := (canonical ξ ⋏ qnormSq ξ ≐ fraction one one) :: Γ.map Fm.shift
  have hh : Δ ⊢[PRAAx] le (s j) (s J) := by simpa [Δ,s,Fm.shift,Syn.shift] using hj.shift.wk
  have qq : Δ ⊢[PRAAx] le one (s q) := by simpa [Δ,s,Fm.shift,Syn.shift] using hq.shift.wk
  have oo : Δ ⊢[PRAAx] lt (s ordinal) (count (s q)) := by simpa [Δ,s,Fm.shift,Syn.shift] using ho.shift.wk
  have kk : Δ ⊢[PRAAx] le (num 550) (s k) := by simpa [Δ,s,Fm.shift,Syn.shift] using hk.shift.wk
  simpa only [Δ,s,ξ,Syn.shift,subst_nonprincipalRoots,subst_scorerCap,subst_chargeExponent,
    subst_slopesAt,subst_length,subst_binCenter] using
    nonprincipal_affine_bound_at (s q) (s ordinal) (s J) (s j) (s k) ξ top hh qq oo kk
      (Prf.hyp0 : Δ ⊢[PRAAx] canonical ξ ⋏ qnormSq ξ ≐ fraction one one)

theorem bin_derivative_cap (c R B z : PTm n)
    (hcap : Γ ⊢[PRAAx] affineCircleCap (slopesAt c R) (length R) B)
    (hz : Γ ⊢[PRAAx] bounded z (num 19) (num 20)) :
    let A := slopesAt c R
    let D := commonDenominatorAt c R
    Γ ⊢[PRAAx] bounded (derivative (deficit A (length R) D B) (degree (length R) D B) z)
      (one+num 800*succ (succ B)) one :=
  derivative_cap _ _ _ _ _ zero (common_denominator_at_two c R) (slopes_at_bounded c R) hcap hz

/-- The signed exact affine derivative pays one more unit for the
truncation of the computed deficit. -/
theorem bin_log_derivative_bound (c R B z : PTm n)
    (hcap : Γ ⊢[PRAAx] affineCircleCap (slopesAt c R) (length R) B)
    (hz : Γ ⊢[PRAAx] bounded z (num 19) (num 20)) :
    Γ ⊢[PRAAx] bounded
      (qnegative (CountedDiskMercatorDerivativeTail.exactSum (slopesAt c R) (length R) z))
      (two+num 800*succ (succ B)) one := by
  have hD := le_trans Common.one_le_two (common_denominator_at_two (Γ := Γ) c R)
  have tail := CountedDiskMercatorDeficitDerivative.paid_signed_deficit_tail _ _ _ B z
    hD (slopes_at_bounded c R) hz
  have back := GaussianRationalDistanceOrder.distance_symmetric _ _ _ _ (le_refl one) tail
  exact bound_congr (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (GaussianRationalDistanceOrder.norm_from_distance_same (le_refl one) back
      (bin_derivative_cap c R B z hcap hz))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLeftBinAffineCap
