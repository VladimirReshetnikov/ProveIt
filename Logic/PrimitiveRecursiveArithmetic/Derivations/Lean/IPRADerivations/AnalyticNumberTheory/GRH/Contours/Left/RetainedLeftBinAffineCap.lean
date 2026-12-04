import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Left.RetainedLeftBinSelectedSplit
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalSelectedDiskScorerCap

/-! The actual source score and center margin on each signed bin pay the
original marked affine logarithm boundary product. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLeftBinAffineCap

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalHorner (canonical evaluate qzero)
open GaussianRationalMetric (bounded qnormSq)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalLowerBounds (lower)
open GaussianEuclideanDistanceName (fraction)
open GaussianBalancedRadiusSyntax (unit)
open GeneratedExponentTables (block count)
open QuadraticTaylorSplit (horizon splitStage)
open CountedDiskPrincipalSplitChart (reportSplitStage)
open CountedDiskPrincipalSplitCenter (report_split_success)
open CountedDiskAffineLogFold (product subst_product)
open RetainedHorizontalWideChart (binCenter)
open RetainedHorizontalChartProduct (binSplitChart)
open RetainedHorizontalSelectedDiskSourceCap (chargeExponent affine_bound_of_normalized_values)
open RetainedHorizontalSelectedDiskScorerCap
  (scorerCap principal_budget_exact nonprincipal_budget_exact wide_query_unit principalRoots nonprincipalRoots)
open RetainedCenteredRadiusMark (translatedRoots translated_length)
open RetainedLeftBinLogSlopes (slopesAt)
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

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLeftBinAffineCap
