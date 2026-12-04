import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Left.RetainedLeftBinReflectedBound
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Left.RetainedLeftBinAffineCap

/-! The analytic and reflected costs bound the same original weighted
complementary pole row. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLeftBinExteriorBound

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (bounded qsub qnegative)
open GaussianRationalReciprocal (bound_congr bounded_product_one_left bounded_product_one_right)
open GaussianDominantPairAlgebra (radius_bounded)
open GeneratedExponentTables (count)
open CountedDiskMercatorDerivativeCap (affineCircleCap)
open CountedDiskMercatorDerivativeTail (exactSum)
open RetainedHorizontalCostDiskMask (radiusNumerator radiusDenominator)
open RetainedHorizontalWideChart (binCenter)
open RetainedHorizontalSelectedDiskSourceCap (chargeExponent)
open RetainedHorizontalSelectedDiskScorerCap (scorerCap principalRoots nonprincipalRoots)
open RetainedCenteredRadiusMark (radiusMarkAt)
open RetainedLeftBinMask (mask data)
open RetainedLeftBinDiskCount (binCount)
open RetainedLeftBinLogSlopes (slopesAt)
open RetainedLeftBinNormalizedQuery (normalizedQueryAt query_bound_at)
open RetainedLeftBinAffineCap (bin_log_derivative_bound principal_affine_circle_cap nonprincipal_affine_circle_cap)
open RetainedLeftBinAffineRowSplit (inverseRadiusAt)
open RetainedLeftBinReflectedBound (exterior_row_bound)
open RetainedLeftMaskedPoleFold (maskedWeightedRow complement)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem inverse_radius_at_bounded (c R : PTm n) :
    Γ ⊢[PRAAx] bounded (inverseRadiusAt c R) one one := by
  let a := radiusMarkAt c R
  let A := radiusNumerator R a
  let B := radiusDenominator R
  have ha : Γ ⊢[PRAAx] le one A := le_add_left _ _
  have h : Γ ⊢[PRAAx] le B A := by
    apply le_of_eq_add (d := num 295*(length R+two)+a+one)
    dsimp only [A,B,radiusNumerator,radiusDenominator]
    ipra_ring
  exact GaussianCoefficientNameBounds.bounded_radius_mono _ B A one one ha (le_refl one)
    (le_congr (Common.mul_one_right _).eqSymm (one_mul _).eqSymm h) (radius_bounded B A ha)

def rowCost (c R B : PTm n) : PTm n :=
  (two+num 800*succ (succ B))+num 20*binCount mask R (data R c (radiusMarkAt c R))

/-- The original weighted row retains its weight and binary mask. Its
exterior cost is logarithmic in the chart budget plus twenty per selected
root in the same signed bin. -/
theorem exterior_log_row_bound (c R V T j B K E : PTm n) (hE : Γ ⊢[PRAAx] le one E)
    (hp : Γ ⊢[PRAAx] bounded (qsub (entry V j) c) (num 233) (num 128))
    (hw : Γ ⊢[PRAAx] bounded (entry T j) K E)
    (hcap : Γ ⊢[PRAAx] affineCircleCap (slopesAt c R) (length R) B) :
    let m := data R c (radiusMarkAt c R)
    Γ ⊢[PRAAx] bounded (maskedWeightedRow (complement mask) R V T j m) (K*rowCost c R B) E := by
  let z := normalizedQueryAt c R (entry V j)
  let u := inverseRadiusAt c R
  let S := slopesAt c R
  let F := qnegative (exactSum S (length R) z)
  let G := two+num 800*succ (succ B)
  have log : Γ ⊢[PRAAx] bounded F G one := bin_log_derivative_bound c R B z hcap (query_bound_at c R (entry V j) hp)
  have physical : Γ ⊢[PRAAx] bounded (qmul u F) G one :=
    bound_congr (.eqRefl _) (one_mul G) (.eqRefl _)
      (bounded_product_one_left (le_refl one) (inverse_radius_at_bounded c R) log)
  have weighted : Γ ⊢[PRAAx] bounded (qmul (entry T j) (qmul u F)) (K*G) E :=
    bounded_product_one_right hE hw physical
  have outside := exterior_row_bound c R V T j K (K*G) E hE hp hw weighted
  exact bound_congr (.eqRefl _) (by unfold rowCost G; ipra_ring) (.eqRefl _) outside

theorem principal_exterior_log_row_bound (q J j L V T i K E : PTm n) (top : Bool)
    (hj : Γ ⊢[PRAAx] le j J) (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hE : Γ ⊢[PRAAx] le one E)
    (hp : Γ ⊢[PRAAx] bounded (qsub (entry V i) (binCenter J j top)) (num 233) (num 128))
    (hw : Γ ⊢[PRAAx] bounded (entry T i) K E) :
    let c := binCenter J j top
    let R := principalRoots q J L
    let B := chargeExponent (scorerCap q j)
    Γ ⊢[PRAAx] bounded (maskedWeightedRow (complement mask) R V T i (data R c (radiusMarkAt c R)))
      (K*rowCost c R B) E :=
  exterior_log_row_bound (binCenter J j top) (principalRoots q J L) V T i (chargeExponent (scorerCap q j)) K E
    hE hp hw (principal_affine_circle_cap q J j L top hj hq hL)

theorem nonprincipal_exterior_log_row_bound (q ordinal J j k V T i K E : PTm n) (top : Bool)
    (hj : Γ ⊢[PRAAx] le j J) (hq : Γ ⊢[PRAAx] le one q)
    (ho : Γ ⊢[PRAAx] lt ordinal (count q)) (hk : Γ ⊢[PRAAx] le (num 550) k)
    (hE : Γ ⊢[PRAAx] le one E)
    (hp : Γ ⊢[PRAAx] bounded (qsub (entry V i) (binCenter J j top)) (num 233) (num 128))
    (hw : Γ ⊢[PRAAx] bounded (entry T i) K E) :
    let c := binCenter J j top
    let R := nonprincipalRoots q ordinal J k
    let B := chargeExponent (scorerCap q j)
    Γ ⊢[PRAAx] bounded (maskedWeightedRow (complement mask) R V T i (data R c (radiusMarkAt c R)))
      (K*rowCost c R B) E :=
  exterior_log_row_bound (binCenter J j top) (nonprincipalRoots q ordinal J k) V T i (chargeExponent (scorerCap q j)) K E
    hE hp hw (nonprincipal_affine_circle_cap q ordinal J j k top hj hq ho hk)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLeftBinExteriorBound
