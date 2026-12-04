import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedCrossedRootNumeratorDifference
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedCrossedRootFirstPowerDenominator

/-! Divide the original numerator by its two original pole factors at the first-power scale. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCrossedRootFirstPower

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Probability.Variance (ad)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianRationalHorner (positive_product)
open GaussianRationalLowerBounds (lower inverse_bound)
open GaussianRationalMetric (bounded qsub)
open GaussianRationalReciprocal (bounded_product)
open RetainedCrossedRootFirstPowerDenominator (kernel_denominator_first_power)
open RetainedCrossedRootNumeratorDifference (numerator_difference_bound)
open RetainedHorizontalContourGeometry (point kernelDenominator)
open RetainedHorizontalContourKernel (kernel powerSample)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The literal kernel pays its low-bin weight once the unshifted point
has the supplied lower bound and the phase has room for its first-order estimate. -/
theorem kernel_first_power_bound (p x d a b y h L B A F : PTm n)
    (hd : Γ ⊢[PRAAx] le one d) (hy : Γ ⊢[PRAAx] le one y) (hh : Γ ⊢[PRAAx] le one h)
    (hL : Γ ⊢[PRAAx] le one L) (hA : Γ ⊢[PRAAx] le one A) (hF : Γ ⊢[PRAAx] le one F)
    (short : Γ ⊢[PRAAx] le (num 8*h) y) (hxlo : Γ ⊢[PRAAx] le d (num 4*x))
    (hxhi : Γ ⊢[PRAAx] le (num 16*x) (num 9*d)) (ht : Γ ⊢[PRAAx] le x (two*d))
    (cut : Γ ⊢[PRAAx] le ((num 16*L)*x) ((num 8*L+one)*d))
    (hdyadic : Γ ⊢[PRAAx] le y (unit L)) (hsquare : Γ ⊢[PRAAx] le y (B*B))
    (hph : Γ ⊢[PRAAx] le (num 8*ad a b) (d*y)) (base : Γ ⊢[PRAAx] lower (point x d a b) A F) :
    let U := unit p
    let Y := y+h
    let E := num 128*pw Y (num 3)*(U+two)+num 144*B*h*y*U
    Γ ⊢[PRAAx] bounded (kernel p y h x d a b)
      ((two*B*(U+two)*F)*(num 60*U*h)+E*F) ((num 60*U*U*h)*A) := by
  intro U Y E
  let K := num 120*d+num 81*ad a b
  let M := B*h*K*(U+two)*U+d*E
  let V := num 64*d*(U*U)
  let T := (h*A)*K
  let Q := F*(num 128*d)
  let D := (num 60*U*U*h)*A
  let R := (two*B*(U+two)*F)*(num 60*U*h)+E*F
  have hU : Γ ⊢[PRAAx] le one U := unit_positive p
  have h120 : Γ ⊢[PRAAx] le one (num 120*d) := positive_product _ _ (Common.one_le_succ (num 119)) hd
  have hK : Γ ⊢[PRAAx] le one K := le_trans h120 (le_add_right _ _)
  have hT : Γ ⊢[PRAAx] le one T := positive_product _ _ (positive_product _ _ hh hA) hK
  have hV : Γ ⊢[PRAAx] le one V := positive_product _ _
    (positive_product _ _ (Common.one_le_succ (num 63)) hd) (positive_product _ _ hU hU)
  have hQ : Γ ⊢[PRAAx] le one Q := positive_product _ _ hF (positive_product _ _ (Common.one_le_succ (num 127)) hd)
  have hD : Γ ⊢[PRAAx] le one D := positive_product _ _ (positive_product _ _ (positive_product _ _
    (positive_product _ _ (Common.one_le_succ (num 59)) hU) hU) hh) hA
  have den : Γ ⊢[PRAAx] lower (kernelDenominator h x d a b) T Q :=
    kernel_denominator_first_power h x d a b A F hd hF hxlo base
  have numerator : Γ ⊢[PRAAx] bounded (qsub (powerSample p Y x d a b) (powerSample p y x d a b)) M V :=
    numerator_difference_bound p x d a b y h L B hd hy hL short hxhi ht cut hdyadic hsquare hph
  have product : Γ ⊢[PRAAx] bounded (kernel p y h x d a b) (M*Q) (V*T) :=
    bounded_product _ _ _ _ _ _ hV hT numerator (inverse_bound _ T Q hT hQ den)
  have pad : Γ ⊢[PRAAx] le ((num 120*d)*(num 64*d*(U*U)*(h*A)*(E*F)))
      (K*(num 64*d*(U*U)*(h*A)*(E*F))) :=
    mul_le_mul_right _ (le_add_right (num 120*d) (num 81*ad a b))
  refine bounded_radius_mono _ _ _ _ _ (positive_product _ _ hV hT) hD ?_ product
  let common := (B*h*K*(U+two)*U*Q)*D
  exact le_congr (by dsimp only [M,Q,D,common]; ipra_ring)
    (by dsimp only [R,V,T,Q,D,common]; ipra_ring) (add_le_add_left common pad)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCrossedRootFirstPower
