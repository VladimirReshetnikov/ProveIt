import IPRADerivations.AnalyticNumberTheory.GRH.RetainedRightPerronRamp
import IPRADerivations.AnalyticNumberTheory.GRH.RetainedHorizontalContourGeometry
import IPRADerivations.Analysis.Series.ReciprocalSquares.GaussianScaledReciprocalSquareInterval
import IPRADerivations.Analysis.Beta.EulerProducts.GaussianEulerBetaProductValue

/-! Reciprocal-square decay of the original scalar Perron mesh away
from ordinate zero, with a finite tail bound on its positive side. -/

set_option autoImplicit false
set_option maxHeartbeats 440000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRightPerronTail

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Probability.Variance (ad)
open GaussianRationalHorner (qadd qmul positive_product)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (reciprocal bounded_product bounded_product_one bound_congr)
open GaussianRationalLowerBounds (lower lower_congr product_lower inverse_bound)
open GaussianRationalNaturalScale (naturalPoint natScale natScale_as_product)
open GaussianNamedNaturalScale (natural_point_bound)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianRationalFiniteSum (sum)
open GaussianScaledReciprocalSquareInterval (rows tail_bound)
open RetainedRightContourRootSum (rightPoint mesh_point_succ kernelDenominator)
open RetainedRightContourKernelError (contour_step_bound)
open RetainedHorizontalContourGeometry (point_im_lower)
open RetainedRightPerronRamp (cutoffCell cutoffBody cutoffData subst_cutoffData cutoff_body_at)
open ComplexQuarticVariation (weightedPhase weighted_phase_bound)
open RetainedPrimePowerEulerName (clock)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- At large ordinate, the literal right kernel denominator has the
inverse-square lower bound even though the mesh denominator is unchanged. -/
theorem right_denominator_height_lower (h S H j : PTm n) (hS : Γ ⊢[PRAAx] le one S) :
    let a := ad j (S*H)
    Γ ⊢[PRAAx] lower (kernelDenominator h S H j) (h*(a*a)) (S*S) := by
  let a := ad j (S*H)
  let z := rightPoint S H j
  let w := qadd z (naturalPoint one)
  have hz : Γ ⊢[PRAAx] lower z a S := point_im_lower (two*S) S j (S*H) hS
  have hw : Γ ⊢[PRAAx] lower w a S :=
    lower_congr (mesh_point_succ two S H j hS).eqSymm (.eqRefl _) (.eqRefl _)
      (point_im_lower ((succ two)*S) S j (S*H) hS)
  have x := product_lower _ z _ one _ S (le_refl one) hS
    (GaussianEulerBetaProductValue.natural_point_lower h) hz
  have y := product_lower _ w _ (one*S) _ S (positive_product _ _ (le_refl one) hS) hS x hw
  exact lower_congr (.eqRefl _) (by dsimp only [a]; ipra_ring) (congrMul (one_mul S) (.eqRefl S)) y

private theorem negative_power_bound (s S H j N : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] bounded (weightedPhase (clock s) (clock s) two one j (S*H) S N) (num 3) (pw N two) := by
  have hw := RawCharacterRightStripTail.square_weight (clock s) two one N (le_refl one)
    (le_congr (Common.mul_one_right two).eqSymm (.eqRefl _) (le_refl two)) hN
  exact bounded_radius_mono _ _ _ _ _ (unit_positive _) (pw_one_le hN _)
    (le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_left (num 3) hw))
    (weighted_phase_bound (clock s) (clock s) two one j (S*H) S N (.andI hN hS))

/-- The exact cell of a single-cutoff scalar observation decays with
both the Euler index and the original absolute ordinate. -/
theorem cutoff_cell_height_bound (p s B h S H j N : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hh : Γ ⊢[PRAAx] le one h)
    (hS : Γ ⊢[PRAAx] le one S) (hN : Γ ⊢[PRAAx] le one N)
    (ha : Γ ⊢[PRAAx] le one (ad j (S*H))) :
    let a := ad j (S*H)
    Γ ⊢[PRAAx] bounded (cutoffCell p s B h S H j N)
      (num 9*pw B (num 3)*S) ((h*pw N two)*(a*a)) := by
  let a := ad j (S*H)
  let D := h*(a*a)
  let P := pw N two
  let G := pw B (num 3)
  have hD : Γ ⊢[PRAAx] le one D := positive_product _ _ hh (positive_product _ _ ha ha)
  have hSS := positive_product _ _ hS hS
  have hP : Γ ⊢[PRAAx] le one P := pw_one_le hN _
  have numer := bound_congr (natScale_as_product G _).eqSymm (.eqRefl _) (.eqRefl _)
    (bounded_product_one (natural_point_bound G)
      (ComplexPhaseMagnitude.sample_bound_three p B (S*H) j S (.andI hB hS)))
  have inv := inverse_bound _ _ _ hD hSS (right_denominator_height_lower h S H j hS)
  have wd : Γ ⊢[PRAAx] le one (S*(one*D)) := positive_product _ _ hS (positive_product _ _ (le_refl one) hD)
  have ker := bounded_product _ _ _ _ _ _ (le_refl one) hD numer inv
  have w := bounded_product _ _ _ _ _ _ hS (positive_product _ _ (le_refl one) hD) (contour_step_bound S hS) ker
  have both := bounded_product _ _ _ _ _ _ wd hP w (negative_power_bound s S H j N hS hN)
  have hTarget : Γ ⊢[PRAAx] le one ((h*P)*(a*a)) :=
    positive_product _ _ (positive_product _ _ hh hP) (positive_product _ _ ha ha)
  exact bounded_radius_mono _ _ _ _ _ (positive_product _ _ wd hP) hTarget
    (le_of_eq_add (d := zero) (by dsimp only [D,G,P,a]; ipra_ring)) both

/-- Sum the actual single-cutoff cells from the first row strictly above
height `T/S` on the positive ordinate axis. -/
def positiveTail (p s B h S H T N r : PTm n) : PTm n :=
  sum cutoffBody r (cutoffData p s B h S H (S*H+succ T) N)

private theorem positive_offset (S H T i : PTm n) :
    Γ ⊢[PRAAx] ad ((S*H+succ T)+i) (S*H) ≐ succ (T+i) := by
  let d := succ (T+i)
  have e : Γ ⊢[PRAAx] (S*H+succ T)+i ≐ d+S*H := by dsimp only [d]; ipra_ring
  have left := (congrMonus e (.eqRefl (S*H))).eqTrans (add_monus d (S*H))
  have right : Γ ⊢[PRAAx] monus (S*H) ((S*H+succ T)+i) ≐ zero :=
    (le_trans (le_add_right (S*H) (succ T)) (le_add_right _ _)).eqTrans (.eqRefl zero)
  exact (congrAdd left right).eqTrans (add_zero d)

/-- A literal upper-tail bound, already summed in iPRA on the original
mesh. At `T = S*height`, the numerator's S cancels the mesh scale. -/
theorem positive_tail_bound (p s B h S H T N r : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hh : Γ ⊢[PRAAx] le one h)
    (hS : Γ ⊢[PRAAx] le one S) (hN : Γ ⊢[PRAAx] le one N) (hT : Γ ⊢[PRAAx] le one T) :
    Γ ⊢[PRAAx] bounded (positiveTail p s B h S H T N r)
      (num 9*pw B (num 3)*S) ((h*pw N two)*T) := by
  let C := num 9*pw B (num 3)*S
  let D := h*pw N two
  let x := cutoffData p s B h S H (S*H+succ T) N
  refine tail_bound cutoffBody T r C D x hT (positive_product _ _ hh (pw_one_le hN _)) (.allI ?_)
  let sh (z : PTm n) := Syn.shift z
  let Δ := Γ.map Fm.shift
  let i : PTm (n+1) := var 0
  let j := (sh S*sh H+succ (sh T))+i
  let a := ad j (sh S*sh H)
  let k := succ (sh T+i)
  have e : Δ ⊢[PRAAx] a ≐ k := positive_offset (sh S) (sh H) (sh T) i
  have ha : Δ ⊢[PRAAx] le one a := le_congr (.eqRefl _) e.eqSymm (Common.one_le_succ (sh T+i))
  have row := cutoff_cell_height_bound (sh p) (sh s) (sh B) (sh h) (sh S) (sh H) j (sh N)
    (Order.shift_one_le hB) (Order.shift_one_le hh) (Order.shift_one_le hS) (Order.shift_one_le hN) ha
  have read := cutoff_body_at (Γ := Δ) (sh p) (sh s) (sh B) (sh h) (sh S) (sh H)
    (sh S*sh H+succ (sh T)) (sh N) i
  simpa only [rows,C,D,x,sh,Syn.shift,Δ,i,k,j,a,subst_cutoffData,PTm.subst_mul,PTm.subst_add,PTm.subst_succ,
    PTm.subst_num,pw,subst_ap2,two,one,PTm.subst_zero] using
    bound_congr read.eqSymm (.eqRefl _) (congrMul (.eqRefl _) (congrMul e e)) row

/-- The upper tail past the integer height T is bounded independently of the mesh. -/
theorem positive_tail_at_height (p s B h S H T N r : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hh : Γ ⊢[PRAAx] le one h)
    (hS : Γ ⊢[PRAAx] le one S) (hN : Γ ⊢[PRAAx] le one N) (hT : Γ ⊢[PRAAx] le one T) :
    Γ ⊢[PRAAx] bounded (positiveTail p s B h S H (S*T) N r)
      (num 9*pw B (num 3)) ((h*pw N two)*T) := by
  have base := positive_product _ _ hh (pw_one_le hN two)
  have st := positive_product _ _ hS hT
  exact bounded_radius_mono _ _ _ _ _ (positive_product _ _ base st) (positive_product _ _ base hT)
    (le_of_eq_add (d := zero) (by ipra_ring)) (positive_tail_bound p s B h S H (S*T) N r hB hh hS hN st)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRightPerronTail
