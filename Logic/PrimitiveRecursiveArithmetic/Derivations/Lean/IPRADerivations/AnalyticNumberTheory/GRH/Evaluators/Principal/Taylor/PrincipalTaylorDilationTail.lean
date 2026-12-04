import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Taylor.PrincipalTaylorCommonFold
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.RetainedTaylorWideCutoffTail

/-! A radial comparison of the principal Taylor cutoff uses the
ratio of two nearby radii. The original full query is recovered
exactly after contracting to the inverse-square weight disk. -/

set_option autoImplicit false
set_option maxHeartbeats 140000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalTaylorDilationTail

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianDominantPairAlgebra (radiusPoint radius_bounded)
open GaussianRationalHorner (canonical qmul qmul_canonical positive_product)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_triangle_same distance_symmetric)
open GaussianRationalReciprocal (bounded_power bounded_product bounded_product_one_left bound_congr power powerF)
open GaussianRationalPowerAlgebra (qmul_commutative power_product)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalRoundedPower (distance_mul_left)
open GaussianReciprocalHorner (qmul_associative)
open GaussianCoefficientNameBounds (bounded_radius_mono)
open PrincipalTaylorCommonClock (unit_rows)
open PrincipalTaylorCommonHead (coefficient_eq unitTable)
open PrincipalTaylorCoefficientProgram (coefficient)
open PrincipalTaylorPoleCorrection (boundaryCoefficient mean mean_bounded)
open NonprincipalTaylorWideWeight (radiusNumerator scaled_weight_inverse_square)
open RetainedTaylorWideCutoffTail (weighted_coefficient_cutoff_distance)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def contracted (A V z : PTm n) : PTm n := qmul (radiusPoint A V) z
def stretch (A V : PTm n) : PTm n := radiusPoint V A

private theorem contraction (A V z : PTm n) (hV : Γ ⊢[PRAAx] le one V)
    (hz : Γ ⊢[PRAAx] bounded z V one) :
    Γ ⊢[PRAAx] bounded (contracted A V z) (radiusNumerator A) (num 128) := by
  have hp := bounded_product _ _ _ _ _ _ hV (le_refl one) (radius_bounded A V hV) hz
  have hV' : Γ ⊢[PRAAx] le one (V*one) := positive_product _ _ hV (le_refl _)
  have h128 : Γ ⊢[PRAAx] le one (num 128 : PTm n) := Common.one_le_succ (num 127)
  refine bounded_radius_mono _ _ _ _ _ hV' h128 ?_ hp
  unfold radiusNumerator
  exact le_of_eq_add (d := V*num 127) (by ipra_ring)

private theorem dilation (A V z : PTm n) (hA : Γ ⊢[PRAAx] le one A) (hV : Γ ⊢[PRAAx] le one V)
    (hc : Γ ⊢[PRAAx] canonical z) :
    Γ ⊢[PRAAx] qmul (stretch A V) (contracted A V z) ≐ z := by
  apply GaussianRationalInvertibleNorm.qmul_roundtrip _ _ _ ?_ hc
  exact (qmul_commutative _ _).eqTrans (GaussianRationalTravelScaling.inverse_radius V A hV hA)

private theorem power_ratio_mono (A V j d : PTm n) (hAV : Γ ⊢[PRAAx] le A V) (hjd : Γ ⊢[PRAAx] le j d) :
    Γ ⊢[PRAAx] le (pw V j*pw A d) (pw V d*pw A j) := by
  let D := monus d j
  have e := eq_add_of_le hjd
  have a := (congrAp2 powF e (.eqRefl A)).eqTrans (pw_add A j D)
  have v := (congrAp2 powF e (.eqRefl V)).eqTrans (pw_add V j D)
  exact le_congr ((by ipra_ring : Γ ⊢[PRAAx] pw A j*pw V j*pw A D ≐ pw V j*(pw A j*pw A D)).eqTrans
      (congrMul (.eqRefl _) a.eqSymm))
    ((by ipra_ring : Γ ⊢[PRAAx] pw A j*pw V j*pw V D ≐ pw V j*pw V D*pw A j).eqTrans
      (congrMul v.eqSymm (.eqRefl _)))
    (mul_le_mul_left (pw A j*pw V j) (pw_le_pw D hAV))

private theorem stretch_distance (A V z j d X Y R H : PTm n)
    (hA : Γ ⊢[PRAAx] le one A) (hAV : Γ ⊢[PRAAx] le A V)
    (hc : Γ ⊢[PRAAx] canonical z) (hjd : Γ ⊢[PRAAx] le j d) (hH : Γ ⊢[PRAAx] le one H)
    (h : Γ ⊢[PRAAx] distanceBounded (qmul (power (contracted A V z) j) X)
      (qmul (power (contracted A V z) j) Y) R H) :
    Γ ⊢[PRAAx] distanceBounded (qmul (power z j) X) (qmul (power z j) Y)
      (R*pw V d) (H*pw A d) := by
  let r := stretch A V
  let x := contracted A V z
  have p : Γ ⊢[PRAAx] power z j ≐ qmul (power r j) (power x j) :=
    (congrAp2 powerF (.eqRefl j) (dilation A V z hA (le_trans hA hAV) hc).eqSymm).eqTrans (power_product r x j)
  have key (W : PTm n) : Γ ⊢[PRAAx] qmul (power r j) (qmul (power x j) W) ≐ qmul (power z j) W :=
    (qmul_associative _ _ _).eqSymm.eqTrans (qmul_congr p.eqSymm (.eqRefl _))
  have hj := pw_one_le hA j
  have hd := pw_one_le hA d
  have hr := bounded_power r V A j hA (radius_bounded V A hA)
  have raw := distance_mul_left hj hH hr h
  have hdH := positive_product _ _ hH hd
  have hjH := positive_product _ _ hj hH
  refine distance_congr (key X) (key Y) (.eqRefl _) (.eqRefl _)
    (distance_radius_mono _ _ _ _ _ _ hjH hdH ?_ raw)
  exact le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_left (R*H) (power_ratio_mono A V j d hAV hjd))

/-- At any report query of radius at most V, shortening an actual
principal coefficient costs only the power of the nearby ratio V/A. -/
theorem head_degree_distance (q H L p A V j d z : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hH : Γ ⊢[PRAAx] le one H)
    (hA : Γ ⊢[PRAAx] le one A) (hAV : Γ ⊢[PRAAx] le A V)
    (hc : Γ ⊢[PRAAx] canonical z) (hz : Γ ⊢[PRAAx] bounded z V one)
    (hjd : Γ ⊢[PRAAx] le j d) :
    Γ ⊢[PRAAx] distanceBounded
      (qmul (power z j) (coefficient (H+L) p q (succ A+two) j))
      (qmul (power z j) (coefficient H p q (succ A+two) j)) (pw V d) (H*pw A d) := by
  let x := contracted A V z
  let a := succ A+two
  have hq' := Common.pos_of_one_le hq
  have raw := weighted_coefficient_cutoff_distance (unitTable q) q H L p A j one x hq' hH
    (unit_rows q) (qmul_canonical _ _) (contraction A V z (le_trans hA hAV) hz)
  have narrow := distance_congr (qmul_congr (.eqRefl _) (coefficient_eq q (H+L) p a j hq'))
    (qmul_congr (.eqRefl _) (coefficient_eq q H p a j hq')) (.eqRefl _) (.eqRefl _) raw
  exact distance_congr (.eqRefl _) (.eqRefl _) (one_mul _) (.eqRefl _)
    (stretch_distance A V z j d _ _ one H hA hAV hc hjd hH narrow)

private theorem narrow_boundary_bound (q N H p A j x : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hH : Γ ⊢[PRAAx] le one H) (hN : Γ ⊢[PRAAx] le H N)
    (hx : Γ ⊢[PRAAx] canonical x) (hr : Γ ⊢[PRAAx] bounded x (radiusNumerator A) (num 128)) :
    Γ ⊢[PRAAx] bounded (qmul (power x j) (boundaryCoefficient q N p (succ A+two) j)) one H := by
  have hN' := le_trans hH hN
  have hNN := positive_product _ _ hN' hN'
  have row := scaled_weight_inverse_square p A j N x hN' hx hr
  have first := bounded_product_one_left hNN (radius_bounded N one (le_refl one)) row
  have second := bounded_product_one_left hNN (mean_bounded q hq) first
  let W := NonprincipalTaylorWeightBounds.weight p (succ A+two) j N
  let Z := power x j
  let M := mean q
  let T := radiusPoint N one
  have pair_swap (a b c : PTm n) : Γ ⊢[PRAAx] qmul a (qmul b c) ≐ qmul b (qmul a c) :=
    (qmul_associative _ _ _).eqSymm.eqTrans
      ((qmul_congr (qmul_commutative _ _) (.eqRefl _)).eqTrans (qmul_associative _ _ _))
  have e : Γ ⊢[PRAAx] qmul Z (boundaryCoefficient q N p (succ A+two) j) ≐ qmul M (qmul T (qmul Z W)) :=
    (pair_swap Z M (qmul T W)).eqTrans (qmul_congr (.eqRefl M) (pair_swap Z T W))
  exact bounded_radius_mono _ _ _ _ _ hNN hH
    (le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_right N hN)) (bound_congr e.eqSymm (.eqRefl _) (.eqRefl _) second)

theorem boundary_degree_distance (q H L p A V j d z : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hH : Γ ⊢[PRAAx] le one H)
    (hA : Γ ⊢[PRAAx] le one A) (hAV : Γ ⊢[PRAAx] le A V)
    (hc : Γ ⊢[PRAAx] canonical z) (hz : Γ ⊢[PRAAx] bounded z V one)
    (hjd : Γ ⊢[PRAAx] le j d) :
    Γ ⊢[PRAAx] distanceBounded
      (qmul (power z j) (boundaryCoefficient q (H+L) p (succ A+two) j))
      (qmul (power z j) (boundaryCoefficient q H p (succ A+two) j)) (two*pw V d) (H*pw A d) := by
  let x := contracted A V z
  have radius := contraction A V z (le_trans hA hAV) hz
  have hc' : Γ ⊢[PRAAx] canonical x := qmul_canonical _ _
  have hp := narrow_boundary_bound q (H+L) H p A j x hq hH (le_add_right _ _) hc' radius
  have hq' := narrow_boundary_bound q H H p A j x hq hH (le_refl _) hc' radius
  have a := (GaussianReconstructionRoots.distance_zero_iff _ _ _ hH).iffMpr hp
  have b := distance_symmetric _ _ _ _ hH ((GaussianReconstructionRoots.distance_zero_iff _ _ _ hH).iffMpr hq')
  exact stretch_distance A V z j d _ _ two H hA hAV hc hjd hH
    (distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
      (distance_triangle_same _ _ _ one one H hH a b))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalTaylorDilationTail
