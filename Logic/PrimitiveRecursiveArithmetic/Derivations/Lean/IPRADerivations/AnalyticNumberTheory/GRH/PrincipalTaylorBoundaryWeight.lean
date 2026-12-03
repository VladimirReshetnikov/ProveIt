import IPRADerivations.Analysis.RationalArithmetic.Powers.PowerIncrement
import IPRADerivations.Analysis.Euler.Integration.Incomplete.IntegerValues.GaussianEulerIncompleteFactorialDenominator

/-! The original rational anchor power has a quadratic boundary
increment after removing its linear term. -/

set_option autoImplicit false
set_option maxHeartbeats 180000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalTaylorBoundaryWeight

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianDominantPairAlgebra (radiusPoint radius_bounded radius_congr)
open GaussianRationalHorner (ofGaussian_canonical positive_product qadd)
open GaussianRationalMetric (bounded qsub)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalSyntheticDivision (qadd_sub_cancel qadd_congr qsub_congr)
open GaussianEulerIncompleteFactorialDenominator (radius_add_same radius_rescale)
open PowerIncrement (kd kd_le power_second)

variable {n : ℕ} {Γ : List (Fm PTm n)}

local notation "𝔞" t:max => Groth.ι (LeanProofs.IPRA.Q.mk Γ t)

def bareBoundary (A N : PTm n) : PTm n := radiusPoint N (pw N A)

private theorem anchor_boundary (N i : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] bareBoundary (succ (succ i)) N ≐ radiusPoint one (pw N (succ i)) :=
  (radius_congr (one_mul N).eqSymm (pw_succ N (succ i))).eqTrans
    (radius_rescale one (pw N (succ i)) N (pw_one_le hN _) hN)

private theorem second_numerator (N i : PTm n) :
    let Y := succ N
    let m := succ i
    Γ ⊢[PRAAx] pw N (succ m)+m*pw Y m ≐ N*pw Y m+(N*kd N Y i+m*pw Y i) := by
  let Y := succ N
  let m := succ i
  let K := kd N Y i
  have raw : Γ ⊢[PRAAx] pw N m+m*pw Y i ≐ pw Y m+K := by
    have e := natEq (power_second (Γ := Γ) N Y i)
    dsimp only [Y,m,K] at e ⊢
    ipra_lc e
  have pn := natEq (pw_succ (Γ := Γ) N m)
  have py := natEq (pw_succ (Γ := Γ) Y i)
  have e := natEq raw
  have delta := natEq (succ_eq_add_one (Γ := Γ) N)
  change Γ ⊢[PRAAx] pw N (succ m)+m*pw Y m ≐ N*pw Y m+(N*K+m*pw Y i)
  dsimp only [Y,m,K] at pn py e ⊢
  ipra_lc pn + 𝔞 (succ i) * py + 𝔞 N * e + 𝔞 (succ i) * 𝔞 (pw (succ N) i) * delta

/-- The linear correction for the reciprocal anchor boundary leaves
at most A² over the original reciprocal power and one additional
factor of the row index. -/
theorem boundary_weight_error (N i : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    let A := succ (succ i)
    let m := succ i
    Γ ⊢[PRAAx] bounded
      (qsub (qadd (bareBoundary A (succ N)) (radiusPoint m (pw N A))) (bareBoundary A N))
      (m*m) (succ N*pw N A) := by
  let Y := succ N
  let m := succ i
  let A := succ m
  let X := pw N A
  let T := pw Y m
  let K := kd N Y i
  let E := N*K+m*pw Y i
  let D := T*X
  let B := Y*X
  let R := radiusPoint E D
  have hY : Γ ⊢[PRAAx] le one Y := Common.one_le_succ N
  have hX := pw_one_le hN A
  have hT := pw_one_le hY m
  have hD := positive_product _ _ hT hX
  have hB := positive_product _ _ hY hX
  have left : Γ ⊢[PRAAx] bareBoundary A Y ≐ radiusPoint X D :=
    (anchor_boundary Y i hY).eqTrans ((radius_rescale one T X hT hX).eqSymm.eqTrans
      (radius_congr (one_mul _) (.eqRefl _)))
  have linear : Γ ⊢[PRAAx] radiusPoint m X ≐ radiusPoint (m*T) D :=
    (radius_rescale m X T hX hT).eqSymm.eqTrans (radius_congr (.eqRefl _) (mul_comm _ _))
  have right : Γ ⊢[PRAAx] bareBoundary A N ≐ radiusPoint (N*T) D :=
    (radius_rescale N X T hX hT).eqSymm.eqTrans (radius_congr (.eqRefl _) (mul_comm _ _))
  have join : Γ ⊢[PRAAx] qadd (bareBoundary A Y) (radiusPoint m X) ≐ qadd (bareBoundary A N) R :=
    (qadd_congr left linear).eqTrans ((radius_add_same X (m*T) D hD).eqTrans
      ((radius_congr (second_numerator N i) (.eqRefl _)).eqTrans
        ((radius_add_same (N*T) E D hD).eqSymm.eqTrans (qadd_congr right.eqSymm (.eqRefl _)))))
  have code : Γ ⊢[PRAAx] qsub (qadd (bareBoundary A Y) (radiusPoint m X)) (bareBoundary A N) ≐ R :=
    (qsub_congr join (.eqRefl _)).eqTrans (qadd_sub_cancel _ _ (ofGaussian_canonical _ _ hD))
  have kd_order : Γ ⊢[PRAAx] le (N*K) (i*m*pw Y i) :=
    le_trans (mul_le_mul_right K (le_of_eq_add (d := Y+one) (by dsimp only [Y]; ipra_ring)))
      (kd_le i (le_succ_self N) (le_refl Y))
  have budget : Γ ⊢[PRAAx] le E (m*m*pw Y i) :=
    le_congr (.eqRefl _) (by dsimp only [m]; ipra_ring)
      (add_le_add_right (m*pw Y i) kd_order)
  have pay : Γ ⊢[PRAAx] le (E*B) (m*m*D) :=
    le_congr (.eqRefl _) ((by dsimp only [B]; ipra_ring :
      Γ ⊢[PRAAx] m*m*pw Y i*B ≐ m*m*((pw Y i*Y)*X)).eqTrans
      (congrMul (.eqRefl _) (congrMul (pw_succ Y i).eqSymm (.eqRefl _))))
      (mul_le_mul_right B budget)
  exact bound_congr code.eqSymm (.eqRefl _) (.eqRefl _)
    (GaussianCoefficientNameBounds.bounded_radius_mono _ _ _ _ _ hD hB pay (radius_bounded E D hD))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalTaylorBoundaryWeight
