import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Taylor.PrincipalTaylorActiveRadius
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Nonprincipal.Outer.NonprincipalOuterGainDyadicRate
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Nonprincipal.Taylor.NonprincipalTaylorWideWeight

/-! A faster absolute estimate for each literal Taylor weight at the
active mesh queries of the original principal report. -/

set_option autoImplicit false
set_option maxHeartbeats 130000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalTaylorActiveWeight

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (bounded_radius_mono unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint radius_represents)
open GaussianRationalHorner (canonical canonical_pair canonical_unique ofGaussian_canonical qmul)
open GaussianRationalMetric (bounded)
open GaussianRationalPowerAlgebra (power_product qmul_commutative)
open GaussianRationalReciprocal (power bounded_power bounded_product_one_left bound_congr)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReciprocalHorner (qmul_associative)
open GammaEulerConstantName (mesh mesh_positive)
open NonprincipalOuterExponentialStep (outerScaleAt)
open NonprincipalOuterGainDyadicRate (gain_bound_at blockWidth denominator_positive_at)
open NonprincipalOuterTaylorWeight (report_scaled_weight_bound_at)
open NonprincipalTaylorWeightBounds (weight)
open NonprincipalTaylorWideWeight (scaledWeight)
open PrincipalTaylorActiveRadius (centered_vertex_quarter_gap)
open QuadraticRightBoxGrid (centeredVertex)
open QuarticTaylorBudgets (anchor_positive)
open QuarticTaylorCoefficientProgram (anchor)
open RationalCubeMidpoint (fraction fraction_represents)
open RationalGaussianEmbedding (embed_canonical embed_from_representation)
open RationalNormalForm (normalize_well_formed)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def quarterScale (J : PTm n) : PTm n := outerScaleAt (num 3) (pred (anchor J))

/-- The unsigned bound for the signed, original harmonic weight at
radius `A-1/4` has a ninefold dyadic cutoff exponent. -/
theorem quarter_weight (p J j N s : PTm n) (hN : Γ ⊢[PRAAx] le (unit (num 9*s)) N) :
    Γ ⊢[PRAAx] bounded (scaledWeight p (anchor J) j N (quarterScale J)) one (unit s) := by
  let Q := mesh p
  have hN₁ := le_trans (unit_positive (Γ := Γ) (num 9*s)) hN
  have base : Γ ⊢[PRAAx] blockWidth 3 ≐ (num 9 : PTm n) := by
    change Γ ⊢[PRAAx] succ (two*succ (num 3)) ≐ num 9
    ipra_ring
  have pay := gain_bound_at 3 Q s N (mesh_positive p)
    (le_congr (congrAp2 powF (congrMul base.eqSymm (.eqRefl s)) (.eqRefl two)) (.eqRefl _) hN)
  exact bounded_radius_mono _ _ _ _ _ (denominator_positive_at 3 Q N) (unit_positive s)
    (le_congr (mul_comm _ _) (one_mul _).eqSymm pay) (report_scaled_weight_bound_at 3 p J j N hN₁)

theorem radius_read (J : PTm n) :
    Γ ⊢[PRAAx] radiusPoint (monus (num 4*anchor J) one) (num 4) ≐ quarterScale J := by
  let A := anchor J
  let a := pred A
  let P := monus (num 4*A) one
  let c := num 4*a+num 3
  have h4 : Γ ⊢[PRAAx] le one (num 4 : PTm n) := Common.one_le_succ (num 3)
  have aEq : Γ ⊢[PRAAx] A ≐ succ a := Common.pos_of_one_le (anchor_positive J)
  have eq : Γ ⊢[PRAAx] P ≐ c := Common.monus_of_eq
    ((congrMul (.eqRefl (num 4)) aEq).eqTrans (by dsimp only [c]; ipra_ring))
  have e := GaussianDominantPairAlgebra.radius_congr eq (.eqRefl (num 4))
  exact e.eqTrans (canonical_unique _ _ _ _ (ofGaussian_canonical _ _ h4) (embed_canonical _) h4
    (radius_represents c (num 4) h4)
    (embed_from_representation _ _ _ (fraction_represents c (num 4) h4)))

private theorem active_ratio (J z : PTm n) (hc : Γ ⊢[PRAAx] canonical z)
    (hz : Γ ⊢[PRAAx] bounded z (monus (num 4*anchor J) one) (num 4)) :
    let R := monus (num 4*anchor J) one
    let u := GaussianRationalTravelScaling.ratio R (num 4) z
    Γ ⊢[PRAAx] (qmul u (quarterScale J) ≐ z) ⋏ bounded u one one := by
  let R := monus (num 4*anchor J) one
  let v := GaussianRationalTravelScaling.inverse R (num 4)
  let w := radiusPoint R (num 4)
  let u := GaussianRationalTravelScaling.ratio R (num 4) z
  have h4 : Γ ⊢[PRAAx] le one (num 4 : PTm n) := Common.one_le_succ (num 3)
  have hR : Γ ⊢[PRAAx] le one R := by
    have cut : Γ ⊢[PRAAx] lt one (num 4*anchor J) := le_trans
      (le_of_eq_add (d := num 2) (by ipra_ring))
      (le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left (num 4) (anchor_positive J)))
    exact Common.one_le_monus_of_lt _ _ cut
  have inverse := GaussianRationalTravelScaling.inverse_radius R (num 4) hR h4
  have roundtrip := GaussianRationalInvertibleNorm.qmul_roundtrip w v z
    ((qmul_commutative v w).eqSymm.eqTrans inverse) hc
  have readback := (qmul_congr (.eqRefl u) (radius_read J).eqSymm).eqTrans
    ((qmul_commutative u w).eqTrans roundtrip)
  have prod := GaussianRationalReciprocal.bounded_product v z (num 4) R R (num 4) hR h4
    (GaussianDominantPairAlgebra.radius_bounded (num 4) R hR) hz
  have pair := GaussianRationalHorner.positive_product _ _ hR h4
  exact .andI readback (bounded_radius_mono _ _ _ _ _ pair (le_refl one)
    (le_congr (by ipra_ring) (by ipra_ring) (le_refl (R*num 4))) prod)

/-- The same rate applies to the actual power of the complex vertex,
not only the real radius used for its majorant. -/
theorem vertex_weight (p J S H i j d N s : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hl : Γ ⊢[PRAAx] le S (two*i))
    (hr : Γ ⊢[PRAAx] le i (num 4*S)) (hj : Γ ⊢[PRAAx] le j (two*(H*S)))
    (hH : Γ ⊢[PRAAx] le H (J+num 8)) (hN : Γ ⊢[PRAAx] le (unit (num 9*s)) N) :
    Γ ⊢[PRAAx] bounded (scaledWeight p (anchor J) d N (centeredVertex J S H i j)) one (unit s) := by
  let R := monus (num 4*anchor J) one
  let z := centeredVertex J S H i j
  let u := GaussianRationalTravelScaling.ratio R (num 4) z
  let w := quarterScale J
  let v := power u d
  let f := weight p (anchor J) d N
  have hc : Γ ⊢[PRAAx] canonical z := canonical_pair _ _ (normalize_well_formed _ _ hS) (normalize_well_formed _ _ hS)
  have h := active_ratio J z hc (centered_vertex_quarter_gap J S H i j hS hl hr hj hH)
  have small := bound_congr (.eqRefl v) (pw_base_one d) (pw_base_one d)
    (bounded_power u one one d (le_refl one) h.andE₂)
  have power_eq := (congrAp2 GaussianRationalReciprocal.powerF (.eqRefl d) h.andE₁.eqSymm).eqTrans (power_product u w d)
  have read : Γ ⊢[PRAAx] qmul v (qmul (power w d) f) ≐ scaledWeight p (anchor J) d N z :=
    (qmul_associative _ _ _).eqSymm.eqTrans (qmul_congr power_eq.eqSymm (.eqRefl f))
  exact bound_congr read (one_mul one) (.eqRefl _) (bounded_product_one_left (unit_positive s)
    small (quarter_weight p J d N s hN))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalTaylorActiveWeight
