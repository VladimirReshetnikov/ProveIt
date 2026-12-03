import IPRADerivations.Analysis.Exponential.Estimates.GaussianExponentialRationalRadiusTail
import IPRADerivations.Analysis.Exponential.Estimates.Lipschitz.GaussianRationalUniformExponentialLipschitz

/-! # A linear dyadic cutoff for the original scalar exponential -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianExponentialLinearCutoff

open_ipra
open GaussianRationalExponentialTail (scalarPrefix)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianExponentialDiskMajorant (numerator numerator_succ)
open GaussianRationalUniformExponentialLipschitz (numerator_upper)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono_den)
open GaussianRationalPolynomialExponential (scalarBody scalarSum)
open Products (fact)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- A single positive factorial term is no larger than the full bound
3^R, independent of the term's degree. -/
theorem term_le (R i : PTm n) : Γ ⊢[PRAAx]
    le (pw R (succ i)) (pw (num 3) R*fact (succ i)) := by
  let s := succ (succ i)
  have first : Γ ⊢[PRAAx] le (pw R (succ i)*s) (numerator R (succ i)) :=
    le_congr (.eqRefl _) (numerator_succ R i).eqSymm (mul_le_mul_right s (le_add_left _ _))
  have upper := le_trans first (numerator_upper R (succ i))
  exact Common.mul_cancel_le (Common.one_le_succ _)
    (le_congr (mul_comm _ _) ((congrMul (.eqRefl _) (fact_succ (succ i) zero)).eqTrans (by ipra_ring)) upper)

/-- Number of retained terms sufficient for dyadic precision p at radius R. -/
def cutoff (R p : PTm n) : PTm n := succ (two*R)+(succ (two*R)+p)
ipra_subst cutoff

/-- The actual exponential prefixes at the linear cutoff and any later
cutoff differ by at most 2^-p on the disk of integer radius R. -/
theorem cutoff_distance (z R p j : PTm n) (hz : Γ ⊢[PRAAx] bounded z R one) : Γ ⊢[PRAAx]
    distanceBounded (scalarPrefix z (cutoff R p+j)) (scalarPrefix z (cutoff R p)) one (pw two p) := by
  let S := succ (two*R)
  have h : Γ ⊢[PRAAx] le (two*R) (one*succ S) :=
    le_congr (.eqRefl _) (one_mul _).eqSymm (le_trans (le_succ_self _) (le_succ_self S))
  have threeFour : Γ ⊢[PRAAx] le (num 3) (num 4) := le_succ_self (num 3)
  have four : Γ ⊢[PRAAx] (num 4 : PTm n) ≐ pw two two :=
    (show Γ ⊢[PRAAx] (num 4 : PTm n) ≐ two*two by ipra_ring).eqTrans (Common.pw_two two).eqSymm
  have scale : Γ ⊢[PRAAx] le (two*pw (num 3) R) (pw two S) := by
    have shape : Γ ⊢[PRAAx] pw (num 4) R ≐ pw two (two*R) :=
      (congrAp2 powF (.eqRefl R) four).eqTrans (pw_pow two two R)
    have upper : Γ ⊢[PRAAx] two*pw (num 4) R ≐ pw two S :=
      (congrMul (.eqRefl _) shape).eqTrans ((mul_comm _ _).eqTrans (pw_succ two (two*R)).eqSymm)
    exact le_congr (.eqRefl _) upper (mul_le_mul_left two (pw_le_pw R threeFour))
  have hcap : Γ ⊢[PRAAx] le (two*pw R S) (pw two S*(pw one S*fact S)) := by
    have le1 := mul_le_mul_left two (term_le (Γ := Γ) R (two*R))
    have le2 := mul_le_mul_right (fact S) scale
    exact le_trans (le_congr (.eqRefl _) (by ipra_ring) le1)
      (le_congr (.eqRefl _) (congrMul (.eqRefl _)
        ((congrMul (AnalyticNumberTheory.Order.pw_one_base S) (.eqRefl _)).eqTrans (one_mul _)).eqSymm) le2)
  exact GaussianExponentialRationalRadiusTail.dyadic_remainder_after z R one S S p j (le_refl one) hz h hcap

/-- Any retained degree at least the linear cutoff enjoys the same bound. -/
theorem later_distance (z R p N j : PTm n) (hz : Γ ⊢[PRAAx] bounded z R one)
    (hN : Γ ⊢[PRAAx] le (cutoff R p) N) : Γ ⊢[PRAAx]
    distanceBounded (scalarPrefix z (N+j)) (scalarPrefix z N) one (pw two p) := by
  let C := cutoff R zero
  let p' := monus N C
  have hc : Γ ⊢[PRAAx] C ≐ succ (two*R)+succ (two*R) := by dsimp only [C,cutoff]; ipra_ring
  have hC : Γ ⊢[PRAAx] le C N :=
    le_trans (le_congr hc.eqSymm (by unfold cutoff; ipra_ring) (le_add_right _ p)) hN
  have split : Γ ⊢[PRAAx] N ≐ C+p' := eq_add_of_le hC
  have e : Γ ⊢[PRAAx] N ≐ cutoff R p' := by
    refine split.eqTrans ((congrAdd hc (.eqRefl _)).eqTrans ?_)
    unfold cutoff
    ipra_ring
  have hp : Γ ⊢[PRAAx] le p p' := by
    have nh := natEq split
    dsimp only [C, cutoff] at nh hN
    ipra_le sl hN with nh
  have eqLater := GaussianRationalFiniteSum.sum_index_congr scalarBody
    (congrAdd e.eqSymm (.eqRefl j)) (.eqRefl z)
  have eqNow := GaussianRationalFiniteSum.sum_index_congr scalarBody e.eqSymm (.eqRefl z)
  exact distance_radius_mono_den (pw_one_le Common.one_le_two p) (pw_le_pw_exp Common.one_le_two hp)
      (distance_congr eqLater eqNow (.eqRefl _) (.eqRefl _) (cutoff_distance z R p' j hz))

/-- The same bound for the original scalar sum's inclusive cutoff. -/
theorem scalar_sum_distance (z R p L K : PTm n) (hz : Γ ⊢[PRAAx] bounded z R one)
    (hL : Γ ⊢[PRAAx] le (cutoff R p) (succ L)) (hLK : Γ ⊢[PRAAx] le L K) : Γ ⊢[PRAAx]
    distanceBounded (scalarSum z K) (scalarSum z L) one (pw two p) := by
  have h := Common.succ_le_succ hLK
  have e : Γ ⊢[PRAAx] succ K ≐ succ L+monus (succ K) (succ L) := eq_add_of_le h
  exact distance_congr (GaussianRationalFiniteSum.sum_index_congr scalarBody e.eqSymm (.eqRefl z))
    (.eqRefl _) (.eqRefl _) (.eqRefl _) (later_distance z R p (succ L) _ hz hL)

end LeanProofs.IPRA.Analysis.GaussianExponentialLinearCutoff
