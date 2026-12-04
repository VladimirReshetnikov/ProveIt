import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.CharacterRootPhaseCutoffs
import IPRADerivations.Foundations.RuntimeWordAppend
import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianPowers.GaussianRationalRoundedPower

/-!
# Reduction of cyclic root multiplication to the full-turn observation

The nonwrapped product estimate applies both to the original exponent
sum and, in the wrapped case, to the order plus the actual remainder.
A bound at the full turn therefore controls the product at every
reduced residue, including the period used by a retained character.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CharacterRootWrappedProduct

open_ipra
open LeanProofs.IPRA.Analysis
open CharacterRootObservation (rootSample phaseInput rootSample_canonical subst_rootSample)
open CharacterRootPhaseArithmetic (phaseInput_bounded)
open CharacterRootPhaseCutoffs (productBudget phasePrecisionFloor rootSample_product_nonwrapped_of_order)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalSyntheticDivision (qone)
open GaussianRationalDistanceOrder (distance_congr distance_triangle_same distance_symmetric distance_radius_mono_same)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianReciprocalHorner (qmul_one_right)
open GaussianRationalRoundedPower (distance_mul_left_one)
open LeanProofs.IPRA.Foundations.RuntimeWordAppend (divide_unique remainder_small)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def wrapBudget (A : PTm n) : PTm n := productBudget+productBudget+pw (num 3) (num 8)*A

theorem root_sample_bounded (p h r : PTm n)
    (hh : Γ ⊢[PRAAx] le one h) (hr : Γ ⊢[PRAAx] le r h) :
    Γ ⊢[PRAAx] bounded (rootSample p h r) (pw (num 3) (num 8)) one :=
  GaussianPositiveExponentialMajorant.disk_bound (phaseInput p h r) (num 8) (num 21+p)
    (phaseInput_bounded p h r hh hr (CharacterPiRadius.piSample_bounded (p+num 3)))

private theorem root_congr (p h : PTm n) {r s : PTm n} (e : Γ ⊢[PRAAx] r ≐ s) :
    Γ ⊢[PRAAx] rootSample p h r ≐ rootSample p h s := by
  ipra_congr (rootSample (var 0) (var 1) (var 2) : PTm 3) with [.eqRefl p,.eqRefl h,e]
    using [subst_rootSample]

private theorem wrap_remainder (h r s : PTm n)
    (hh : Γ ⊢[PRAAx] le one h) (hr : Γ ⊢[PRAAx] lt r h) (hs : Γ ⊢[PRAAx] lt s h)
    (hge : Γ ⊢[PRAAx] le h (r+s)) :
    Γ ⊢[PRAAx] ((r+s) ≐ h+rem (r+s) h) ⋏ lt (rem (r+s) h) h := by
  let k := monus (r+s) h
  have e : Γ ⊢[PRAAx] r+s ≐ h+k := eq_add_of_le hge
  have tot : Γ ⊢[PRAAx] le (succ k+h) (h+h) := by
    have left : Γ ⊢[PRAAx] succ r+s ≐ succ k+h :=
      (show Γ ⊢[PRAAx] succ r+s ≐ succ (r+s) by ipra_ring).eqTrans
        ((congrSucc e).eqTrans (by ipra_ring))
    exact le_congr left (.eqRefl _) (add_le_add₂ hr (le_of_lt hs))
  have hk : Γ ⊢[PRAAx] lt k h := (monus_add_add (succ k) h h).eqSymm.eqTrans tot
  have er := (divide_unique h (r+s) one k hh (e.eqTrans (by ipra_ring)) hk).andE₂
  exact .andI (e.eqTrans (congrAdd (.eqRefl h) er.eqSymm)) (lt_congr er.eqSymm (.eqRefl _) hk)

/-- A full-turn error controls multiplication at the original reduced
sum for every pair of live residue exponents. -/
theorem root_sample_product_mod (p h r s t A : PTm n)
    (hh : Γ ⊢[PRAAx] le one h) (hr : Γ ⊢[PRAAx] lt r h) (hs : Γ ⊢[PRAAx] lt s h)
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor t) p)
    (hturn : Γ ⊢[PRAAx] distanceBounded (rootSample p h h) qone A (pw two t)) :
    Γ ⊢[PRAAx] distanceBounded (qmul (rootSample p h r) (rootSample p h s))
      (rootSample p h (rem (r+s) h)) (wrapBudget A) (pw two t) := by
  let D := pw two t
  let k := rem (r+s) h
  let F := rootSample p h h
  let z := rootSample p h k
  have hD : Γ ⊢[PRAAx] le one D := GaussianCoefficientNameBounds.unit_positive t
  have prod := rootSample_product_nonwrapped_of_order p h r s t hh (le_of_lt hr) (le_of_lt hs) hp
  refine .orE (lt_or_le (r+s) h) ?_ ?_
  · have eql := root_congr p h (remainder_small h (r+s) hh.wk Prf.hyp0).eqSymm
    exact distance_radius_mono_same hD.wk
      (le_of_eq_add (d := productBudget+pw (num 3) (num 8)*A) (by unfold wrapBudget; ipra_ring))
      (distance_congr (.eqRefl _) eql (.eqRefl _) (.eqRefl _) prod.wk)
  · have wrap := wrap_remainder h r s hh.wk hr.wk hs.wk Prf.hyp0
    have start := distance_congr (.eqRefl _) (root_congr p h wrap.andE₁) (.eqRefl _) (.eqRefl _) prod.wk
    have middle := distance_symmetric _ _ _ _ hD.wk
      (rootSample_product_nonwrapped_of_order p h h k t hh.wk (le_refl h) (le_of_lt wrap.andE₂) hp.wk)
    have tail := distance_mul_left_one hD.wk (root_sample_bounded p h k hh.wk (le_of_lt wrap.andE₂)) hturn.wk
    have finish : _ ⊢[PRAAx] distanceBounded (qmul F z) z (pw (num 3) (num 8)*A) D :=
      distance_congr (qmul_commutative z F) (qmul_one_right z (rootSample_canonical p h k))
        (.eqRefl _) (.eqRefl _) tail
    exact distance_triangle_same _ (qmul F z) z _ _ D hD.wk
      (distance_triangle_same _ (rootSample p h (h+k)) _ _ _ D hD.wk start middle) finish

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CharacterRootWrappedProduct
