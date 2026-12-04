import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Taylor.PrincipalTaylorCoefficientProgram
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Nonprincipal.Taylor.NonprincipalTaylorCutoffTail
import IPRADerivations.Analysis.Series.ReciprocalSquares.GaussianReciprocalSquareCutoff

/-! Every degree of the literal principal coefficient program has the
same finite cutoff bound at a fixed logarithm clock. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalTaylorCoefficientCutoff

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qmul positive_product)
open GaussianRationalMetric (bounded subst_bounded distanceBounded)
open GaussianRationalReciprocal (bounded_product_one_left bound_congr)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReciprocalHorner (qmul_associative)
open GaussianCoefficientNameBounds (bounded_radius_mono_one)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded radius_multiply radius_congr)
open GaussianRationalPolynomialExponential (factorial_positive)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianScaledReciprocalSquareInterval (rows)
open NonprincipalTaylorWeightBounds (weight subst_weight)
open NonprincipalTaylorCutoffTail (inverseSquareWeights inverse_square_weights)
open PrincipalTaylorCoefficientProgram (body data body_at coefficient summand subst_data)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def unitSample (q m : PTm n) : PTm n := radiusPoint (eqb (gcd m q) one) one

theorem term_factor (p q a j m : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] summand p q a j m ≐ qmul (unitSample q m) (weight p a j m) := by
  let b := eqb (gcd m q) one
  let D := pw m a*Products.fact j
  have hD := positive_product _ _ (pw_one_le hm a) (factorial_positive j)
  have product : Γ ⊢[PRAAx] qmul (unitSample q m) (radiusPoint one D) ≐ radiusPoint b D :=
    (radius_multiply b one one D (le_refl one) hD).eqTrans
      (radius_congr (Common.mul_one_right b) (one_mul D))
  exact (qmul_congr product.eqSymm (.eqRefl _)).eqTrans (qmul_associative _ _ _)

private theorem weight_at (p a j m : PTm n) (ha : Γ ⊢[PRAAx] le (num 3) a)
    (hm : Γ ⊢[PRAAx] le one m) : Γ ⊢[PRAAx] bounded (weight p a j m) one (m*m) := by
  have wf : Γ ⊢[PRAAx] le one m ⟶ bounded (weight p a j m) one (m*m) := by
    ipra_simpa_inst [inverseSquareWeights,Fm.subst_imp,subst_le,subst_bounded,subst_weight,PTm.subst_mul,
      one,ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero] using (inverse_square_weights p a j ha).allE m
  exact .impE wf hm

theorem term_bounded (p q a j m : PTm n) (ha : Γ ⊢[PRAAx] le (num 3) a)
    (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] bounded (summand p q a j m) one (m*m) := by
  have sample : Γ ⊢[PRAAx] bounded (unitSample q m) one one :=
    bounded_radius_mono_one (Common.eqb_le_one _ _) (radius_bounded _ _ (le_refl one))
  exact bound_congr (term_factor p q a j m hm).eqSymm (one_mul one) (.eqRefl _)
    (bounded_product_one_left (positive_product _ _ hm hm) sample (weight_at p a j m ha hm))

/-- The original principal coefficient at any degree can be evaluated
with a larger cutoff at the same logarithm clock with error at most
the reciprocal of the smaller cutoff. -/
theorem cutoff_distance (p q a j N M : PTm n)
    (ha : Γ ⊢[PRAAx] le (num 3) a) (hN : Γ ⊢[PRAAx] le one N)
    (hNM : Γ ⊢[PRAAx] le N M) :
    Γ ⊢[PRAAx] distanceBounded (coefficient M p q a j) (coefficient N p q a j) one N := by
  let x := data p q a j
  have hrows : Γ ⊢[PRAAx] rows (offB body) N one one (pairT N x) := by
    refine .allI ?_
    let sh (t : PTm n) := Syn.shift t
    let Δ := Γ.map Fm.shift
    let i : PTm (n+1) := var 0
    let m := succ (sh N+i)
    have hs : Δ ⊢[PRAAx] le (num 3) (sh a) := by
      simpa only [Δ,sh,Syn.shift,PTm.subst_num] using Order.shift_le ha
    have e := (GaussianRationalFiniteProduct.offset_at (Γ := Δ) body (sh N) i
      (data (sh p) (sh q) (sh a) (sh j))).eqTrans (body_at (sh N+i) (sh p) (sh q) (sh a) (sh j))
    have b := term_bounded (sh p) (sh q) (sh a) (sh j) m hs (Common.one_le_succ _)
    simpa only [Δ,sh,x,i,m,Syn.shift,subst_data,subst_pairT,one,
      ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero] using
      bound_congr e.eqSymm (.eqRefl _) (one_mul _).eqSymm b
  exact distance_congr (GaussianRationalFiniteSum.sum_index_congr body (eq_add_of_le hNM).eqSymm (.eqRefl _))
    (.eqRefl _) (.eqRefl _) (one_mul N)
    (GaussianReciprocalSquareCutoff.cutoff_distance body N (monus M N) one one x hN (le_refl one) hrows)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalTaylorCoefficientCutoff
