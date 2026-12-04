import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Taylor.PrincipalTaylorIncrementDiagonal
import IPRADerivations.Analysis.Exponential.PositiveAxis.FiniteEstimates.GaussianPositiveExponentialTermBound
import IPRADerivations.Analysis.FiniteOperations.FiniteSums.GaussianPositiveRadiusFiniteSum

/-! A quadratic bound for the increments of the original finite
factorial coefficients. -/

set_option autoImplicit false
set_option maxHeartbeats 150000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalTaylorIncrementRadius

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (canonical positive_product qadd qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (power bound_congr bounded_power bounded_product)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded radius_multiply radius_represents radiusNumerator)
open GaussianCoefficientNameBounds (bounded_radius_mono_den)
open GaussianPositiveExponentialTermBound (actual_positive_fraction term_fraction)
open GaussianRationalPolynomialExponential (inverseFactorial factorial_positive)
open GaussianPositiveRadiusFiniteSum (boundBy from_representation multiply_bound rowBounds)
open GaussianScalarExponentialDiagonal (coefficient data subst_data term_at termBody diagonal_at_sum)
open PrincipalTaylorIncrementDiagonal (highPart)
open Products (fact)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem factorial_le_succ (j : PTm n) : Γ ⊢[PRAAx] le (fact j) (fact (succ j)) :=
  le_congr (Common.mul_one_right _) (fact_succ j zero).eqSymm (mul_le_mul_left (fact j) (Common.one_le_succ j))

private theorem to_positive_radius (z A B : PTm n) (hB : Γ ⊢[PRAAx] le one B)
    (hz : Γ ⊢[PRAAx] bounded z A B) : Γ ⊢[PRAAx] boundBy z (radiusPoint A B) := by
  have rep : Γ ⊢[PRAAx] RationalArithmetic.represents (fstT (radiusPoint A B)) (ZT.ofNat A) B := by
    apply GaussianRationalHorner.scalar_congr (.eqRefl _) _ (.eqRefl _) (radius_represents A B hB).andE₁
    apply ZT.derive
    simp only [radiusNumerator,ComplexLogarithmRemainder.eval_re_code]
  exact from_representation _ _ A B hB (actual_positive_fraction A B hB) rep hz

private theorem coefficient_power_bound (z A B j : PTm n) (hB : Γ ⊢[PRAAx] le one B)
    (hz : Γ ⊢[PRAAx] bounded z A B) :
    Γ ⊢[PRAAx] bounded (coefficient z j) (pw A j) (fact j*pw B j) :=
  bound_congr (.eqRefl _) (one_mul _) (.eqRefl _)
    (bounded_product _ _ _ _ _ _ (factorial_positive j) (pw_one_le hB j)
      (radius_bounded one (fact j) (factorial_positive j)) (bounded_power z A B j hB hz))

private theorem coefficient_at_radius (z A B j : PTm n) (hB : Γ ⊢[PRAAx] le one B)
    (hz : Γ ⊢[PRAAx] bounded z A B) :
    Γ ⊢[PRAAx] boundBy (coefficient z j) (coefficient (radiusPoint A B) j) :=
  GaussianPositiveRadiusFiniteSum.bound_congr (.eqRefl _) (term_fraction A B j hB).eqSymm
    (to_positive_radius _ _ _ (positive_product _ _ (factorial_positive j) (pw_one_le hB j))
      (coefficient_power_bound z A B j hB hz))

/-- In an increment term of degree j+2, retain two powers of the
small bound H/D and use the radius R/S for every other power. -/
theorem coefficient_two (h H D R S j : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (hS : Γ ⊢[PRAAx] le one S)
    (hH : Γ ⊢[PRAAx] bounded h H D) (hR : Γ ⊢[PRAAx] bounded h R S) :
    Γ ⊢[PRAAx] boundBy (coefficient h (two+j))
      (qmul (radiusPoint (H*H) (D*D)) (coefficient (radiusPoint R S) j)) := by
  let F := pw S j
  let P := pw R j
  let K := fact j
  let Q := fact (two+j)
  let A := H*H*P
  let B := D*D*(K*F)
  have hDD := positive_product D D hD hD
  have hF := pw_one_le hS j
  have hB := positive_product _ _ hDD (positive_product _ _ (factorial_positive j) hF)
  have iter : Γ ⊢[PRAAx] le K Q :=
    le_congr (.eqRefl _) (by ipra_congr (fact (var 0) : PTm 1) with
      [(by ipra_ring : Γ ⊢[PRAAx] succ (succ j) ≐ two+j)])
      (le_trans (factorial_le_succ j) (factorial_le_succ (succ j)))
  have twoPower : Γ ⊢[PRAAx] bounded (power h two) (H*H) (D*D) :=
    bound_congr (.eqRefl _) (Common.pw_two H) (Common.pw_two D) (bounded_power h H D two hD hH)
  have pwr := bounded_product _ _ _ _ _ _ hDD hF twoPower (bounded_power h R S j hS hR)
  have factor := bounded_product _ _ _ _ _ _ (factorial_positive (two+j)) (positive_product _ _ hDD hF)
    (radius_bounded one (fact (two+j)) (factorial_positive (two+j))) pwr
  have original : Γ ⊢[PRAAx] coefficient h (two+j) ≐
      qmul (inverseFactorial (two+j)) (qmul (power h two) (power h j)) :=
    qmul_congr (.eqRefl _) (GaussianRationalPowerAlgebra.power_add h two j)
  have align : Γ ⊢[PRAAx] fact (two+j)*(D*D*pw S j) ≐ D*D*(Q*F) := by
    dsimp only [Q,F]
    ipra_ring
  have large : Γ ⊢[PRAAx] bounded (coefficient h (two+j)) A (D*D*(Q*F)) :=
    bound_congr original.eqSymm (one_mul A) align factor
  have small : Γ ⊢[PRAAx] bounded (coefficient h (two+j)) A B :=
    bounded_radius_mono_den hB (by
      change Γ ⊢[PRAAx] le (D*D*(K*F)) (D*D*(Q*F))
      exact mul_le_mul_left (D*D) (mul_le_mul_right F iter)) large
  have read : Γ ⊢[PRAAx] qmul (radiusPoint (H*H) (D*D)) (coefficient (radiusPoint R S) j) ≐ radiusPoint A B :=
    (qmul_congr (.eqRefl _) (term_fraction R S j hS)).eqTrans
      (radius_multiply (H*H) (D*D) P (K*F) hDD (positive_product _ _ (factorial_positive j) hF))
  exact GaussianPositiveRadiusFiniteSum.bound_congr (.eqRefl _) read.eqSymm
    (to_positive_radius _ _ _ hB small)

private theorem higher_row (h x H D R S A B j i : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (hS : Γ ⊢[PRAAx] le one S) (hB : Γ ⊢[PRAAx] le one B)
    (hH : Γ ⊢[PRAAx] bounded h H D) (hR : Γ ⊢[PRAAx] bounded h R S) (hA : Γ ⊢[PRAAx] bounded x A B) :
    Γ ⊢[PRAAx] boundBy (inst2 (offB termBody) i (pairT two (data h x (succ (succ j)))))
      (inst2 (GaussianRationalFiniteSum.multiplyBody termBody) i
        (pairT (radiusPoint (H*H) (D*D)) (data (radiusPoint R S) (radiusPoint A B) j))) := by
  let u := radiusPoint R S
  let v := radiusPoint A B
  let w := radiusPoint (H*H) (D*D)
  let e := succ (succ j)
  let k := monus j i
  have ik : Γ ⊢[PRAAx] monus e (two+i) ≐ k :=
    (congrMonus (.eqRefl _) (by ipra_ring : Γ ⊢[PRAAx] two+i ≐ succ (succ i))).eqTrans
      ((succ_monus_succ (succ j) (succ i)).eqTrans (succ_monus_succ j i))
  have cx : Γ ⊢[PRAAx] coefficient x (monus e (two+i)) ≐ coefficient x k :=
    GaussianScalarExponentialDiagonal.coefficient_congr (.eqRefl _) ik
  have left : Γ ⊢[PRAAx] inst2 (offB termBody) i (pairT two (data h x e)) ≐
      qmul (coefficient h (two+i)) (coefficient x k) :=
    (GaussianRationalFiniteProduct.offset_at termBody two i (data h x e)).eqTrans
      ((term_at h x e (two+i)).eqTrans (qmul_congr (.eqRefl _) cx))
  have right : Γ ⊢[PRAAx] inst2 (GaussianRationalFiniteSum.multiplyBody termBody) i (pairT w (data u v j)) ≐
      qmul (qmul w (coefficient u i)) (coefficient v k) :=
    (GaussianRationalFiniteSum.multiply_body_at termBody w i (data u v j)).eqTrans
      ((qmul_congr (.eqRefl _) (term_at u v j i)).eqTrans (GaussianReciprocalHorner.qmul_associative _ _ _).eqSymm)
  exact GaussianPositiveRadiusFiniteSum.bound_congr left.eqSymm right.eqSymm
    (multiply_bound _ _ _ _ (coefficient_two h H D R S i hD hS hH hR)
      (coefficient_at_radius x A B k hB hA))

/-- The finite remainder is bounded by the square of the small
increment times the preceding positive diagonal, itself an original
factorial coefficient at the sum of the two majorant inputs. -/
theorem high_part_bound (h x H D R S A B j : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (hS : Γ ⊢[PRAAx] le one S) (hB : Γ ⊢[PRAAx] le one B)
    (hH : Γ ⊢[PRAAx] bounded h H D) (hR : Γ ⊢[PRAAx] bounded h R S) (hA : Γ ⊢[PRAAx] bounded x A B) :
    Γ ⊢[PRAAx] boundBy (highPart h x (succ j))
      (qmul (radiusPoint (H*H) (D*D)) (coefficient (qadd (radiusPoint R S) (radiusPoint A B)) j)) := by
  let e := succ (succ j)
  let u := radiusPoint R S
  let v := radiusPoint A B
  let w := radiusPoint (H*H) (D*D)
  let f := offB termBody
  let g := GaussianRationalFiniteSum.multiplyBody termBody
  let X := pairT two (data h x e)
  let Y := pairT w (data u v j)
  have rows : Γ ⊢[PRAAx] rowBounds f g (succ j) X Y := by
    refine .allI (.impI ?_)
    let s (z : PTm n) := Syn.shift z
    let i : PTm (n+1) := var 0
    let Δ := lt i (s (succ j)) :: Γ.map Fm.shift
    have shiftBound {z a b : PTm n} (hc : Γ ⊢[PRAAx] bounded z a b) : Δ ⊢[PRAAx] bounded (s z) (s a) (s b) := by
      simpa only [Δ,s,Syn.shift,Fm.shift,GaussianRationalMetric.subst_bounded] using hc.shift.wk
    have row := higher_row (s h) (s x) (s H) (s D) (s R) (s S) (s A) (s B) (s j) i
      (Order.shift_one_le hD).wk (Order.shift_one_le hS).wk (Order.shift_one_le hB).wk
      (shiftBound hH) (shiftBound hR) (shiftBound hA)
    simpa only [Δ,s,i,X,Y,f,g,e,u,v,w,Syn.shift,subst_pairT,subst_data,GaussianDominantPairAlgebra.subst_radiusPoint,
      ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero,two,PTm.subst_mul] using row
  have right := (GaussianRationalFiniteSum.sum_multiply (Γ := Γ) termBody w (succ j) (data u v j)).eqTrans
    (qmul_congr (.eqRefl _) (diagonal_at_sum u v j))
  exact GaussianPositiveRadiusFiniteSum.bound_congr (.eqRefl _) right
    (GaussianPositiveRadiusFiniteSum.sum_bound _ _ _ _ _ rows)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalTaylorIncrementRadius
