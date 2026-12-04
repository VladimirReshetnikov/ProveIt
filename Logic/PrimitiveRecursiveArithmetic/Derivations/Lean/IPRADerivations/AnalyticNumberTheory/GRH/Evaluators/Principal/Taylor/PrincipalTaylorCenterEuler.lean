import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Taylor.PrincipalTaylorCenterCutoff

/-! The original scheduled principal values at the common Taylor
center satisfy a dyadic changed-level Euler estimate across a fresh prime.
The two original cutoffs can differ. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalTaylorCenterEuler

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open GaussianRationalHorner (qzero qmul qadd canonical canonical_congr qmul_canonical)
open GaussianRationalMetric (bounded distanceBounded qsub qsub_canonical)
open GaussianRationalSyntheticDivision (qone qmul_congr qsub_congr qadd_congr)
open GaussianReciprocalHorner (qmul_associative qmul_one_right qadd_commutative qadd_zero_right)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalPowerDifference (bounded_sum_same)
open GaussianRationalRoundedPower (distance_mul_left_one multiplication_difference)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_triangle_same)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded)
open GaussianRationalCoefficientScaling (qmul_add)
open GaussianNameArithmetic (sum_difference)
open GaussianRationalLinearProduct (add_sub_right)
open GaussianCoefficientNormOrder (qsub_self)
open PrincipalTaylorCenterHead (principal_value_center)
open PrincipalTaylorCenterMultiples (reciprocalPower aligned_prime_head)
open PrincipalTaylorCenterCutoff (regularizedHead scheduled_cutoff_distance)
open PrincipalTaylorCoefficientProgram (cutoff)
open QuarticTaylorCoefficientProgram (anchor)
open QuarticTaylorBudgets (coefficientPrecisionFor)
open GeneratedVertexNormSamples (principalValue)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def factor (p a : PTm n) : PTm n := qsub qone (reciprocalPower p a)

ipra_subst factor [PrincipalTaylorCenterMultiples.subst_reciprocalPower]

private theorem balanced_difference (F X Y : PTm n) (hX : Γ ⊢[PRAAx] canonical X) :
    Γ ⊢[PRAAx] qsub (qadd Y (qmul F X)) X ≐ qsub Y (qmul (qsub qone F) X) := by
  let V := qmul F X
  have mul : Γ ⊢[PRAAx] qmul (qsub qone F) X ≐ qsub X V :=
    (qmul_commutative _ _).eqTrans ((multiplication_difference X qone F).eqSymm.eqTrans
      (qsub_congr (qmul_one_right X hX) (qmul_commutative _ _)))
  have cancel : Γ ⊢[PRAAx] qadd (qmul (qsub qone F) X) V ≐ X :=
    (qadd_congr mul (.eqRefl _)).eqTrans ((qadd_commutative _ _).eqTrans (add_sub_right V X hX))
  exact (qsub_congr (.eqRefl _) cancel.eqSymm).eqTrans
    ((sum_difference Y (qmul (qsub qone F) X) V V).eqTrans
      ((qadd_congr (.eqRefl _) (qsub_self V)).eqTrans (qadd_zero_right _ (qsub_canonical _ _))))

private theorem aligned_regularized (q p a L : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hp : Γ ⊢[PRAAx] prime p)
    (hnew : Γ ⊢[PRAAx] neg (dvd p q)) :
    Γ ⊢[PRAAx] regularizedHead (p*L) q a ≐
      qadd (regularizedHead (p*L) (q*p) a) (qmul (reciprocalPower p a) (regularizedHead L q a)) := by
  let S := radiusPoint (monus a one) one
  let F := reciprocalPower p a
  let U := PrincipalTaylorCenterHead.head L q a
  have swap : Γ ⊢[PRAAx] qmul S (qmul F U) ≐ qmul F (qmul S U) :=
    (qmul_associative S F U).eqSymm.eqTrans
      ((qmul_congr (qmul_commutative S F) (.eqRefl _)).eqTrans (qmul_associative F S U))
  exact (qmul_congr (.eqRefl S) (aligned_prime_head q p a L hq hp hnew)).eqTrans
    ((qmul_add _ _ _).eqTrans (qadd_congr (.eqRefl _) swap))

private theorem reciprocal_unit (p a : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] bounded (reciprocalPower p a) one one := by
  have pos := pw_one_le hp a
  exact bounded_radius_mono _ _ _ _ _ pos (le_refl one)
    (le_congr (one_mul one).eqSymm (one_mul _).eqSymm pos) (radius_bounded one (pw p a) pos)

/-- Transport the two literal principal schedule samples across a fresh
prime at a common Taylor center. Either stage may be the later one. -/
theorem scheduled_prime_error (q p J k l r : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hp : Γ ⊢[PRAAx] prime p)
    (hnew : Γ ⊢[PRAAx] neg (dvd p q))
    (hk : Γ ⊢[PRAAx] le r (coefficientPrecisionFor q J k))
    (hl : Γ ⊢[PRAAx] le r (coefficientPrecisionFor (q*p) J l)) :
    Γ ⊢[PRAAx] distanceBounded (principalValue (q*p) J l qzero)
      (qmul (factor p (anchor J)) (principalValue q J k qzero)) (num 3) (unit (succ r)) := by
  let a := anchor J
  let C := cutoff J (coefficientPrecisionFor q J k)
  let D := cutoff J (coefficientPrecisionFor (q*p) J l)
  let L := C+D
  let N := p*L
  let X := principalValue q J k qzero
  let Y := principalValue (q*p) J l qzero
  let F := reciprocalPower p a
  let B := unit (succ r)
  have hB : Γ ⊢[PRAAx] le one B := unit_positive _
  have hCL : Γ ⊢[PRAAx] le C L := le_add_right _ _
  have hDL : Γ ⊢[PRAAx] le D L := le_add_left _ _
  have hp1 := Common.one_le_of_pos (prime_eq_succ_pred hp)
  have hLN : Γ ⊢[PRAAx] le L N := le_congr (one_mul L) (.eqRefl _) (mul_le_mul_right L hp1)
  have dx := scheduled_cutoff_distance q J k N r (le_trans hCL hLN) hk
  have dy := scheduled_cutoff_distance (q*p) J l N r (le_trans hDL hLN) hl
  have du := scheduled_cutoff_distance q J k L r hCL hk
  have dmul := distance_mul_left_one hB (reciprocal_unit p a hp1) du
  have parallel : Γ ⊢[PRAAx]
      distanceBounded (qadd (regularizedHead N (q*p) a) (qmul F (regularizedHead L q a)))
        (qadd Y (qmul F X)) (one+one) B :=
    bound_congr (sum_difference _ _ _ _).eqSymm
      (congrAdd (.eqRefl _) (one_mul one)) (.eqRefl _)
      (bounded_sum_same _ _ _ _ _ hB dy dmul)
  have aligned := aligned_regularized q p a L hq hp hnew
  have d : Γ ⊢[PRAAx] distanceBounded (regularizedHead N q a) (qadd Y (qmul F X)) (one+one) B :=
    distance_congr aligned.eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _) parallel
  have bal := distance_triangle_same (qadd Y (qmul F X)) (regularizedHead N q a) X (one+one) one B hB
    (distance_symmetric _ _ _ _ hB d) dx
  have hc : Γ ⊢[PRAAx] canonical X := canonical_congr (principal_value_center q J k) (qmul_canonical _ _)
  exact bound_congr (balanced_difference F X Y hc) (by ipra_ring) (.eqRefl _) bal

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalTaylorCenterEuler
