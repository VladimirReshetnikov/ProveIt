import IPRADerivations.Analysis.Names.Rates.Perturbations.GaussianNamedSmallPerturbationTransport
import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianPowers.GaussianRationalRoundedPower

/-! Transport a multiplicative perturbation when the prefactor's
norm bound tends to one at the original dyadic clock. -/

set_option autoImplicit false
set_option maxHeartbeats 440000

namespace LeanProofs.IPRA.Analysis.GaussianNamedUnitPrefactorTransport

open_ipra
open GaussianCoefficientNameBounds (bounded_radius_mono unit unit_positive)
open GaussianEuclideanDistanceName (pointCN)
open GaussianNameEquivalence (crossEquivalent cross_at)
open GaussianNamedSmallPerturbationTransport
  (correctionSamples correction_at productClock productSample product_at prefactor_query_error
   budgetNumerator budgetDenominator denominator_positive)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianRationalHorner (canonical positive_product)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalRoundedPower (distance_mul_left)
open GaussianRationalSlackRemoval (allSlack slack slack_removal)
open GaussianReciprocalHorner (qmul_one_right)
open GaussianReconstructionRoots (distance_triangle)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" x:max => Groth.ι (IPRA.Q.mk Γ x)

def unitPrefactorSamples (H : PR 2) (x : PTm n) : Fm PTm n := .all
  (canonical (ap2 H (var 0) (Syn.shift x)) ⋏
    bounded (ap2 H (var 0) (Syn.shift x)) (unit (var 0)+two) (unit (var 0)))

ipra_subst unitPrefactorSamples [Syn.subst_shift, Syn.shift_subst]

private theorem prefactor_at (H : PR 2) (x s : PTm n)
    (h : Γ ⊢[PRAAx] unitPrefactorSamples H x) :
    Γ ⊢[PRAAx] canonical (ap2 H s x) ⋏ bounded (ap2 H s x) (unit s+two) (unit s) := by
  simpa [unitPrefactorSamples] using h.allE s

private theorem product_error (H E : PR 2) (x y A B t : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hH : Γ ⊢[PRAAx] unitPrefactorSamples H x)
    (hE : Γ ⊢[PRAAx] correctionSamples E y A B) :
    Γ ⊢[PRAAx] distanceBounded (productSample H E x y t)
      (ap2 H (productClock H E x y t) x) (num 3*A*unit t+num 6*A*B) (unit t*B) := by
  let s := productClock H E x y t
  have ht := unit_positive (Γ := Γ) t
  have hs := unit_positive (Γ := Γ) s
  have later : Γ ⊢[PRAAx] le (unit t) (unit s) :=
    GaussianFactorBudget.power_monotone_length two t _ (le_succ_self one) (le_add_right _ _)
  have sample := prefactor_at H x s hH
  have prefactor : Γ ⊢[PRAAx] bounded (ap2 H s x) (unit t+two) (unit t) :=
    bounded_radius_mono _ _ _ _ _ hs ht (by ipra_le 2*sl later) sample.andE₂
  have scaled := distance_mul_left ht hB prefactor (correction_at E y A B s hE)
  have paid : Γ ⊢[PRAAx] le ((unit t+two)*(num 3*A)) (num 3*A*unit t+num 6*A*B) := by
    ipra_le 6*𝔞 A*sl hB
  exact distance_congr (product_at H E x y t).eqSymm (qmul_one_right _ sample.andE₁)
    (.eqRefl _) (.eqRefl _)
    (GaussianRationalDistanceOrder.distance_radius_mono_same (positive_product _ _ ht hB) paid scaled)

private theorem independent_slack (H E Q : PR 2) (x y z A B p q t : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hc : Γ ⊢[PRAAx] pointCN H x)
    (hH : Γ ⊢[PRAAx] unitPrefactorSamples H x) (hE : Γ ⊢[PRAAx] correctionSamples E y A B)
    (he : Γ ⊢[PRAAx] crossEquivalent Q (GaussianNameArithmetic.multiplyF H E) z
      (GaussianNameArithmetic.multiplyData H E x y)) :
    Γ ⊢[PRAAx] slack (qsub (ap2 Q p z) (ap2 H q x))
      (budgetNumerator p q A B one) (budgetDenominator p q B) (two+num 6*A) t := by
  have pt := positive_product (Γ := Γ) _ _ (unit_positive p) (unit_positive t)
  have tq := positive_product (Γ := Γ) _ _ (unit_positive t) (unit_positive q)
  have tb := positive_product (Γ := Γ) _ _ (unit_positive t) hB
  have middle := distance_triangle _ _ _ _ _ _ _ tb tq
    (product_error H E x y A B t hB hH hE) (prefactor_query_error H E x y q t hc)
  have chain := distance_triangle _ _ _ _ _ _ _ pt (positive_product _ _ tb tq)
    (cross_at Q (GaussianNameArithmetic.multiplyF H E) z (GaussianNameArithmetic.multiplyData H E x y) p t he)
    middle
  change Γ ⊢[PRAAx] distanceBounded (ap2 Q p z) (ap2 H q x)
    (budgetNumerator p q A B one*unit t+(two+num 6*A)*budgetDenominator p q B)
    (budgetDenominator p q B*unit t)
  apply distance_radius_mono _ _ _ _ _ _ (positive_product _ _ pt (positive_product _ _ tb tq))
    (positive_product _ _ (denominator_positive p q B hB) (unit_positive t)) _ chain
  exact le_of_eq_add (d := zero) (by unfold budgetNumerator budgetDenominator; ipra_ring)

/-- The exact independent query bound uses the limiting unit prefactor.
The two errors from the requested sample clocks are kept. -/
theorem independent_error (H E Q : PR 2) (x y z A B p q : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hc : Γ ⊢[PRAAx] pointCN H x)
    (hH : Γ ⊢[PRAAx] unitPrefactorSamples H x) (hE : Γ ⊢[PRAAx] correctionSamples E y A B)
    (he : Γ ⊢[PRAAx] crossEquivalent Q (GaussianNameArithmetic.multiplyF H E) z
      (GaussianNameArithmetic.multiplyData H E x y)) :
    Γ ⊢[PRAAx] distanceBounded (ap2 Q p z) (ap2 H q x)
      (budgetNumerator p q A B one) (budgetDenominator p q B) := by
  apply slack_removal _ _ _ (two+num 6*A) (denominator_positive p q B hB)
  refine .allI ?_
  let s (v : PTm n) := Syn.shift v
  have hs : Γ.map Fm.shift ⊢[PRAAx] unitPrefactorSamples H (s x) := by
    simpa [s,Fm.shift,Syn.shift] using hH.shift
  have cs : Γ.map Fm.shift ⊢[PRAAx] pointCN H (s x) := by
    simpa [s,Fm.shift,Syn.shift] using hc.shift
  have es : Γ.map Fm.shift ⊢[PRAAx] correctionSamples E (s y) (s A) (s B) := by
    simpa [s,Fm.shift,Syn.shift] using hE.shift
  have eq : Γ.map Fm.shift ⊢[PRAAx] crossEquivalent Q (GaussianNameArithmetic.multiplyF H E) (s z)
      (GaussianNameArithmetic.multiplyData H E (s x) (s y)) := by
    simpa [s,Fm.shift,Syn.shift] using he.shift
  simpa only [allSlack,GaussianRationalMetric.subst_qsub,subst_ap2,
    GaussianNamedSmallPerturbationTransport.subst_budgetNumerator,
    GaussianNamedSmallPerturbationTransport.subst_budgetDenominator,s,Syn.shift,PTm.subst_add,PTm.subst_mul,PTm.subst_num,
    ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero] using
    independent_slack H E Q (s x) (s y) (s z) (s A) (s B) (s p) (s q) (var 0)
      (Order.shift_one_le hB) cs hs es eq

end LeanProofs.IPRA.Analysis.GaussianNamedUnitPrefactorTransport
