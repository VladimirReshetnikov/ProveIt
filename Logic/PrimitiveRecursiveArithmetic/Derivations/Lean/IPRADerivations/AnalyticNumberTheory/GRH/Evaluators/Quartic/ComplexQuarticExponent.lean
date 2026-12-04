import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Bounds.RootWeightExponent
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.ComplexQuarticEvaluator
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.ComplexPhaseMagnitude

/-!
# Real-exponent variation of the compiled complex quartic prefix

Changing the common-denominator real numerator from `a` to `a+r`
changes the actual length-`N` finite sum by at most
`3Nr(N/b + 2^-K)`. The proof retains the literal root weights, class
codes, and already compiled phase samples.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ComplexQuarticExponent

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexQuarticEvaluator (finiteValue summand weightedClass classCode class_norm weighted_class_bound)
open ComplexLogarithmRemainder (scale)
open GaussianRootAlgebra (sub equal)
open GaussianRationalHorner (ofGaussian ofGaussian_represents positive_product)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianCoefficientNameBounds (unit unit_positive)

variable {k : Nat} {Γ : List (Fm PTm k)}

private theorem class_drop (K m a b r n : PTm k) (hm : Γ ⊢[PRAAx] Primes.prime (qchP m))
    (hb : Γ ⊢[PRAAx] le one b) (hn : Γ ⊢[PRAAx] le one n) :
    Γ ⊢[PRAAx] distanceBounded (weightedClass K m a b n) (weightedClass K m (a+r) b n)
      (monus (rootWeight K a b n) (rootWeight K (a+r) b n)) (unit K) := by
  let w := rootWeight K a b n
  let u := rootWeight K (a+r) b n
  let d := monus w u
  let z := classCode m n
  let S := unit K
  have hS := unit_positive (Γ := Γ) K
  have step := natEq (eq_add_of_le (rw_exponent_anti K b n hb hn (le_add_right a r)))
  have diff : Γ ⊢[PRAAx] equal (sub (scale w z) (scale u z)) (scale d z) := by
    apply GaussianRootAlgebra.equal_of_values <;>
      simp only [GaussianRootAlgebra.re_sub, GaussianRootAlgebra.im_sub, GaussianRootAlgebra.re_scale,
        GaussianRootAlgebra.im_scale]
    all_goals
      dsimp only [w,u,d]
      rw [step]
      ipra_simps
      ring
  have norm : Γ ⊢[PRAAx] le (GaussianL1.norm1 (sub (scale w z) (scale u z))) d :=
    le_congr ((GaussianL1.norm1_equal diff).eqTrans (GaussianL1.norm1_scale d z)).eqSymm (Common.mul_one_right d)
      (mul_le_mul_left d (class_norm n hm))
  have sq := le_trans (GaussianL1.normSq_le_norm1_square (Γ := Γ) (sub (scale w z) (scale u z)))
    (Common.mul_le_mul norm norm)
  apply (GaussianRationalMetric.bounded_difference_iff _ _ (scale w z) (scale u z) S d S hS hS
    (ofGaussian_represents _ _ hS) (ofGaussian_represents _ _ hS)).iffMpr
  exact le_congr (.eqRefl _) (mul_comm _ _) (mul_le_mul_left (S*S) sq)

/-- Per-term real-exponent error numerator at cut-off `N`. -/
def exponentBudget (N K b r : PTm k) : PTm k := num 3*(r*(unit K*N+b))

ipra_subst exponentBudget [GaussianCoefficientNameBounds.subst_unit]

private theorem summand_exponent_error (N K p m a b r tpos tneg den n : PTm k)
    (hm : Γ ⊢[PRAAx] Primes.prime (qchP m)) (hb : Γ ⊢[PRAAx] le one b)
    (h : Γ ⊢[PRAAx] ComplexPhase.source n den) (hnN : Γ ⊢[PRAAx] le n N) :
    Γ ⊢[PRAAx] distanceBounded (summand K p m a b tpos tneg den n) (summand K p m (a+r) b tpos tneg den n)
      (exponentBudget N K b r) (b*unit K) := by
  let d := monus (rootWeight K a b n) (rootWeight K (a+r) b n)
  let A := r*(unit K*N+b)
  let D := b*unit K
  have hU := unit_positive (Γ := Γ) K
  have hD : Γ ⊢[PRAAx] le one D := positive_product _ _ hb hU
  have pay : Γ ⊢[PRAAx] le (d*D) (A*unit K) := le_congr (by dsimp only [D]; ipra_ring) (.eqRefl _)
    (mul_le_mul_right (unit K) (rw_exponent_drop K a b n r N hb h.andE₁ hnN))
  have dc := distance_radius_mono _ _ d (unit K) A D hU hD pay (class_drop K m a b r n hm hb h.andE₁)
  have hp := ComplexPhaseMagnitude.sample_bound_three p n tpos tneg den h
  have raw := GaussianNameRingLaws.product_left_error _ _ _ _ _ _ _ hD dc hp (weighted_class_bound K (a+r) b n hm)
  exact distance_congr (.eqRefl _) (.eqRefl _) (mul_comm _ _) (.eqRefl _) raw

/-- Finite real-exponent comparison at the original compiled cutoff, with common denominator `b`. -/
theorem prefix_exponent_error (N K p m a b r tpos tneg den : PTm k)
    (hm : Γ ⊢[PRAAx] Primes.prime (qchP m)) (hb : Γ ⊢[PRAAx] le one b) (hden : Γ ⊢[PRAAx] le one den) :
    Γ ⊢[PRAAx] distanceBounded (finiteValue N K p m a b tpos tneg den) (finiteValue N K p m (a+r) b tpos tneg den)
      (N*exponentBudget N K b r) (b*unit K) := by
  have hD : Γ ⊢[PRAAx] le one (b*unit K) := positive_product _ _ hb (unit_positive K)
  refine GaussianRationalRiemannRefinement.sum_distance ComplexQuarticEvaluator.body ComplexQuarticEvaluator.body
    N _ _ _ _ hD (.allI (.impI ?_))
  have hms := AnalyticNumberTheory.Fermat.prime_shift hm
  rw [qch_shift_P] at hms
  have shiftBudget : Syn.shift (exponentBudget N K b r) =
      exponentBudget (Syn.shift N) (Syn.shift K) (Syn.shift b) (Syn.shift r) := by
    simp only [Syn.shift, subst_exponentBudget]
  have shiftDen : Syn.shift (b*unit K) = Syn.shift b*unit (Syn.shift K) := by
    simp only [Syn.shift, PTm.subst_mul, GaussianCoefficientNameBounds.subst_unit]
  have shiftA : Syn.shift (a+r) = Syn.shift a+Syn.shift r := by simp only [Syn.shift, PTm.subst_add]
  simp only [ComplexQuarticEvaluator.shift_data, shiftBudget, shiftDen, shiftA]
  exact distance_congr (ComplexQuarticEvaluator.body_at _ _ _ _ _ _ _ _ _).eqSymm
    (ComplexQuarticEvaluator.body_at _ _ _ _ _ _ _ _ _).eqSymm (.eqRefl _) (.eqRefl _)
    (summand_exponent_error _ _ _ _ _ _ _ _ _ _ (succ (var 0)) hms.wk (Order.shift_one_le hb).wk
      (.andI (Common.one_le_succ _) (Order.shift_one_le hden).wk) Prf.hyp0)

/-- Real variation of the literal evaluator is a closed iPRA sentence. -/
theorem prefix_exponent_error_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 10
    ((Primes.prime (qchP (var 3)) ⋏ (le one (var 5) ⋏ le one (var 9))) ⟶
      distanceBounded (finiteValue (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 7) (var 8) (var 9))
        (finiteValue (var 0) (var 1) (var 2) (var 3) (var 4+var 6) (var 5) (var 7) (var 8) (var 9))
        (var 0*exponentBudget (var 0) (var 1) (var 5) (var 6)) (var 5*unit (var 1))) :=
  closeUniv 10 (.impI (prefix_exponent_error _ _ _ _ _ _ _ _ _ _
    Prf.hyp0.andE₁ Prf.hyp0.andE₂.andE₁ Prf.hyp0.andE₂.andE₂))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ComplexQuarticExponent
