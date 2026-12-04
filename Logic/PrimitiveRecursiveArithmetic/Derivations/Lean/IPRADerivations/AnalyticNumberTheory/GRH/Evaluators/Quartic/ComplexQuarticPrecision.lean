import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.ComplexQuarticEvaluator
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.ComplexPhaseMagnitude
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Bounds.RootWeightPrecision
import IPRADerivations.Core.SumLemmas

/-!
# Joint root and phase precision for the finite complex quartic evaluator

Nested root weights give a one-unit dyadic error after division by
their respective precisions. The checked regular phase name supplies
an integer bound for all of its actual samples. Summing finite errors
and combining the two refinements gives an explicit rational budget.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ComplexQuarticEvaluator

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (scale normSq)
open GaussianRootAlgebra (sub equal)
open GaussianRationalHorner (ofGaussian qmul)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalDistanceOrder (distance_congr)

variable {k : Nat} {Γ : List (Fm PTm k)}

private theorem difference_of_scales (S w W z : PTm k)
    (h : Γ ⊢[PRAAx] le (S*w) W) :
    Γ ⊢[PRAAx] equal (sub (scale W z) (scale S (scale w z))) (scale (monus W (S*w)) z) := by
  have e := natEq (eq_add_of_le h)
  apply GaussianRootAlgebra.equal_of_values
  all_goals
    simp only [GaussianRootAlgebra.re_sub, GaussianRootAlgebra.im_sub,
      GaussianRootAlgebra.re_scale, GaussianRootAlgebra.im_scale]
    rw [e]
    ipra_simps
    ring

/-- After the two dyadic denominators are aligned, nested root weights
change a scaled Gaussian numerator with L1 norm at most one by at most `2^-K`. -/
theorem scaled_weight_precision (z K r a b n : PTm k)
    (hb : Γ ⊢[PRAAx] le one b) (hz : Γ ⊢[PRAAx] le (GaussianL1.norm1 z) one) :
    Γ ⊢[PRAAx] distanceBounded
      (ofGaussian (scale (rootWeight (K+r) a b n) z) (unit (K+r)))
      (ofGaussian (scale (rootWeight K a b n) z) (unit K)) one (unit K) := by
  let S := unit r
  let D := unit K
  let E := unit (K+r)
  let w := rootWeight K a b n
  let W := rootWeight (K+r) a b n
  let δ := monus W (S*w)
  let U := scale W z
  let V := scale S (scale w z)
  have nested := rw_precision_nested K r a b n hb
  have hδ : Γ ⊢[PRAAx] le δ S :=
    le_of_add_le_add_right (le_congr ((eq_add_of_le nested.andE₁).eqTrans (add_comm _ _))
      ((mul_succ S w).eqTrans (add_comm _ _)) (le_of_lt nested.andE₂))
  have hnorm : Γ ⊢[PRAAx] le (GaussianL1.norm1 (sub U V)) S :=
    le_congr ((GaussianL1.norm1_equal (difference_of_scales S w W z nested.andE₁)).eqTrans
      (GaussianL1.norm1_scale δ z)).eqSymm (.eqRefl _)
      (le_trans (le_congr (.eqRefl _) (Common.mul_one_right δ) (mul_le_mul_left δ hz)) hδ)
  have hsq := le_trans (GaussianL1.normSq_le_norm1_square (Γ := Γ) (sub U V))
    (Common.mul_le_mul hnorm hnorm)
  have de : Γ ⊢[PRAAx] E ≐ D*S := pw_add two K r
  have repW := GaussianRationalHorner.ofGaussian_represents U E (unit_positive (Γ := Γ) (K+r))
  have repw := GaussianRationalHorner.ofGaussian_represents (scale w z) D (unit_positive (Γ := Γ) K)
  have repV := GaussianRationalHorner.represents_congr (.eqRefl _)
    (GaussianRootAlgebra.equal_refl V) de.eqSymm (GaussianRationalHorner.represents_rescale _ _ _ S repw)
  apply (GaussianRationalMetric.bounded_difference_iff _ _ U V E one D
    (unit_positive (K+r)) (unit_positive K) repW repV).iffMpr
  refine le_congr (.eqRefl _) ?_ (mul_le_mul_left (D*D) hsq)
  exact (by ipra_ring : Γ ⊢[PRAAx] (D*D)*(S*S) ≐ (one*one)*((D*S)*(D*S))).eqTrans
    (congrMul (.eqRefl _) (congrMul de.eqSymm de.eqSymm))

/-- After the two dyadic denominators are aligned, nested root weights
change the normalized class contribution by at most `2^-K`. -/
theorem weighted_class_precision {m b : PTm k} (K r a n : PTm k)
    (hm : Γ ⊢[PRAAx] Primes.prime (qchP m)) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] distanceBounded (weightedClass (K+r) m a b n) (weightedClass K m a b n) one (unit K) :=
  scaled_weight_precision (classCode m n) K r a b n hb (class_norm n hm)

/-- An integer radius obtained from the zeroth actual phase sample. -/
def phaseRadius (n tpos tneg den : PTm k) : PTm k :=
  GaussianNameBounds.U ComplexPhase.nameF (ComplexPhase.data n tpos tneg den)

ipra_subst phaseRadius [GaussianNameBounds.subst_U, ComplexPhase.subst_data]

private def phaseRadiusBody : PTm 2 :=
  phaseRadius (succ (var 0)) (fstT (var 1)) (fstT (sndT (var 1))) (sndT (sndT (var 1)))

/-- The sum of the individual radii bounds every phase sample in the prefix. -/
def radiusBudget (N tpos tneg den : PTm k) : PTm k :=
  ap2 (sumF phaseRadiusBody) N (pairT tpos (pairT tneg den))

ipra_subst radiusBudget

private theorem phase_radius_at (i tpos tneg den : PTm k) :
    Γ ⊢[PRAAx] inst2 phaseRadiusBody i (pairT tpos (pairT tneg den)) ≐ phaseRadius (succ i) tpos tneg den := by
  rw [phaseRadiusBody, inst2, subst_phaseRadius]
  simp only [subst_fstT, subst_sndT, ConciseIPRA.PTm.subst_succ, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  have p := fst_pair (Γ := Γ) tpos (pairT tneg den)
  have m := (congrFst (snd_pair (Γ := Γ) tpos (pairT tneg den))).eqTrans (fst_pair tneg den)
  have d := (congrSnd (snd_pair (Γ := Γ) tpos (pairT tneg den))).eqTrans (snd_pair tneg den)
  ipra_congr (phaseRadius (var 0) (var 1) (var 2) (var 3) : PTm 4) with [.eqRefl _, p, m, d]

theorem phase_bound_at {N i : PTm k} (p tpos tneg den : PTm k) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] bounded (ComplexPhase.sample p (succ i) tpos tneg den) (radiusBudget N tpos tneg den) one := by
  have raw := GaussianNameBounds.sample_bound (Γ := Γ) ComplexPhase.nameF
    (ComplexPhase.data (succ i) tpos tneg den) p
    (ComplexPhase.name_regular (succ i) tpos tneg den (Common.one_le_succ i))
  have budget := le_congr (phase_radius_at i tpos tneg den) (.eqRefl _)
    (term_le_sum phaseRadiusBody (x := pairT tpos (pairT tneg den)) hi)
  exact GaussianCoefficientNameBounds.bounded_radius_mono _ _ one _ one (le_refl one) (le_refl one)
    (le_congr (Common.mul_one_right _).eqSymm (Common.mul_one_right _).eqSymm budget) raw

private theorem summand_root_error {m b i C : PTm k} (K r p a tpos tneg den : PTm k)
    (hm : Γ ⊢[PRAAx] Primes.prime (qchP m)) (hb : Γ ⊢[PRAAx] le one b)
    (hphase : Γ ⊢[PRAAx] bounded (ComplexPhase.sample p (succ i) tpos tneg den) C one) :
    Γ ⊢[PRAAx] distanceBounded (summand (K+r) p m a b tpos tneg den (succ i))
      (summand K p m a b tpos tneg den (succ i)) C (unit K) := by
  let phase := ComplexPhase.sample p (succ i) tpos tneg den
  have hD := unit_positive (Γ := Γ) K
  have h := GaussianNameArithmetic.product_distance _ _ phase phase one zero (unit K)
    C one hD (weighted_class_precision K r a (succ i) hm hb)
    (GaussianRationalPowerDifference.distance_refl_zero phase (unit K) hD)
    hphase (weighted_class_bound K a b (succ i) hm)
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _) h

private theorem prefix_root_error_of_phase {m b : PTm k} (N K r p a tpos tneg den C : PTm k)
    (hm : Γ ⊢[PRAAx] Primes.prime (qchP m)) (hb : Γ ⊢[PRAAx] le one b)
    (hphase : (lt (var 0) (Syn.shift N) :: Γ.map Fm.shift) ⊢[PRAAx]
      bounded (ComplexPhase.sample (Syn.shift p) (succ (var 0)) (Syn.shift tpos) (Syn.shift tneg) (Syn.shift den))
        (Syn.shift C) one) :
    Γ ⊢[PRAAx] distanceBounded (finiteValue N (K+r) p m a b tpos tneg den)
      (finiteValue N K p m a b tpos tneg den) (N*C) (unit K) := by
  refine GaussianRationalRiemannRefinement.sum_distance body body N _ _ C (unit K) (unit_positive K) (.allI (.impI ?_))
  have hm' := AnalyticNumberTheory.Fermat.prime_shift hm
  rw [qch_shift_P] at hm'
  have hD : Syn.shift (unit K) = unit (Syn.shift K) := by
    simp only [Syn.shift, GaussianCoefficientNameBounds.subst_unit]
  simp only [shift_data, hD]
  have hK : Syn.shift (K+r) = Syn.shift K + Syn.shift r := by simp only [Syn.shift, PTm.subst_add]
  rw [hK]
  exact distance_congr (body_at _ _ _ _ _ _ _ _ _).eqSymm (body_at _ _ _ _ _ _ _ _ _).eqSymm
    (.eqRefl _) (.eqRefl _) (summand_root_error _ _ _ _ _ _ _ hm'.wk (Order.shift_one_le hb).wk hphase)

/-- With phase precision fixed, the full finite output changes by at most
`N · radiusBudget / 2^K` as the root precision increases. -/
theorem prefix_root_error {m b : PTm k} (N K r p a tpos tneg den : PTm k)
    (hm : Γ ⊢[PRAAx] Primes.prime (qchP m)) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] distanceBounded (finiteValue N (K+r) p m a b tpos tneg den)
      (finiteValue N K p m a b tpos tneg den) (N * radiusBudget N tpos tneg den) (unit K) := by
  apply prefix_root_error_of_phase N K r p a tpos tneg den _ hm hb
  have hC : Syn.shift (radiusBudget N tpos tneg den) =
      radiusBudget (Syn.shift N) (Syn.shift tpos) (Syn.shift tneg) (Syn.shift den) := by
    simp only [Syn.shift, subst_radiusBudget]
  rw [hC]
  exact phase_bound_at _ _ _ _ Prf.hyp0

/-- At a valid imaginary denominator, the literal complex prefix changes by at most
`3N/2^K` when the root precision increases. This budget is independent of the phase input. -/
theorem prefix_root_error_uniform {m b : PTm k} (N K r p a tpos tneg den : PTm k)
    (hm : Γ ⊢[PRAAx] Primes.prime (qchP m)) (hb : Γ ⊢[PRAAx] le one b)
    (hden : Γ ⊢[PRAAx] le one den) :
    Γ ⊢[PRAAx] distanceBounded (finiteValue N (K+r) p m a b tpos tneg den)
      (finiteValue N K p m a b tpos tneg den) (N * num 3) (unit K) := by
  apply prefix_root_error_of_phase N K r p a tpos tneg den _ hm hb
  have hd : (lt (var 0) (Syn.shift N) :: Γ.map Fm.shift) ⊢[PRAAx] le one (Syn.shift den) :=
    (Order.shift_one_le hden).wk
  rw [show Syn.shift (num 3 : PTm k) = num 3 by simp [Syn.shift]]
  exact ComplexPhaseMagnitude.sample_bound_three
    (Syn.shift p) (succ (var 0)) (Syn.shift tpos) (Syn.shift tneg) (Syn.shift den)
    (.andI (Common.one_le_succ _) hd)

/-- Joint refinement of the two precision inputs has budget
`N / 2^p + N · radiusBudget / 2^K` at the supplied cutoff. -/
theorem prefix_joint_error {m b p q : PTm k} (N K r a tpos tneg den : PTm k)
    (hm : Γ ⊢[PRAAx] Primes.prime (qchP m)) (hb : Γ ⊢[PRAAx] le one b)
    (hpq : Γ ⊢[PRAAx] le p q) :
    Γ ⊢[PRAAx] distanceBounded (finiteValue N (K+r) q m a b tpos tneg den)
      (finiteValue N K p m a b tpos tneg den) (N * (unit K + radiusBudget N tpos tneg den * unit p))
        (unit p * unit K) :=
  distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (GaussianReconstructionRoots.distance_triangle _ _ _ _ _ _ _ (unit_positive p) (unit_positive K)
      (prefix_phase_error N (K+r) a b tpos tneg den hm hpq)
      (prefix_root_error N K r p a tpos tneg den hm hb))

/-- Increasing both precision inputs from `p` changes the finite prefix by at most `4N/2^p`. -/
theorem prefix_diagonal_error {m b p q : PTm k} (N r a tpos tneg den : PTm k)
    (hm : Γ ⊢[PRAAx] Primes.prime (qchP m)) (hb : Γ ⊢[PRAAx] le one b)
    (hden : Γ ⊢[PRAAx] le one den) (hpq : Γ ⊢[PRAAx] le p q) :
    Γ ⊢[PRAAx] distanceBounded (finiteValue N (p+r) q m a b tpos tneg den)
      (finiteValue N p p m a b tpos tneg den) (N * num 4) (unit p) :=
  distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (GaussianRationalDistanceOrder.distance_triangle_same _ _ _ _ _ _ (unit_positive p)
      (prefix_phase_error N (p+r) a b tpos tneg den hm hpq)
      (prefix_root_error_uniform N p r p a tpos tneg den hm hb hden))

/-- Spend half of a requested tolerance on each input precision. -/
theorem prefix_joint_requested {m b p q : PTm k} (N K r a tpos tneg den s : PTm k)
    (hm : Γ ⊢[PRAAx] Primes.prime (qchP m)) (hb : Γ ⊢[PRAAx] le one b)
    (hpq : Γ ⊢[PRAAx] le p q)
    (hp : Γ ⊢[PRAAx] le (two*N*unit s) (unit p))
    (hK : Γ ⊢[PRAAx] le (two*N*radiusBudget N tpos tneg den*unit s) (unit K)) :
    Γ ⊢[PRAAx] distanceBounded (finiteValue N (K+r) q m a b tpos tneg den)
      (finiteValue N K p m a b tpos tneg den) one (unit s) := by
  let C := radiusBudget N tpos tneg den
  let D := unit p * unit K
  let A := N * (unit K + C * unit p)
  have hsum := add_le_add₂ (mul_le_mul_right (unit K) hp) (mul_le_mul_right (unit p) hK)
  have h : Γ ⊢[PRAAx] le (two * (A * unit s)) (two * (one * D)) :=
    le_congr (by dsimp only [A]; ipra_ring) (by dsimp only [D]; ipra_ring) hsum
  exact GaussianRationalDistanceOrder.distance_radius_mono _ _ _ _ one (unit s)
    (Common.one_le_mul _ _ (unit_positive p) (unit_positive K)) (unit_positive s)
    (Common.mul_cancel_le Common.one_le_two h) (prefix_joint_error N K r a tpos tneg den hm hb hpq)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ComplexQuarticEvaluator
