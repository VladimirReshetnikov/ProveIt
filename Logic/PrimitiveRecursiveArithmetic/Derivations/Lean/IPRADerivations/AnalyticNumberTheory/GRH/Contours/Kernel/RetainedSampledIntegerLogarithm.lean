import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.RetainedHarmonicCommonScale
import IPRADerivations.Analysis.Euler.HarmonicLogarithms.Algebra.GaussianHarmonicIntervalPower

/-! Finite product and power estimates for the exact retained harmonic logarithm sampler. -/

set_option autoImplicit false
set_option maxHeartbeats 430000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedSampledIntegerLogarithm

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Harmonic (S)
open LeanProofs.IPRA.AnalyticNumberTheory.HarmonicChebyshev (S_mono)
open Products (fact)
open ComplexPhase (logSample subst_logSample)
open GammaEulerConstantName (mesh mesh_positive)
open GammaEulerMesh (factorial_positive)
open RationalHarmonicInterval (interval common_value horizon subst_interval)
open RationalGaussianEmbedding (embed embed_canonical embed_from_representation)
open GaussianDominantPairAlgebra (radiusPoint radius_represents radius_congr)
open GaussianRationalHorner (qadd qzero canonical_unique ofGaussian_canonical scalar_congr zero_represents)
open GaussianRationalNaturalScale (natScale natScale_congr)
open GaussianRationalSyntheticDivision (qadd_congr qzero_canonical)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono_den)
open GaussianCoefficientNameBounds (unit unit_positive)
open RetainedHarmonicCommonScale (commonLogNumerator log_at_common_scale)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The original harmonic logarithm sample is the integer case of the
same-mesh harmonic interval used in the finite product identity. -/
theorem interval_at_one (l N : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] embed (interval N one (mesh l)) ≐ logSample l N := by
  let Q := mesh l
  let J := N+one
  let F := fact (Q*J)
  let A := commonLogNumerator Q J N
  let I := interval N one Q
  have hF := factorial_positive (Γ := Γ) (Q*J)
  have hQN : Γ ⊢[PRAAx] le Q (Q*N) :=
    le_congr (Common.mul_one_right Q) (.eqRefl _) (mul_le_mul_left Q hN)
  have numerator : Γ ⊢[PRAAx] ZT.eq (RationalHarmonicInterval.numerator N one Q (horizon N one Q)) (ZT.ofNat A) := by
    have expanded := natEq (eq_add_of_le (S_mono F hQN))
    have index : Groth.ι (IPRA.Q.mk Γ (S (Q*one) F)) = Groth.ι (IPRA.Q.mk Γ (S Q F)) :=
      natEq (congrAp2 (sumF LeanProofs.IPRA.AnalyticNumberTheory.Harmonic.hB)
        (Common.mul_one_right Q) (.eqRefl F))
    apply ZT.derive
    change Groth.ι (IPRA.Q.mk Γ (S (Q*N) F)) - Groth.ι (IPRA.Q.mk Γ (S (Q*one) F)) =
      Groth.ι (IPRA.Q.mk Γ A) - Groth.ι (IPRA.Q.mk Γ zero)
    simp only [A,commonLogNumerator,IPRA.Q.mk_zero,map_zero,sub_zero]
    simp only [IPRA.Q.mk_add,map_add] at expanded
    linear_combination expanded-index
  have repr : Γ ⊢[PRAAx] RationalArithmetic.represents I (ZT.ofNat A) F :=
    scalar_congr (.eqRefl _) numerator (.eqRefl _) (common_value N one Q (horizon N one Q))
  have common : Γ ⊢[PRAAx] embed I ≐ radiusPoint A F :=
    canonical_unique _ _ _ F (embed_canonical _) (ofGaussian_canonical _ _ hF) hF
      (embed_from_representation _ _ _ repr) (radius_represents A F hF)
  exact common.eqTrans (log_at_common_scale l N J hN (le_add_right N one)).eqSymm

private theorem meshBudget (l : PTm n) : Γ ⊢[PRAAx] le (unit l) (mesh l) :=
  le_congr (one_mul _ ) (.eqRefl _) (mul_le_mul_right (unit l) (Common.one_le_succ (num 3)))

private theorem interval_den_congr (A Q b c : PTm n) (e : Γ ⊢[PRAAx] b ≐ c) :
    Γ ⊢[PRAAx] embed (interval A b Q) ≐ embed (interval A c Q) :=
  RationalGaussianEmbedding.embed_congr (by
    ipra_congr (interval (var 0) (var 1) (var 2) : PTm 3) with [.eqRefl _,e,.eqRefl _]
      using [subst_interval])

theorem log_one (l : PTm n) : Γ ⊢[PRAAx] logSample l one ≐ qzero := by
  let Q := mesh l
  let F := fact (Q*one)
  have hF := factorial_positive (Γ := Γ) (Q*one)
  have numZero : Γ ⊢[PRAAx] commonLogNumerator Q one one ≐ zero :=
    (congrMonus (congrAp2 (sumF LeanProofs.IPRA.AnalyticNumberTheory.Harmonic.hB)
      (Common.mul_one_right (Γ := Γ) Q) (.eqRefl F)) (.eqRefl _)).eqTrans (monus_self _)
  have zeroAtF : Γ ⊢[PRAAx] radiusPoint zero F ≐ qzero :=
    canonical_unique _ _ _ F (ofGaussian_canonical _ _ hF) qzero_canonical hF
      (radius_represents zero F hF) (zero_represents F)
  exact (log_at_common_scale l one one (le_refl _) (le_refl _)).eqTrans
    ((radius_congr numZero (.eqRefl _)).eqTrans zeroAtF)

/-- The original log observations satisfy the product rule with the
same finite-mesh error as the harmonic interval calculation. -/
theorem log_product (l N M : PTm n) (hN : Γ ⊢[PRAAx] le one N) (hM : Γ ⊢[PRAAx] le one M) :
    Γ ⊢[PRAAx] distanceBounded (logSample l (N*M)) (qadd (logSample l N) (logSample l M))
      two (unit l) := by
  let Q := mesh l
  have eq := (interval_den_congr (N*M) Q (one*one) one (one_mul one)).eqTrans
    (interval_at_one l (N*M) (GaussianRationalHorner.positive_product _ _ hN hM))
  have near := RationalHarmonicIntervalProduct.finite_product_error N one M one Q hN (le_refl _)
    hM (le_refl _) (mesh_positive l)
  exact distance_radius_mono_den (unit_positive l) (meshBudget l)
    (distance_congr eq (qadd_congr (interval_at_one l N hN) (interval_at_one l M hM))
      (.eqRefl _) (.eqRefl _) near)

/-- The original log observations satisfy multiplication by a natural
exponent, at the exact linear finite-mesh budget. -/
theorem log_power (l N j : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] distanceBounded (logSample l (pw N j)) (natScale j (logSample l N)) (two*j) (unit l) := by
  let Q := mesh l
  have eq := (interval_den_congr (pw N j) Q (pw one j) one
    (AnalyticNumberTheory.Order.pw_one_base j)).eqTrans (interval_at_one l (pw N j) (pw_one_le hN _))
  have near := GaussianHarmonicIntervalPower.finite_power N one Q j hN (le_refl _) (mesh_positive l)
  exact distance_radius_mono_den (unit_positive l) (meshBudget l)
    (distance_congr eq (natScale_congr (.eqRefl _) (interval_at_one l N hN)) (.eqRefl _) (.eqRefl _) near)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedSampledIntegerLogarithm
