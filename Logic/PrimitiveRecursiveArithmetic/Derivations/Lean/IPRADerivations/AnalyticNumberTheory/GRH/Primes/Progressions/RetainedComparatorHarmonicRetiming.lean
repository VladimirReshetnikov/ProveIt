import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.ComplexPhase
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.HarmonicDyadic
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.RatioEndpoint
import IPRADerivations.Analysis.Logarithm.PositiveAxis.GaussianPositiveRationalLogarithmProperness

/-! Read the original harmonic logarithm in the integer factorial
coordinates used by the comparator, and compare the two finite meshes. -/

set_option autoImplicit false
set_option maxHeartbeats 480000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedComparatorHarmonicRetiming

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Harmonic (S)
open LeanProofs.IPRA.AnalyticNumberTheory.HarmonicChebyshev (S_mono)
open ComplexPhase (logSample)
open GammaEulerConstantName (mesh mesh_positive)
open GammaEulerMesh (factorial_positive)
open GammaMeshRobinLogBridge (harmonicLog)
open GaussianDominantPairAlgebra (radiusPoint radiusNumerator radius_represents radius_congr)
open GaussianPositiveRationalLogarithmProperness (commonLog logNumerator log_at_common original_finite_difference)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric)
open GaussianRationalHorner (canonical_unique ofGaussian_canonical zero_represents qzero)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalReconstruction (qsub_zero_right)
open GaussianRationalSyntheticDivision (qzero_canonical qsub_congr)
open GaussianReconstructionRoots (distance_triangle)
open Products (fact)
open RationalGaussianEmbedding (embed embed_congr embed_canonical embed_from_representation)
open RationalHarmonicInterval (interval subst_interval refinement)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def sharedHarmonicPoint (N M L : PTm n) : PTm n :=
  radiusPoint (harmonicLogNumerator M N (fact L)) (fact L)

ipra_subst sharedHarmonicPoint [GaussianDominantPairAlgebra.subst_radiusPoint,harmonicLogNumerator,S]

/-- The harmonic weight at a positive index is the exact nonnegative
integer numerator on every supplied sufficient factorial horizon. -/
theorem harmonic_log_at_shared_factorial (N M L : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hL : Γ ⊢[PRAAx] le (M*N) L) :
    Γ ⊢[PRAAx] embed (harmonicLog N M) ≐ sharedHarmonicPoint N M L := by
  let F := fact L
  let A := harmonicLogNumerator M N F
  have hF := factorial_positive (Γ := Γ) L
  have ordered : Γ ⊢[PRAAx] le M (M*N) :=
    le_congr (Common.mul_one_right M) (.eqRefl _) (mul_le_mul_left M hN)
  have balance := natEq (eq_add_of_le (S_mono (F := F) ordered))
  have signed : Γ ⊢[PRAAx] ZT.eq (logNumerator N M L) (ZT.ofNat A) := by
    apply ZT.derive
    simp only [logNumerator,ZT.toZ_ofNat]
    simp only [ZT.toZ]
    ipra_simps
    linear_combination balance
  have rep : Γ ⊢[PRAAx] RationalArithmetic.represents (commonLog N M L) (ZT.ofNat A) F :=
    GaussianRationalHorner.scalar_congr (.eqRefl _) signed (.eqRefl _)
      (RationalIntegerNormalization.normalize_preserves_value (logNumerator N M L) F hF)
  have eq : Γ ⊢[PRAAx] embed (commonLog N M L) ≐ sharedHarmonicPoint N M L :=
    canonical_unique _ _ (radiusNumerator A) F (embed_canonical _) (ofGaussian_canonical _ _ hF) hF
      (embed_from_representation _ _ _ rep) (radius_represents A F hF)
  exact (embed_congr (log_at_common N M L hN hL)).eqSymm.eqTrans eq

private theorem harmonic_log_one (M : PTm n) :
    Γ ⊢[PRAAx] embed (harmonicLog one M) ≐ qzero := by
  let F := fact (M*one)
  have hF := factorial_positive (Γ := Γ) (M*one)
  have zero : Γ ⊢[PRAAx] harmonicLogNumerator M one F ≐ LeanProofs.ConciseIPRA.PTm.zero :=
    (congrMonus (congrAp2 (sumF LeanProofs.IPRA.AnalyticNumberTheory.Harmonic.hB)
      (Common.mul_one_right M) (.eqRefl F)) (.eqRefl _)).eqTrans (monus_self _)
  have z : Γ ⊢[PRAAx] radiusPoint LeanProofs.ConciseIPRA.PTm.zero F ≐ qzero :=
    canonical_unique _ _ (radiusNumerator LeanProofs.ConciseIPRA.PTm.zero) F (ofGaussian_canonical _ _ hF)
      qzero_canonical hF (radius_represents _ _ hF) (zero_represents F)
  exact (harmonic_log_at_shared_factorial one M (M*one) (le_refl one) (le_refl _)).eqTrans
    ((radius_congr zero (.eqRefl F)).eqTrans z)

private theorem harmonic_log_as_interval (N M : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] embed (harmonicLog N M) ≐ embed (interval N one M) := by
  have e : Γ ⊢[PRAAx] GaussianRationalMetric.qsub (embed (harmonicLog N M)) (embed (harmonicLog one M)) ≐ embed (harmonicLog N M) :=
    (qsub_congr (.eqRefl (embed (harmonicLog N M))) (harmonic_log_one M)).eqTrans
    (qsub_zero_right _ (embed_canonical _))
  exact e.eqSymm.eqTrans (original_finite_difference N one M hN (le_refl one))

/-- The original logarithm sample and the comparator weight have a
joint mesh error. The integer numerator is kept on the supplied factorial scale. -/
theorem log_sample_against_shared_harmonic (p N M L : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hM : Γ ⊢[PRAAx] le one M) (hL : Γ ⊢[PRAAx] le (M*N) L) :
    Γ ⊢[PRAAx] distanceBounded (logSample p N) (sharedHarmonicPoint N M L)
      (mesh p+M) (mesh p*M) := by
  let Q := mesh p
  have hQ := mesh_positive (Γ := Γ) p
  have a := RationalGaussianNameEmbedding.distance_from_radius _ _ one Q hQ
    (refinement N one Q M hN (le_refl one) hQ hM)
  have b := RationalGaussianNameEmbedding.distance_from_radius _ _ one M hM
    (refinement N one M Q hN (le_refl one) hM hQ)
  have meshEq : Γ ⊢[PRAAx] interval N one (M*Q) ≐ interval N one (Q*M) := by
    ipra_congr (interval (var 0) (var 1) (var 2) : PTm 3)
      with [.eqRefl N,.eqRefl one,mul_comm M Q] using [subst_interval]
  have readA : Γ ⊢[PRAAx] logSample p N ≐ embed (interval N one Q) := harmonic_log_as_interval N Q hN
  have readB := (harmonic_log_as_interval N M hN).eqSymm.eqTrans (harmonic_log_at_shared_factorial N M L hN hL)
  exact distance_congr readA.eqSymm readB (by ipra_ring) (.eqRefl _)
    (distance_triangle _ _ _ _ _ _ _ hQ hM (distance_symmetric _ _ _ _ hQ a)
      (distance_congr (embed_congr meshEq).eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _) b))

/-- The report's common comparator mesh and horizon suffice for
every positive prime base not exceeding the larger cutoff. -/
theorem comparator_harmonic_geometry (N X D : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hNX : Γ ⊢[PRAAx] le N X) (hD : Γ ⊢[PRAAx] le one D) :
    let M := harmonicDyadicMesh X D
    let L := harmonicDyadicHorizon X D
    Γ ⊢[PRAAx] le one M ⋏ le (M*N) L := by
  let U := succ (blog (pw X D))
  let M := harmonicDyadicMesh X D
  have hM : Γ ⊢[PRAAx] le one M := GaussianRationalHorner.positive_product _ _
    Common.one_le_two (le_trans (Common.one_le_succ (blog (pw X D))) (le_add_left U D))
  have hX := le_trans hN hNX
  have powers : Γ ⊢[PRAAx] le X (pw X D) :=
    le_congr (pw_one X) (.eqRefl _) (pw_le_pw_exp hX hD)
  have cap := le_trans (le_trans hNX powers) (le_of_lt (lt_blog_all (pw X D)))
  exact .andI hM (mul_le_mul_left M cap)

/-- Retiming to the literal integer harmonic row of
ComparatorHarmonicProgressions keeps its original mesh and factorial. -/
theorem log_sample_against_comparator_weight (p N X D : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hNX : Γ ⊢[PRAAx] le N X) (hD : Γ ⊢[PRAAx] le one D) :
    let M := harmonicDyadicMesh X D
    let L := harmonicDyadicHorizon X D
    Γ ⊢[PRAAx] distanceBounded (logSample p N) (sharedHarmonicPoint N M L)
      (mesh p+M) (mesh p*M) := by
  have guard := comparator_harmonic_geometry N X D hN hNX hD
  exact log_sample_against_shared_harmonic p N _ _ hN guard.andE₁ guard.andE₂

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedComparatorHarmonicRetiming
