import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Kernel.RetainedWeightedMangoldtAgreement
import IPRADerivations.Analysis.Euler.Integration.Incomplete.IntegerValues.GaussianEulerIncompleteFactorialDenominator

/-! A common factorial denominator for the actual harmonic logarithm observations and their finite sums. -/

set_option autoImplicit false
set_option maxHeartbeats 450000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHarmonicCommonScale

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Harmonic (S)
open LeanProofs.IPRA.AnalyticNumberTheory.HarmonicChebyshev (S_mono)
open LeanProofs.IPRA.AnalyticNumberTheory.MeshChange (S_denom)
open Products (fact)
open ComplexPhase (logSample)
open GammaEulerConstantName (mesh mesh_positive)
open GammaEulerMesh (factorial_positive)
open GammaMeshRobinLogBridge (harmonicLog harmonicNumerator)
open RationalArithmetic (represents)
open RationalCubeMidpoint (fraction fraction_represents)
open RationalIntegerNormalization (normalize_preserves_value)
open RationalNormalForm (normalize_well_formed)
open RationalGaussianEmbedding (embed embed_canonical embed_congr embed_from_representation)
open GaussianDominantPairAlgebra (radiusPoint radiusNumerator radius_represents radius_congr subst_radiusPoint)
open GaussianEulerIncompleteFactorialDenominator (radius_add_same)
open GaussianRationalHorner (canonical_unique qzero zero_represents ofGaussian_canonical)
open GaussianRationalSyntheticDivision (qzero_canonical qadd_congr)
open GaussianRationalFiniteSum (sum subst_sum)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" x:max => Groth.ι (IPRA.Q.mk Γ x)

/-- The original harmonic logarithm numerator at a common factorial
denominator ((QJ)!). -/
def commonLogNumerator (Q J N : PTm n) : PTm n :=
  monus (S (Q*N) (fact (Q*J))) (S Q (fact (Q*J)))

ipra_subst commonLogNumerator [S,fact]

/-- Re-encode the original sampled logarithm at the common factorial
denominator without changing the Gaussian value. -/
theorem log_at_common_scale (l N J : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hJ : Γ ⊢[PRAAx] le N J) :
    let Q := mesh l
    Γ ⊢[PRAAx] logSample l N ≐ radiusPoint (commonLogNumerator Q J N) (fact (Q*J)) := by
  let Q := mesh l
  let F := fact (Q*J)
  let F₀ := fact (Q*N)
  let A := commonLogNumerator Q J N
  have hQN : Γ ⊢[PRAAx] le Q (Q*N) :=
    le_congr (Common.mul_one_right Q) (.eqRefl _) (mul_le_mul_left Q hN)
  have hNJ : Γ ⊢[PRAAx] le (Q*N) (Q*J) := mul_le_mul_left Q hJ
  have f := factorial_positive (Γ := Γ) (Q*J)
  have f₀ := factorial_positive (Γ := Γ) (Q*N)
  have eq1 := natEq (S_denom (le_refl (Q*N)) hNJ)
  have eq2 := natEq (S_denom hQN hNJ)
  have sums : Γ ⊢[PRAAx] S (Q*N) F ≐ S Q F+A := eq_add_of_le (S_mono F hQN)
  have original : Γ ⊢[PRAAx] represents (harmonicLog N Q) (harmonicNumerator N Q) F₀ :=
    normalize_preserves_value _ _ f₀
  have rationalEq : Γ ⊢[PRAAx] harmonicLog N Q ≐ fraction A F := by
    apply RationalFiniteSum.canonical_equal _ _ _ _ _ _
      (normalize_well_formed _ _ f₀) (normalize_well_formed _ _ f)
      original (fraction_represents A F f) f₀ f
    apply ZT.derive
    simp only [ZT.toZ_mul,ZT.toZ_ofNat]
    simp only [harmonicNumerator,ZT.toZ]
    ipra_simps
    have sub := natEq sums
    simp only [F,IPRA.Q.mk_add,map_add] at sub
    linear_combination -eq1+eq2+𝔞 (fact (Q*N))*sub
  have gaussianEq : Γ ⊢[PRAAx] embed (fraction A F) ≐ radiusPoint A F :=
    canonical_unique _ _ _ F (embed_canonical _) (ofGaussian_canonical _ _ f) f
      (embed_from_representation _ _ _ (fraction_represents A F f)) (radius_represents A F f)
  exact (embed_congr rationalEq).eqTrans gaussianEq

def radiusBody (w : PTm 2) : PTm 2 :=
  radiusPoint (inst2 w (var 0) (sndT (var 1))) (fstT (var 1))

theorem radius_body_at (w : PTm 2) (F x d : PTm n) :
    Γ ⊢[PRAAx] inst2 (radiusBody w) d (pairT F x) ≐ radiusPoint (inst2 w d x) F := by
  change Γ ⊢[PRAAx] Syn.subst ![d,pairT F x]
    (radiusPoint (inst2 w (var 0) (sndT (var 1))) (fstT (var 1))) ≐ _
  simp only [subst_radiusPoint,subst_inst2,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  exact radius_congr (congrInst2 w (.eqRefl _) (snd_pair F x)) (fst_pair F x)

private def sumLaw (w : PTm 2) (N F x : PTm n) : Fm PTm n :=
  sum (radiusBody w) N (pairT F x) ≐ radiusPoint (ap2 (sumF w) N x) F

ipra_subst sumLaw [subst_sum,subst_pairT,subst_radiusPoint,subst_ap2]

/-- At a common positive denominator, the Gaussian sum is exactly the
image of the natural numerator sum. -/
theorem sum_at_common_scale (w : PTm 2) (N F x : PTm n) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] sum (radiusBody w) N (pairT F x) ≐ radiusPoint (ap2 (sumF w) N x) F := by
  let sh (T : PTm n) := Syn.shift T
  have all : Γ ⊢[PRAAx] .all (sumLaw w (var 0) (sh F) (sh x)) := by
    ipra_qfind [sh,subst_sumLaw]
    · have z : Γ ⊢[PRAAx] qzero ≐ radiusPoint zero F :=
        canonical_unique _ _ _ F qzero_canonical (ofGaussian_canonical _ _ hF) hF
          (zero_represents F) (radius_represents zero F hF)
      exact (GaussianRationalFiniteSum.sum_zero _ _).eqTrans
        (z.eqTrans (radius_congr (sum_zero w x).eqSymm (.eqRefl _)))
    · let j : PTm (n+1) := var 0
      let Δ := sumLaw w j (sh F) (sh x) :: Γ.map Fm.shift
      have ih : Δ ⊢[PRAAx] sumLaw w j (sh F) (sh x) := Prf.hyp0
      exact (GaussianRationalFiniteSum.sum_succ (radiusBody w) j (pairT (sh F) (sh x))).eqTrans
        ((qadd_congr ih (radius_body_at w (sh F) (sh x) j)).eqTrans
          ((radius_add_same _ _ _ (Order.shift_one_le hF).wk).eqTrans
            (radius_congr (sum_succ' w j (sh x)).eqSymm (.eqRefl _))))
  change Γ ⊢[PRAAx] sumLaw w N F x
  simpa only [sh,subst_sumLaw,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] using all.allE N

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHarmonicCommonScale
