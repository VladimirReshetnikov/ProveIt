import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.RawCharacterNamedAnchorExponential
import IPRADerivations.Analysis.Gamma.EulerProducts.Exponents.GaussianMeshLogSign

/-! Integral negative arguments of the original named harmonic exponential. -/

set_option autoImplicit false
set_option maxHeartbeats 260000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RawCharacterNamedNegativeAnchor

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianDominantPairAlgebra (radius_congr radius_one)
open GaussianFactorBudget (power_positive)
open GaussianGammaAdjacentCutoff (multiply_cross)
open GaussianGammaCanonicalExponent (constantF constant_regular)
open GaussianMeshLogSign (cancel_constant inverse_point_product)
open GaussianNameArithmetic (multiplyF multiplyData multiply_fast)
open GaussianNameEquivalence (crossEquivalent cross_data_congr cross_refl cross_symm cross_trans)
open GaussianNameRingLaws (additive_inverse_value constant_one_cross oneF)
open GaussianRationalHorner (qadd qmul qzero)
open GaussianRationalMetric (qnegative qnegative_canonical qsub)
open GaussianRationalNaturalScale (naturalPoint natural_point_zero)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalSyntheticDivision (qadd_congr qone qzero_add)
open RawCharacterNamedAnchorExponential (anchor_exponential exponential_add inversePower name_regular nameF data)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem named_power_at_zero (N : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] crossEquivalent nameF constantF (data N qzero) qone := by
  have source : Γ ⊢[PRAAx] data N (naturalPoint zero) ≐ data N qzero := by
    ipra_congr (data (var 0) (var 1) : PTm 2) with [.eqRefl N,natural_point_zero]
  have value : Γ ⊢[PRAAx] inversePower zero N ≐ qone :=
    (radius_congr (.eqRefl one) (pw_zero N)).eqTrans radius_one
  exact cross_data_congr _ _ _ _ _ _ source value (anchor_exponential N zero hN)

/-- At the physical argument -A, the original name is the exact
positive integer power N^A. Use the proved natural-anchor identity and
the exponential addition law at opposite arguments. -/
theorem negative_anchor_exponential (N A : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] crossEquivalent nameF constantF (data N (qnegative (naturalPoint A))) (naturalPoint (pw N A)) := by
  let u := naturalPoint A
  let v := qnegative u
  let U := data N u
  let V := data N v
  let c := inversePower A N
  let x := naturalPoint (pw N A)
  have near := name_regular N u hN
  have far := name_regular N v hN
  have neg : Γ ⊢[PRAAx] qsub qzero u ≐ v := qzero_add v (qnegative_canonical u)
  have cancel : Γ ⊢[PRAAx] qadd u v ≐ qzero :=
    (qadd_congr (.eqRefl u) neg.eqSymm).eqTrans (additive_inverse_value u)
  have zeros : Γ ⊢[PRAAx] data N (qadd u v) ≐ data N qzero := by
    ipra_congr (data (var 0) (var 1) : PTm 2) with [.eqRefl N,cancel]
  have sum : Γ ⊢[PRAAx] crossEquivalent (multiplyF nameF nameF) nameF
      (multiplyData nameF nameF U V) (data N qzero) :=
    cross_data_congr _ _ _ _ _ _ (.eqRefl _) zeros (exponential_add N u v hN)
  have lift : Γ ⊢[PRAAx] crossEquivalent (multiplyF constantF nameF) (multiplyF nameF nameF)
      (multiplyData constantF nameF c V) (multiplyData nameF nameF U V) :=
    multiply_cross _ _ _ _ _ _ _ _ (constant_regular c) near far far
      (cross_symm _ _ _ _ (anchor_exponential N A hN)) (cross_refl _ _ far)
  have unit : Γ ⊢[PRAAx] crossEquivalent nameF oneF (data N qzero) c :=
    cross_trans _ _ _ _ _ _ (named_power_at_zero N hN) (constant_one_cross c)
  have exactInverse : Γ ⊢[PRAAx] qmul x c ≐ qone :=
    (qmul_commutative x c).eqTrans (inverse_point_product (pw N A) (power_positive N A hN))
  exact cancel_constant nameF c x V far exactInverse
    (cross_trans _ _ _ _ _ _ lift (cross_trans _ _ _ _ _ _ sum unit))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RawCharacterNamedNegativeAnchor
