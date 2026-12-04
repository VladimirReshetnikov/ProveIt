import IPRADerivations.AnalyticNumberTheory.GRH.Euler.PrimePowers.RetainedPrimePowerEulerLine

/-! Exact agreement of the normalized Euler observations with the original right mesh. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPrimePowerEulerMesh

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexQuarticVariation (weight weightedPhase)
open GaussianRationalHorner (qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open RetainedPrimePowerCoefficients (coefficient)
open RetainedPrimePowerEulerLine (term)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Clearing the same positive factor from a rational real
coordinate leaves the literal dyadic root observation identical. -/
theorem root_weight_scale (K a b N S : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] rootWeight K (a*S) (b*S) N ≐ rootWeight K a b N := by
  let w := rootWeight K a b N
  have scaleLeft (z : PTm n) :
      Γ ⊢[PRAAx] pw (pw z b*pw N a) S ≐ pw z (b*S)*pw N (a*S) :=
    (pw_mul_bases _ _ _).eqTrans (congrMul (pw_pow z b S) (pw_pow N a S))
  have scaleRight : Γ ⊢[PRAAx] pw (pw two (K*b)) S ≐ pw two (K*(b*S)) :=
    (pw_pow two (K*b) S).eqTrans (congrAp2 powF (mul_assoc K b S) (.eqRefl _))
  refine rw_unique K (a*S) (b*S) N (rw_le K a b N) ?_ (.impI ?_)
  · exact le_congr (scaleLeft w) scaleRight (pw_le_pw S (rw_spec_le K a b N hb))
  · let Δ := lt w (pw two K) :: Γ
    have positive : Δ ⊢[PRAAx] S ≐ succ (pred S) := (Common.pos_of_one_le hS).wk
    have high := rw_spec_gt (Γ := Δ) K a b N Prf.hyp0
    have strict := AnalyticNumberTheory.PowerCleared.pw_lt_pw (pred S) high
    have lo := (congrAp2 powF positive.eqSymm (.eqRefl (pw two (K*b)))).eqTrans scaleRight.wk
    have hi := (congrAp2 powF positive.eqSymm (.eqRefl (pw (succ w) b*pw N a))).eqTrans
      (scaleLeft (succ w)).wk
    exact lt_congr lo hi strict

/-- The literal observation at the real coordinate (2S/S) equals the
normalized observation used to bound the prime-power series. -/
theorem weight_on_original_mesh (K S N : PTm n) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] weight K (two*S) S N ≐ weight K two one N := by
  have scaled : Γ ⊢[PRAAx] rootWeight K (two*S) S N ≐ rootWeight K (two*S) (one*S) N := by
    ipra_congr (rootWeight (var 0) (var 1) (var 2) (var 3) : PTm 4)
      with [.eqRefl _,.eqRefl _,(one_mul S).eqSymm,.eqRefl _]
  have root := scaled.eqTrans (root_weight_scale K two one N S (le_refl one) hS)
  unfold weight
  ipra_congr (GaussianRationalHorner.ofGaussian
      (ComplexLogarithmRemainder.scale (var 0) ComplexLogarithmRemainder.oneCode)
      (var 1) : PTm 2)
    with [root,.eqRefl _]
    using [ComplexLogarithmRemainder.scale,ComplexLogarithmRemainder.oneCode]

/-- At ordinate index `j`, the exact retained term uses the same signed
phase and real weight as the source on the original right mesh. -/
theorem term_on_original_mesh (q ordinal c l K p S H j N : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] term q ordinal c l K p j (S*H) S N ≐
      qmul (coefficient q ordinal c l N) (weightedPhase K p (two*S) S j (S*H) S N) :=
  qmul_congr (.eqRefl _) (qmul_congr (weight_on_original_mesh K S N hS).eqSymm (.eqRefl _))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPrimePowerEulerMesh
