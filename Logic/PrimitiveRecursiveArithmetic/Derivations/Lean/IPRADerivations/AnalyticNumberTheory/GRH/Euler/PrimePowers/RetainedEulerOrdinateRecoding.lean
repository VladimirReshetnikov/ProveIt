import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.RetainedPhaseOrdinateRecoding
import IPRADerivations.AnalyticNumberTheory.GRH.Euler.PrimePowers.RetainedPrimePowerEulerName

/-! Exact ordinate recoding invariance for the original finite Euler
prefixes and the canonical Euler name. -/

set_option autoImplicit false
set_option maxHeartbeats 510000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedEulerOrdinateRecoding

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexQuarticVariation (weightedPhase)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianCoefficientNameBounds (unit)
open ComplexQuarticDyadicTail (dyadic)
open RetainedPrimePowerEulerName (charClock clock shell prefix_against_name)
open RetainedPrimePowerEulerLine (term data subst_data body body_at prefixSample)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem weighted_phase_scaled (K p a b tpos tneg D m N : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] weightedPhase K p a b tpos tneg D N ≐
      weightedPhase K p a b (tpos*m) (tneg*m) (D*m) N :=
  qmul_congr (.eqRefl _) (RetainedPhaseOrdinateRecoding.sample_scaled p N tpos tneg D m hD hm)

theorem term_scaled (q ordinal c l K p tpos tneg D m N : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] term q ordinal c l K p tpos tneg D N ≐
      term q ordinal c l K p (tpos*m) (tneg*m) (D*m) N :=
  qmul_congr (.eqRefl _) (weighted_phase_scaled K p two one tpos tneg D m N hD hm)

/-- Every finite prefix is exactly invariant under proportional
recoding at its original cutoff and observation clocks. -/
theorem prefix_scaled (M q ordinal c l K p tpos tneg D m : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] prefixSample M q ordinal c l K p tpos tneg D ≐
      prefixSample M q ordinal c l K p (tpos*m) (tneg*m) (D*m) := by
  refine GaussianRationalFiniteSum.sum_congr_bounded body body M
    (data q ordinal c l K p tpos tneg D) (data q ordinal c l K p (tpos*m) (tneg*m) (D*m)) (.allI (.impI ?_))
  simp only [Syn.shift,subst_data,LeanProofs.IPRA.PTm.subst_mul]
  let sh (u : PTm n) := Syn.shift u
  let i : PTm (n+1) := var 0
  let Δ := lt i (sh M) :: Γ.map Fm.shift
  have first := body_at (Γ := Δ) (sh q) (sh ordinal) (sh c) (sh l) (sh K) (sh p) (sh tpos) (sh tneg) (sh D) i
  have next := term_scaled (Γ := Δ) (sh q) (sh ordinal) (sh c) (sh l) (sh K) (sh p)
    (sh tpos) (sh tneg) (sh D) (sh m) (succ i) (Order.shift_one_le hD).wk (Order.shift_one_le hm).wk
  have last := body_at (Γ := Δ) (sh q) (sh ordinal) (sh c) (sh l) (sh K) (sh p)
    (sh tpos*sh m) (sh tneg*sh m) (sh D*sh m) i
  exact first.eqTrans (next.eqTrans last.eqSymm)

theorem euler_sample_scaled (s q ordinal tpos tneg D m : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] RetainedPrimePowerEulerName.sample s q ordinal tpos tneg D ≐
      RetainedPrimePowerEulerName.sample s q ordinal (tpos*m) (tneg*m) (D*m) :=
  prefix_scaled _ _ _ _ _ _ _ tpos tneg D m hD hm

/-- The original canonical Euler name has identical exact samples
before and after the proportional ordinate recoding. -/
theorem euler_name_scaled (s q ordinal tpos tneg D m : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx]
      ap2 RetainedPrimePowerEulerName.nameF s (RetainedPrimePowerEulerName.data q ordinal tpos tneg D) ≐
      ap2 RetainedPrimePowerEulerName.nameF s
        (RetainedPrimePowerEulerName.data q ordinal (tpos*m) (tneg*m) (D*m)) :=
  (RetainedPrimePowerEulerName.sample_at s q ordinal tpos tneg D).eqTrans
    ((euler_sample_scaled s q ordinal tpos tneg D m hD hm).eqTrans
      (RetainedPrimePowerEulerName.sample_at s q ordinal (tpos*m) (tneg*m) (D*m)).eqSymm)

/-- A later finite prefix in the refined ordinate code compares
directly with the original canonical Euler name at the coarse code. -/
theorem scaled_prefix_against_name (s X q ordinal c l K p tpos tneg D m : PTm n)
    (hs : Γ ⊢[PRAAx] RetainedPrimePowerEulerName.source q ordinal D)
    (hm : Γ ⊢[PRAAx] le one m) (hX : Γ ⊢[PRAAx] le (dyadic (shell s)) X)
    (hc : Γ ⊢[PRAAx] le (charClock s) c) (hl : Γ ⊢[PRAAx] le (clock s) l)
    (hK : Γ ⊢[PRAAx] le (clock s) K) (hp : Γ ⊢[PRAAx] le (clock s) p) :
    Γ ⊢[PRAAx] distanceBounded (prefixSample X q ordinal c l K p (tpos*m) (tneg*m) (D*m))
      (ap2 RetainedPrimePowerEulerName.nameF s (RetainedPrimePowerEulerName.data q ordinal tpos tneg D))
      one (unit s) := by
  have hD := hs.andE₂.andE₂
  have refined : Γ ⊢[PRAAx] RetainedPrimePowerEulerName.source q ordinal (D*m) :=
    .andI hs.andE₁ (.andI hs.andE₂.andE₁ (positive_product _ _ hD hm))
  exact distance_congr (.eqRefl _) (euler_name_scaled s q ordinal tpos tneg D m hD hm).eqSymm
    (.eqRefl _) (.eqRefl _)
    (prefix_against_name s X q ordinal c l K p (tpos*m) (tneg*m) (D*m) refined hX hc hl hK hp)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedEulerOrdinateRecoding
