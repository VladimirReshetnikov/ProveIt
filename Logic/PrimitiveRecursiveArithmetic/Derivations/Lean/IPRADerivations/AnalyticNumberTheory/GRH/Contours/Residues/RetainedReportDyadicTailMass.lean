import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedReportTailWeights

/-! Summation of the actual dyadic suffix weights at the original report cutoff. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedReportDyadicTailMass

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit subst_unit unit_positive)
open RetainedLeftBinWeights (weightDenominator subst_weightDenominator)
open RetainedReportTailWeights (tailWeight subst_tailWeight dyadic_tail_weight)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Weight of the original bins at or above `2^k*H` and through `J`. -/
def suffixWeight (J H k : PTm n) : PTm n :=
  let c := unit k*H
  tailWeight J H c (monus (succ J) c)

ipra_subst suffixWeight [subst_unit,subst_tailWeight]

def suffixBody : PTm 2 := suffixWeight (fstT (var 1)) (sndT (var 1)) (var 0)

theorem suffix_body_at (J H i : PTm n) :
    Γ ⊢[PRAAx] inst2 suffixBody i (pairT J H) ≐ suffixWeight J H i := by
  simp only [suffixBody,inst2,subst_suffixWeight,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_congr (suffixWeight (var 0) (var 1) (var 2) : PTm 3)
    with [fst_pair J H,snd_pair J H,.eqRefl i] using [subst_suffixWeight]

private def prefixLaw (J H r : PTm n) : Fm PTm n :=
  let D := num 10*weightDenominator J
  let S := ap2 (sumF suffixBody) r (pairT J H)
  le (unit r*S+D) (unit r*D)

ipra_subst prefixLaw [subst_unit,subst_ap2,subst_pairT,subst_weightDenominator]

/-- The sum of every finite prefix of the actual dyadic suffix weights is at most `10*D`. -/
theorem suffix_mass (J H r : PTm n) (hh : Γ ⊢[PRAAx] le (num 5) H) :
    Γ ⊢[PRAAx] le (ap2 (sumF suffixBody) r (pairT J H)) (num 10*weightDenominator J) := by
  let s (t : PTm n) := Syn.shift t
  let i : PTm (n+1) := var 0
  have all : Γ ⊢[PRAAx] .all (prefixLaw (s J) (s H) i) := by
    ipra_qfind (le_QF _ _) [s,i,subst_prefixLaw]
    · unfold prefixLaw
      let D := num 10*weightDenominator J
      have power : Γ ⊢[PRAAx] unit zero ≐ one := pw_zero two
      exact le_congr ((congrAdd (congrMul power (sum_zero _ _)) (.eqRefl D)).eqTrans (by ipra_ring)).eqSymm
        ((congrMul power (.eqRefl D)).eqTrans (one_mul D)).eqSymm (le_refl D)
    · let Δ := prefixLaw (s J) (s H) i :: Γ.map Fm.shift
      let D := num 10*weightDenominator (s J)
      let x := pairT (s J) (s H)
      let S := ap2 (sumF suffixBody) i x
      let T := inst2 suffixBody i x
      let U := unit i
      have ih : Δ ⊢[PRAAx] le (U*S+D) (U*D) := Prf.hyp0
      have hH : Δ ⊢[PRAAx] le (num 5) (s H) := by
        simpa only [s,Fm.shift,Syn.shift,subst_le,PTm.subst_num] using hh.shift.wk
      have point : Δ ⊢[PRAAx] le (U*T) (num 5*weightDenominator (s J)) :=
        le_congr (congrMul (.eqRefl _) (suffix_body_at (s J) (s H) i).eqSymm) (.eqRefl _)
          (dyadic_tail_weight (s J) (s H) i (monus (succ (s J)) (U*s H)) hH)
      have both := add_le_add₂ (mul_le_mul_left two ih) (mul_le_mul_left two point)
      have ordered : Δ ⊢[PRAAx] le ((U*two)*(S+T)+D) ((U*two)*D) :=
        le_of_add_le_add_right (c := D) (le_congr (by ipra_ring) (by dsimp only [D]; ipra_ring) both)
      have power : Δ ⊢[PRAAx] unit (succ i) ≐ U*two := pw_succ two i
      exact le_congr (congrAdd (congrMul power.eqSymm (sum_succ _ _ _).eqSymm) (.eqRefl D))
        (congrMul power.eqSymm (.eqRefl D)) ordered
  have final : Γ ⊢[PRAAx] prefixLaw J H r := by
    ipra_simpa_inst [s,i,subst_prefixLaw] using all.allE r
  unfold prefixLaw at final
  exact Common.mul_cancel_le (unit_positive r) (le_trans (le_add_right _ _) final)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedReportDyadicTailMass
