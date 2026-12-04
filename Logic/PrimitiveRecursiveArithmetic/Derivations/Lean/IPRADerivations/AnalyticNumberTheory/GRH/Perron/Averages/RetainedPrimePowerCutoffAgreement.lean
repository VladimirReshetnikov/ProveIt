import IPRADerivations.AnalyticNumberTheory.GRH.Perron.Schedule.RetainedPrimePowerCoefficients
import IPRADerivations.AnalyticNumberTheory.GRH.Euler.PrimePowers.PrimePowerCutoffTable

/-! Agreement between the retained prime-power coefficients and the compiled cutoff table. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPrimePowerCutoffAgreement

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (lt_pw prime_congr)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.FiniteSetExponential (pair_lt pair_fst pair_snd)
open LeanProofs.IPRA.Combinatorics.BinomialTheorem (congrPw)
open PrimePowerCutoffTable
  (baseAt exponentAt powerAt retainedIndices retainedCount retainedPosition cutoffTable
    cutoff_lists_candidate cutoff_table_row cutoff_retained)
open RetainedPrimePowerCoefficients
  (base exponent indicator coefficient indicator_support coefficient_at_power subst_coefficient)
open ChangedLevelCharacterSamples (sample subst_sample)
open ComplexPhase (logSample subst_logSample)
open GaussianRationalHorner (qmul)
open GaussianRationalSyntheticDivision (qmul_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The row at each active coefficient occurs in the literal compiled
cutoff list, at the rank of its original base/exponent encoding. -/
theorem active_position_at_cutoff (Y N : PTm n)
    (hN : Γ ⊢[PRAAx] le N Y) (active : Γ ⊢[PRAAx] indicator N ≐ one) :
    let i := base N*succ Y+exponent N
    let j := retainedPosition Y i
    Γ ⊢[PRAAx] lt j (retainedCount Y) ⋏ entry (cutoffTable Y) j ≐ pairT (base N) N := by
  let p := base N
  let e := exponent N
  let i := p*succ Y+e
  have support := indicator_support N active
  have prime := support.andE₁
  have power := support.andE₂.andE₂
  have h₂ : Γ ⊢[PRAAx] le two N :=
    le_congr (.eqRefl _) power (le_trans prime.andE₁
      (le_congr (pw_one p) (.eqRefl _) (AnalyticNumberTheory.PowerCleared.pw_le_exp
        (AnalyticNumberTheory.ValuationMul.p_pos prime.andE₁) support.andE₂.andE₁)))
  have pY := Order.lt_succ_of_le (le_trans (RetainedPrimePowerCoefficients.base_divides N h₂).andE₂ hN)
  have eY := Order.lt_succ_of_le (le_trans (le_of_lt (lt_congr (.eqRefl _) power (lt_pw prime.andE₁ e))) hN)
  have live := pair_lt pY eY
  have den : Γ ⊢[PRAAx] succ Y ≐ succ (pred (succ Y)) := congrSucc (pred_succ Y).eqSymm
  have rb : Γ ⊢[PRAAx] baseAt Y i ≐ p := pair_fst den eY
  have re : Γ ⊢[PRAAx] exponentAt Y i ≐ e := pair_snd den eY
  have value : Γ ⊢[PRAAx] powerAt Y i ≐ N := (congrPw rb re).eqTrans power
  have found := cutoff_lists_candidate Y i live (prime_congr rb.eqSymm prime)
    (le_congr (.eqRefl _) re.eqSymm support.andE₂.andE₁) (le_congr value.eqSymm (.eqRefl _) hN)
  exact .andI found.andE₁ (found.andE₂.eqTrans (congrPairT rb value))

/-- Each row of the literal compiled cutoff carries the same
character/logarithm coefficient as the sum indexed by its power. -/
theorem coefficient_at_cutoff_row (q ordinal c p Y j : PTm n)
    (hj : Γ ⊢[PRAAx] lt j (retainedCount Y)) :
    let row := entry (cutoffTable Y) j
    Γ ⊢[PRAAx] coefficient q ordinal c p (sndT row) ≐
      qmul (sample q ordinal c (sndT row)) (logSample p (fstT row)) := by
  let row := entry (cutoffTable Y) j
  let i := entry (retainedIndices Y) j
  have source := cutoff_retained Y j hj
  have read := cutoff_table_row Y j hj
  have b : Γ ⊢[PRAAx] fstT row ≐ baseAt Y i := (congrFst read).eqTrans (fst_pair _ _)
  have v : Γ ⊢[PRAAx] sndT row ≐ powerAt Y i := (congrSnd read).eqTrans (snd_pair _ _)
  have old : Γ ⊢[PRAAx] coefficient q ordinal c p (sndT row) ≐ coefficient q ordinal c p (powerAt Y i) := by
    ipra_congr (coefficient (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
      with [.eqRefl _,.eqRefl _,.eqRefl _,.eqRefl _,v]
  have next := coefficient_at_power q ordinal c p (baseAt Y i) (exponentAt Y i) source.andE₁ source.andE₂.andE₁
  have character : Γ ⊢[PRAAx] sample q ordinal c (powerAt Y i) ≐ sample q ordinal c (sndT row) := by
    ipra_congr (sample (var 0) (var 1) (var 2) (var 3) : PTm 4)
      with [.eqRefl _,.eqRefl _,.eqRefl _,v.eqSymm]
  have log : Γ ⊢[PRAAx] logSample p (baseAt Y i) ≐ logSample p (fstT row) := by
    ipra_congr (logSample (var 0) (var 1) : PTm 2) with [.eqRefl _,b.eqSymm]
  exact old.eqTrans (next.eqTrans (qmul_congr character log))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPrimePowerCutoffAgreement
