import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.Taylor.QuarticTaylorRightScan
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Bordering.TerminalMarkedRankNumerals

/-!
# Right-box exclusion as an object formula

The scan returns its length precisely when every indexed entry fails
the right-box test. This bounded formula can be used in the object
calculus after proving the scan's sentinel equation.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.QuarticTaylorRightExclusion

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open QuarticTaylorRightScan (test subst_test scan subst_scan scan_bound scan_hit scan_rejects_earlier
  inBox_of_test_zero test_zero_of_inBox)
open TerminalMarkedRankNumerals (prove_eq_at_numerals)

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Every listed root fails the literal rational box test. -/
def rightBoxExclusion (R L H : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift (length R)) ⟶
    neg (test (Syn.shift L) (Syn.shift H) (entry (Syn.shift R) (var 0)) ≐ zero))

/-- Instantiate the bounded exclusion at an in-range root-table index. -/
theorem right_box_exclusion_at (R L H i : PTm n) (allRejected : Γ ⊢[PRAAx] rightBoxExclusion R L H)
    (hi : Γ ⊢[PRAAx] lt i (length R)) : Γ ⊢[PRAAx] neg (test L H (entry R i) ≐ zero) := by
  have h : Γ ⊢[PRAAx] lt i (length R) ⟶ neg (test L H (entry R i) ≐ zero) := by
    simpa only [rightBoxExclusion,neg,Fm.subst_imp,Fm.subst_eq,Fm.subst_bot,subst_lt,subst_test,
      subst_entry,ConciseIPRA.PTm.subst_zero,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift]
      using allRejected.allE i
  exact .impE h hi

/-- A sentinel equation supplies the bounded right-box exclusion. -/
theorem right_box_exclusion_of_sentinel (R L H : PTm n)
    (sentinel : Γ ⊢[PRAAx] scan R L H ≐ length R) : Γ ⊢[PRAAx] rightBoxExclusion R L H := by
  refine .allI (.impI ?_)
  let Δ := lt (var 0) (Syn.shift (length R)) :: Γ.map Fm.shift
  have eq : Δ ⊢[PRAAx] scan (Syn.shift R) (Syn.shift L) (Syn.shift H) ≐ Syn.shift (length R) := by
    simpa only [Δ,Fm.shift,Fm.subst_eq,Syn.shift,subst_scan] using sentinel.shift.wk
  have ind := lt_congr (.eqRefl _) eq.eqSymm (Prf.hyp0 : Δ ⊢[PRAAx] lt (var 0) (Syn.shift (length R)))
  have reject := scan_rejects_earlier (Syn.shift R) (Syn.shift L) (Syn.shift H) (var 0) ind
  exact .impI (.impE reject.wk (inBox_of_test_zero _ _ _ Prf.hyp0))

/-- The length sentinel is equivalent to rejection at every listed root. -/
theorem scan_sentinel_iff_exclusion (R L H : PTm n) : Γ ⊢[PRAAx]
    Fm.iff (scan R L H ≐ length R) (rightBoxExclusion R L H) := by
  refine .andI (.impI (right_box_exclusion_of_sentinel R L H Prf.hyp0)) (.impI ?_)
  refine .orE (lt_or_eq_of_le (scan_bound R L H)) ?_ Prf.hyp0
  let Δ := lt (scan R L H) (length R) :: rightBoxExclusion R L H :: Γ
  have rejected := right_box_exclusion_at (Γ := Δ) R L H (scan R L H) Prf.hyp1 Prf.hyp0
  have hit := scan_hit (Γ := Δ) R L H Prf.hyp0
  exact .botE _ (.impE rejected (test_zero_of_inBox _ _ _ hit))

/-- At a specified valuation, a true scan sentinel yields a closed iPRA exclusion proof. -/
theorem prove_exclusion_at_numerals (R L H : PTm n) (e : Fin n → ℕ)
    (sentinel : termValue (scan R L H) e = termValue (length R) e) :
    let σ : Fin n → PTm 0 := fun i => num (e i)
    ([] : List (Fm PTm 0)) ⊢[PRAAx] rightBoxExclusion
      (Syn.subst σ R) (Syn.subst σ L) (Syn.subst σ H) := by
  let σ : Fin n → PTm 0 := fun i => num (e i)
  have h : ([] : List (Fm PTm 0)) ⊢[PRAAx] scan (Syn.subst σ R) (Syn.subst σ L) (Syn.subst σ H)
      ≐ length (Syn.subst σ R) := by
    simpa only [σ,subst_scan,subst_length] using prove_eq_at_numerals _ _ e sentinel
  exact (scan_sentinel_iff_exclusion _ _ _).iffMp h

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.QuarticTaylorRightExclusion
