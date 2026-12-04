import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Gaussian.GaussianEulerCorrectionDistance
import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Euler.ChangedLevelCorrectionName

/-! # Radius of the literal rows of the named correction table -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ChangedLevelNamedTableBounds

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bound_congr)
open GaussianEulerCorrection (factor factorBounds mask_cases factor_active factor_inactive subst_factor)
open ChangedLevelNamedFactorTable (table table_factor_at subst_table)
open ChangedLevelCorrectionName (factorF factorData factor_sample_active factor_sample_inactive factor_bound source subst_source)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem named_table_bounds (s q m Q ordinal a b tpos tneg den : PTm n)
    (hQ : Γ ⊢[PRAAx] Q ≐ q*m) (h : Γ ⊢[PRAAx] source q ordinal b den) :
    Γ ⊢[PRAAx] factorBounds Q (table s q m ordinal a b tpos tneg den) ChangedLevelEulerFactorName.radius := by
  refine .allI (.impI ?_)
  let sh (x : PTm n) := Syn.shift x
  let p : PTm (n+1) := var 0
  let Δ := lt p (Syn.shift (succ Q)) :: Γ.map Fm.shift
  let Z := table (sh s) (sh q) (sh m) (sh ordinal) (sh a) (sh b) (sh tpos) (sh tneg) (sh den)
  let M := sh q*sh m
  have hQ' : Δ ⊢[PRAAx] sh Q ≐ M := by
    simpa only [Δ,sh,M,Fm.shift,Fm.subst_eq,Syn.shift,PTm.subst_mul] using hQ.shift.wk
  have hp : Δ ⊢[PRAAx] lt p (succ M) :=
    lt_congr (.eqRefl _) (congrSucc hQ') (by simpa only [Δ,sh,p,Syn.shift,ConciseIPRA.PTm.subst_succ]
      using (Prf.hyp0 : Δ ⊢[PRAAx] lt p (Syn.shift (succ Q))))
  have h' : Δ ⊢[PRAAx] source (sh q) (sh ordinal) (sh b) (sh den) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,subst_source] using h.shift.wk
  have raw := factor_bound (sh s) (sh q) (sh m) (sh ordinal) (sh a) (sh b) (sh tpos) (sh tneg) (sh den) p h'
  have same : Δ ⊢[PRAAx] factor (sh Q) p (entry Z p) ≐ factor M p (entry Z p) := by
    ipra_congr (factor (var 0) (var 1) (var 2) : PTm 3) with [hQ',.eqRefl p,.eqRefl (entry Z p)] using [subst_factor]
  have read : Δ ⊢[PRAAx] factor M p (entry Z p) ≐ ap2 factorF (sh s)
      (factorData (sh q) (sh m) (sh ordinal) (sh a) (sh b) (sh tpos) (sh tneg) (sh den) p) := by
    refine .orE (mask_cases M p) ?_ ?_
    · exact (factor_inactive M p (entry Z p) Prf.hyp0).eqTrans
        (factor_sample_inactive (sh s) (sh q) (sh m) (sh ordinal) (sh a) (sh b) (sh tpos) (sh tneg) (sh den) p
          Prf.hyp0).eqSymm
    · exact (factor_active M p (entry Z p) Prf.hyp0).eqTrans
        ((table_factor_at (sh s) (sh q) (sh m) (sh ordinal) (sh a) (sh b) (sh tpos) (sh tneg) (sh den) p hp.wk).eqTrans
          (factor_sample_active (sh s) (sh q) (sh m) (sh ordinal) (sh a) (sh b) (sh tpos) (sh tneg) (sh den) p
            Prf.hyp0).eqSymm)
  simpa only [Δ,p,sh,Z,Syn.shift,subst_table,ChangedLevelEulerFactorName.radius,one,pw,num,subst_ap2,
    PTm.subst_add,PTm.subst_mul,ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero] using
    bound_congr (same.eqTrans read).eqSymm (.eqRefl _) (.eqRefl _) raw

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ChangedLevelNamedTableBounds
