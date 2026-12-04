import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.Estimates.GaussianRationalFiniteLowerProduct
import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Certificates.CountedDiskRationalBlaschke

/-! # Lower bounds on the normalized rational disk factor product -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskRationalBlaschkeProduct

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianRationalMetric (qsub bounded)
open GaussianRationalLowerBounds (lower lower_congr)
open GaussianRationalFiniteLowerProduct (factorsLower uniform_product_lower)
open GaussianRationalFiniteProduct (qprod)
open CountedDiskRationalBlaschke (factor factor_lower subst_factor)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def factorBody : PTm 2 :=
  factor (entry (fstT (var 1)) (var 0)) (sndT (var 1))

def rootProduct (R N z : PTm n) : PTm n := qprod factorBody N (pairT R z)

/-- Every active occurrence is in the selected root disk and has the
prescribed normalized distance from the query. -/
def rootGuard (R N z B : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶
    bounded (entry (Syn.shift R) (var 0)) (num 14) (num 15) ⋏
    lower (qsub (Syn.shift z) (entry (Syn.shift R) (var 0))) one (Syn.shift B))

theorem factor_at (R z i : PTm n) :
    Γ ⊢[PRAAx] inst2 factorBody i (pairT R z) ≐ factor (entry R i) z := by
  simp only [factorBody, inst2, subst_factor, subst_entry, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  have root : Γ ⊢[PRAAx] entry (fstT (pairT R z)) i ≐ entry R i := by
    ipra_congr (entry (var 0) (var 1) : PTm 2) with [fst_pair R z, .eqRefl i] using [subst_entry]
  ipra_congr (factor (var 0) (var 1) : PTm 2) with [root, snd_pair R z] using [subst_factor]

/-- Each root row contributes once to the exact fold, so a list of length
N loses precisely the Nth power of the one-factor bound. -/
theorem product_lower (R N z B : PTm n)
    (hz : Γ ⊢[PRAAx] bounded z (num 4) (num 5)) (hB : Γ ⊢[PRAAx] le one B)
    (hg : Γ ⊢[PRAAx] rootGuard R N z B) :
    Γ ⊢[PRAAx] lower (rootProduct R N z) one (pw (two*B) N) := by
  have each : Γ ⊢[PRAAx] factorsLower factorBody N (pairT R z) (two*B) := by
    refine .allI (.impI ?_)
    let Δ := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift
    have hz' : Δ ⊢[PRAAx] bounded (Syn.shift z) (num 4) (num 5) := by
      simpa only [Fm.shift, Syn.shift, GaussianRationalMetric.subst_bounded, PTm.subst_num] using hz.shift.wk
    have hB' : Δ ⊢[PRAAx] le one (Syn.shift B) := (Order.shift_one_le hB).wk
    have hroot : Δ ⊢[PRAAx] bounded (entry (Syn.shift R) (var 0)) (num 14) (num 15) ⋏
        lower (qsub (Syn.shift z) (entry (Syn.shift R) (var 0))) one (Syn.shift B) :=
      hg.allOpen.wk.impE Prf.hyp0
    have low := factor_lower _ _ one _ hroot.andE₁ hz' hB' hroot.andE₂
    change Δ ⊢[PRAAx] lower (inst2 factorBody (var 0) (Syn.shift (pairT R z))) one (Syn.shift (two*B))
    simp only [Syn.shift, subst_pairT, PTm.subst_mul, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
    exact lower_congr (factor_at (Syn.shift R) (Syn.shift z) (var 0)).eqSymm (.eqRefl _) (.eqRefl _) low
  exact uniform_product_lower factorBody N (pairT R z) (two*B)
    (Common.one_le_mul _ _ Common.one_le_two hB) each

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskRationalBlaschkeProduct
