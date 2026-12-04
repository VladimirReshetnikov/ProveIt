import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Left.RetainedLeftBinDiskFactorization
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Left.RetainedLeftOriginalChargeBudget

/-! # Supply the native count caps on every original signed left bin -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLeftBinCountCaps

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Analysis.GaussianRationalHorner (evaluate qzero)
open LeanProofs.IPRA.Analysis.GaussianRationalLowerBounds (lower)
open CountedDiskCauchyUnitCircle (unitCircleCap)
open RetainedLeftBinDiskCount (binaryMask selectedRadius)
open RetainedLeftBinDiskFactorization (fullProductLaw native_count_of_full_chart)
open RetainedLeftOriginalChargeBudget (nativeCountCaps)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- At every live absolute bin index, the chart and its leading coefficient
are observed at that same index as the original mask data. -/
def binChartBounds (mask : PTm 2) (q J R p : PTm n) (center chart lead : PTm (n+1)) : Fm PTm n :=
  let j : PTm (n+1) := var 0
  let roots := Syn.shift R
  let data := entry (Syn.shift p) j
  .all (lt j (succ (Syn.shift J)) ⟶
    (binaryMask mask roots data ⋏ (selectedRadius mask roots data center ⋏
      (fullProductLaw chart roots center lead ⋏
        (unitCircleCap chart (num 200*(Syn.shift q)*(j+num 8)*(j+num 8)) ⋏
          lower (evaluate chart qzero) one (num 8))))))

/-- The actual chart evidence pays every native count cap for this sign.
The weighted same-mark receiver consumes one such proof for each sign. -/
theorem native_count_caps_of_bin_charts (mask : PTm 2) (q J R p : PTm n) (center chart lead : PTm (n+1))
    (hq : Γ ⊢[PRAAx] le one q) (h : Γ ⊢[PRAAx] binChartBounds mask q J R p center chart lead) :
    Γ ⊢[PRAAx] nativeCountCaps mask q J R p := by
  refine .allI (.impI ?_)
  let j : PTm (n+1) := var 0
  let live := lt j (succ (Syn.shift J))
  let Δ := live :: Γ.map Fm.shift
  have qpos : Δ ⊢[PRAAx] le one (Syn.shift q) := by
    simpa only [Δ,Fm.shift,Syn.shift,subst_le,one,PTm.subst_succ,PTm.subst_zero] using hq.shift.wk
  have data := h.allOpen.wk.impE (Prf.hyp0 : Δ ⊢[PRAAx] live)
  exact native_count_of_full_chart mask (Syn.shift q) j (Syn.shift R) (entry (Syn.shift p) j) center chart lead
    qpos data.andE₁ data.andE₂.andE₁ data.andE₂.andE₂.andE₁ data.andE₂.andE₂.andE₂.andE₁ data.andE₂.andE₂.andE₂.andE₂

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLeftBinCountCaps
