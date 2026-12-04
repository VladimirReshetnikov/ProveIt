import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalChartProduct
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalMarkOfCenters
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Nonprincipal.Taylor.NonprincipalExponentTaylorSplit
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Taylor.PrincipalTaylorSplit

/-! The original bounded mark search using the actual returned split. -/

set_option autoImplicit false
set_option maxHeartbeats 480000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalMarkOfSplit

open_ipra
open LeanProofs.IPRA.Analysis
open CountedDiskCauchyUnitCircle (unitCircleCap)
open GaussianRationalHorner (evaluate qzero)
open GaussianRationalLowerBounds (lower)
open GaussianTaylorSplitCore (returnedRoots returned_status status)
open QuadraticTaylorSplit (horizon splitStage)
open RetainedHorizontalChartProduct (chartLeading splitChart split_chart_product)
open RetainedHorizontalDiskCountFromFullProduct (computed_count_power_of_full_product)
open RetainedHorizontalMarkOfCenters (find_mark_of_disk_power_bounds)
open RetainedHorizontalMarkSearch (eligible findMark)
open RetainedRadiusMark (radiusMark)
open RetainedSelectedMeshSchedule (reportHeightDivisions)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The two norm inequalities required on a single normalized chart of
the actual returned split. -/
def normBounds (q J P : PTm n) : Fm PTm n :=
  unitCircleCap P (num 200*q*(J+num 8)*(J+num 8)) ⋏ lower (evaluate P qzero) one (num 8)

theorem computed_mark_of_split (q J S B T : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hs : Γ ⊢[PRAAx] status S B ≐ one)
    (ht : Γ ⊢[PRAAx] normBounds q J (splitChart S B T J true))
    (hb : Γ ⊢[PRAAx] normBounds q J (splitChart S B T J false)) :
    let R := returnedRoots S B T
    let a := radiusMark J R true
    let c := radiusMark J R false
    let b := findMark q J R a c
    Γ ⊢[PRAAx] le b (reportHeightDivisions R) ⋏ eligible q J R a c b := by
  intro R a c b
  have count (top : Bool) (h : Γ ⊢[PRAAx] normBounds q J (splitChart S B T J top)) :=
    computed_count_power_of_full_product q J R (splitChart S B T J top) (chartLeading S B T) top
      (split_chart_product S B T J top hs) h.andE₁ h.andE₂
  exact find_mark_of_disk_power_bounds q J R a c hq (count true ht) (count false hb)

def principalChart (q J k : PTm n) (top : Bool) : PTm n :=
  splitChart (PrincipalTaylorSplit.source q J (succ k)) (horizon q J (succ k)) (splitStage q J k) J top

def nonprincipalChart (C q h J k : PTm n) (top : Bool) : PTm n :=
  splitChart (NonprincipalExponentTaylorSplit.source C q h J (succ k))
    (horizon q J (succ k)) (splitStage q J k) J top

/-- The principal branch uses precisely the roots returned at the
original report stage. -/
theorem principal_computed_mark (q J k : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hs : Γ ⊢[PRAAx] PrincipalTaylorSplit.status q J k ≐ one)
    (ht : Γ ⊢[PRAAx] normBounds q J (principalChart q J k true))
    (hb : Γ ⊢[PRAAx] normBounds q J (principalChart q J k false)) :
    let R := PrincipalTaylorSplit.roots q J k
    let a := radiusMark J R true
    let c := radiusMark J R false
    let b := findMark q J R a c
    Γ ⊢[PRAAx] le b (reportHeightDivisions R) ⋏ eligible q J R a c b :=
  computed_mark_of_split q J _ _ _ hq ((returned_status _ _ _).eqSymm.eqTrans hs) ht hb

/-- The nonprincipal branch uses the original exponent table and the
same root packet as the retained contour program. -/
theorem nonprincipal_computed_mark (C q h J k : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hs : Γ ⊢[PRAAx] NonprincipalExponentTaylorSplit.status C q h J k ≐ one)
    (ht : Γ ⊢[PRAAx] normBounds q J (nonprincipalChart C q h J k true))
    (hb : Γ ⊢[PRAAx] normBounds q J (nonprincipalChart C q h J k false)) :
    let R := NonprincipalExponentTaylorSplit.roots C q h J k
    let a := radiusMark J R true
    let c := radiusMark J R false
    let b := findMark q J R a c
    Γ ⊢[PRAAx] le b (reportHeightDivisions R) ⋏ eligible q J R a c b :=
  computed_mark_of_split q J _ _ _ hq ((returned_status _ _ _).eqSymm.eqTrans hs) ht hb

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalMarkOfSplit
