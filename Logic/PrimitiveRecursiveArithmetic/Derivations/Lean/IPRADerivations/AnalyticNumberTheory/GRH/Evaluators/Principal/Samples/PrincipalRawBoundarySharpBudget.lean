import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Samples.PrincipalRawBoundaryReportArithmetic
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Samples.PrincipalRawBoundaryBudget

/-! # Receive the paid aligned pole tail at the original report majorant -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRawBoundarySharpBudget

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit bounded_radius_mono_one)
open GaussianRationalMetric (bounded distanceBounded)
open PrincipalRawBoundaryBudget (regularized_cap)
open PrincipalRawBoundaryReportArithmetic (initialBlocks initial_alignment report_budget report_majorant)
open PrincipalMeanFreePrefix (baseRegularized regularizingFactor)
open PrincipalTaylorSharedObservation (rawCorrected)
open CountedGridResolutionTerm (majorantT)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Three transfer units fit the literal report majorant once the aligned
base-regularized tail has the sharper finite bound. -/
theorem cap_with_aligned_pole (q J M K p a b tpos tneg den A z : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hb : Γ ⊢[PRAAx] le one b)
    (hab : Γ ⊢[PRAAx] le b (num 16*a)) (hd : Γ ⊢[PRAAx] le one den)
    (hp : Γ ⊢[PRAAx] le one p) (hM : Γ ⊢[PRAAx] le (q*M) (unit p)) :
    let H := J+num 8
    let C := H+two
    let V := initialBlocks q H
    let B := H+num 3
    let E := num 16*(num 5*(B*B)+one)
    (Γ ⊢[PRAAx] le V M) →
    (Γ ⊢[PRAAx] bounded (ComplexPhase.coefficient tpos tneg den) C one) →
    (Γ ⊢[PRAAx] bounded (regularizingFactor A z) C one) →
    (Γ ⊢[PRAAx] distanceBounded (baseRegularized (q*M) K p a b tpos tneg den A z)
      (baseRegularized (q*V) K p a b tpos tneg den A z) E one) →
    (Γ ⊢[PRAAx] bounded (rawCorrected (q*M) q K p a b tpos tneg den A z)
      (monus (majorantT q J) (num 3)) one) := by
  intro H C V B E hV hphase hmul hPole
  let cap := C*(num 16*(q*(num 9*C+num 5)))+E+two*(q*V)*(C+one)
  let target := majorantT q J
  have hH : Γ ⊢[PRAAx] le (num 8) H := le_add_left _ _
  have initial := initial_alignment q H hq
  have phaseRoom : Γ ⊢[PRAAx] le C (q*V) :=
    le_trans (le_of_eq_add (d := num 9*H+num 28) (by dsimp only [C]; ipra_ring))
      initial.andE₂.andE₁
  have paid : Γ ⊢[PRAAx] le (cap+num 3) target :=
    le_congr (by dsimp only [cap,C]; ipra_ring) (report_majorant q J).eqSymm
      (report_budget q H V E hH initial.andE₂.andE₂ (le_refl E))
  have positive : Γ ⊢[PRAAx] le (num 3) target := le_trans (le_add_left _ _) paid
  have fit : Γ ⊢[PRAAx] le cap (monus target (num 3)) :=
    le_of_add_le_add_right
      (le_congr (.eqRefl _) ((eq_add_of_le positive).eqTrans (add_comm _ _)) paid)
  exact bounded_radius_mono_one fit
    (regularized_cap M V q K p a b tpos tneg den A z C C (num 16) E
      hq initial.andE₁ hV hb hab hd (Common.one_le_succ (num 15)) hp hphase phaseRoom hM hmul hPole)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRawBoundarySharpBudget
