import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Samples.PrincipalRawBoundaryBudget
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Samples.PrincipalRawBoundaryReportArithmetic

/-! The exact principal raw cutoff fits the original horizontal
circle magnitude at real part at least 1/32. -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPrincipalCircleBudget

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (bounded_radius_mono_one unit)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalHorner (qzero)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalPowerDifference (distance_refl_zero)
open PrincipalMeanFreePrefix (baseRegularized centeredHead centered_modulus_one subst_centeredHead regularizingFactor)
open PrincipalRawBoundaryBudget (regularized_cap_unit regularized_cap_of_centered)
open PrincipalRawBoundaryReportArithmetic (initialBlocks initial_alignment)
open PrincipalTaylorSharedObservation (rawCorrected)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

def circleCap (q J : PTm n) : PTm n := num 200*q*((J+num 8)*(J+num 8))
def initial (q J : PTm n) : PTm n := initialBlocks q (J+num 5)

private theorem prefix_budget (q J V : PTm n)
    (hV : Γ ⊢[PRAAx] le (q*V) (num 10*(J+num 8)+q)) :
    let B := J+num 8
    let C := J+num 6
    Γ ⊢[PRAAx] le (two*(q*V)*(C+one)) (num 20*(B*B)+q*(B*B)) := by
  intro B C
  have c : Γ ⊢[PRAAx] le (C+one) B :=
    le_of_eq_add (d := one) (by dsimp only [B,C]; ipra_ring)
  have b : Γ ⊢[PRAAx] le two B := le_of_eq_add (d := J+num 6) (by dsimp only [B]; ipra_ring)
  have v : Γ ⊢[PRAAx] le (q*V) (num 10*B+q) := hV
  have hc := Common.mul_le_mul (mul_le_mul_left two v) c
  have hb := mul_le_mul_left (q*B) b
  ipra_le sl hc + sl hb

private theorem squareRoom (J : PTm n) :
    Γ ⊢[PRAAx] le (num 64) ((J+num 8)*(J+num 8)) :=
  le_congr (by ipra_ring) (.eqRefl _) (Common.mul_le_mul (le_add_left (num 8) J) (le_add_left (num 8) J))

private theorem budget_at_least_two (q J V : PTm n)
    (hq : Γ ⊢[PRAAx] le two q)
    (hV : Γ ⊢[PRAAx] le (q*V) (num 10*(J+num 8)+q)) :
    let B := J+num 8
    let C := J+num 6
    let R := J+num 5
    let E := num 32*(num 5*(B*B)+one)
    Γ ⊢[PRAAx] le (C*(num 32*(q*(num 3*R+num 5)))+E+two*(q*V)*(C+one)+num 3)
      (circleCap q J) := by
  intro B C R E
  have c : Γ ⊢[PRAAx] le C B :=
    le_of_eq_add (d := two) (by dsimp only [B,C]; ipra_ring)
  have r : Γ ⊢[PRAAx] le (num 3*R+num 5) (num 3*B) :=
    le_of_eq_add (d := num 4) (by dsimp only [R,B]; ipra_ring)
  have h := Common.mul_le_mul c (mul_le_mul_left (num 32) (mul_le_mul_left q r))
  have pre : Γ ⊢[PRAAx] le (two*(q*V)*(C+one)) (num 20*(B*B)+q*(B*B)) := prefix_budget q J V hV
  have big : Γ ⊢[PRAAx] le (num 64) (q*(B*B)) :=
    le_congr (one_mul (num 64)) (.eqRefl _)
      (Common.mul_le_mul (le_trans Common.one_le_two hq) (squareRoom J))
  change Γ ⊢[PRAAx] le (C*(num 32*(q*(num 3*R+num 5)))+
    num 32*(num 5*(B*B)+one)+two*(q*V)*(C+one)+num 3) (num 200*q*(B*B))
  ipra_le sl h + sl pre + 90*𝔞 (B*B)*sl hq + sl big + 12*sl (zero_le (q*(B*B))) + 29

private theorem budget_at_one (q J V : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ one)
    (hV : Γ ⊢[PRAAx] le (q*V) (num 10*(J+num 8)+q)) :
    let B := J+num 8
    let C := J+num 6
    let E := num 32*(num 5*(B*B)+one)
    Γ ⊢[PRAAx] le (C*zero+E+two*(q*V)*(C+one)+num 3) (circleCap q J) := by
  intro B C E
  have pre : Γ ⊢[PRAAx] le (two*(q*V)*(C+one)) (num 20*(B*B)+B*B) :=
    le_congr (.eqRefl _) (congrAdd (.eqRefl _)
      ((congrMul hq (.eqRefl (B*B))).eqTrans (one_mul _))) (prefix_budget q J V hV)
  have sq : Γ ⊢[PRAAx] le (num 64) (B*B) := squareRoom J
  have target : Γ ⊢[PRAAx] circleCap q J ≐ num 200*(B*B) :=
    (congrMul (congrMul (.eqRefl (num 200)) hq) (.eqRefl (B*B))).eqTrans
      (congrMul (Common.mul_one_right _) (.eqRefl _))
  apply le_congr (.eqRefl _) target.eqSymm
  dsimp only [E]
  ipra_le sl pre + sl sq + 18*sl (zero_le (B*B)) + 29

private theorem spend_reserve (X M : PTm n) (h : Γ ⊢[PRAAx] le (X+num 3) M) :
    Γ ⊢[PRAAx] le X (monus M (num 3)) := by
  have h3 : Γ ⊢[PRAAx] le (num 3) M := le_trans (le_add_left _ _) h
  exact le_of_add_le_add_right
    (le_congr (.eqRefl _) ((eq_add_of_le h3).eqTrans (add_comm _ _)) h)

/-- Once the original pole tail is paid, the sharper finite Abel
budget leaves three units for the exact scorer and split transfers. -/
theorem raw_circle_cap (q J M K p a b tpos tneg den A z : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hb : Γ ⊢[PRAAx] le one b)
    (hab : Γ ⊢[PRAAx] le b (num 32*a)) (hd : Γ ⊢[PRAAx] le one den)
    (hp : Γ ⊢[PRAAx] le one p) (hM : Γ ⊢[PRAAx] le (q*M) (unit p)) :
    let B := J+num 8
    let C := J+num 6
    let R := J+num 5
    let V := initial q J
    let E := num 32*(num 5*(B*B)+one)
    (Γ ⊢[PRAAx] le V M) →
    (Γ ⊢[PRAAx] bounded (ComplexPhase.coefficient tpos tneg den) R one) →
    (Γ ⊢[PRAAx] bounded (regularizingFactor A z) C one) →
    (Γ ⊢[PRAAx] distanceBounded (baseRegularized (q*M) K p a b tpos tneg den A z)
      (baseRegularized (q*V) K p a b tpos tneg den A z) E one) →
    (Γ ⊢[PRAAx] bounded (rawCorrected (q*M) q K p a b tpos tneg den A z)
      (monus (circleCap q J) (num 3)) one) := by
  intro B C R V E hV hR hC hE
  have alignment := initial_alignment q (J+num 5) hq
  have upper : Γ ⊢[PRAAx] le (q*V) (num 10*B+q) :=
    le_congr (.eqRefl _) (by dsimp only [B]; ipra_ring) alignment.andE₂.andE₂
  have room : Γ ⊢[PRAAx] le R (q*V) :=
    le_trans (le_of_eq_add (d := num 9*J+num 75) (by dsimp only [R]; ipra_ring)) alignment.andE₂.andE₁
  refine (lt_or_eq_of_le hq).orE ?_ ?_
  · let Δ := lt one q :: Γ
    have htwo : Δ ⊢[PRAAx] le two q := Prf.hyp0
    have split := regularized_cap_unit (Γ := Δ) M V q K p a b tpos tneg den A z C R (num 32) E
      hq.wk alignment.andE₁.wk hV.wk hb.wk hab.wk hd.wk (Common.one_le_succ (num 31)) hp.wk
      hR.wk room.wk hM.wk hC.wk hE.wk
    exact bounded_radius_mono_one (spend_reserve _ _ (budget_at_least_two q J V htwo upper.wk)) split
  · let Δ := (one ≐ q) :: Γ
    have hOne : Δ ⊢[PRAAx] q ≐ one := Prf.hyp0.eqSymm
    have vanish (N : PTm n) : Δ ⊢[PRAAx] centeredHead N q K p a b tpos tneg den ≐ qzero := by
      have same : Δ ⊢[PRAAx] centeredHead N q K p a b tpos tneg den ≐ centeredHead N one K p a b tpos tneg den := by
        ipra_congr (centeredHead (var 0) (var 1) (var 2) (var 3) (var 4)
          (var 5) (var 6) (var 7) (var 8) : PTm 9)
          with [.eqRefl _,hOne,.eqRefl _,.eqRefl _,.eqRefl _,.eqRefl _,.eqRefl _,.eqRefl _,.eqRefl _]
      exact same.eqTrans (centered_modulus_one N K p a b tpos tneg den)
    have tail := distance_congr (vanish (q*M)).eqSymm (vanish (q*V)).eqSymm (.eqRefl _) (.eqRefl _)
      (distance_refl_zero qzero one (le_refl one))
    exact bounded_radius_mono_one (spend_reserve _ _ (budget_at_one q J V hOne upper.wk))
      (regularized_cap_of_centered M V q K p a b tpos tneg den A z C zero E
        hq.wk alignment.andE₁.wk hp.wk hd.wk hC.wk tail hE.wk)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPrincipalCircleBudget
