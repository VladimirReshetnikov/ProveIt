import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalClearanceCount

/-! # Pay the original horizontal report budget from an area estimate -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 3400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalScoreEnvelope

open_ipra
open RetainedSelectedMeshSchedule (reportHeightDivisions safetyDenominator)
open RetainedHorizontalPassingMark (quadratureCount valueRounding)
open RetainedHorizontalCostBudget (costScore costLimit)
open RetainedHorizontalCostFold (diskCount)
open RetainedHorizontalReportCharge (denominator lowerNumerator upperNumerator)
open RetainedHorizontalFiniteAverage (poleMass fixedScore poleWeight scoreMass reportLimit score_mass_split)
open RetainedHorizontalMarkSearch (findMark eligible)
open RetainedHorizontalClearanceCount (find_mark_of_scaled_score_mass)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem constant_charge_bound (B lo hi : PTm n)
    (hB : Γ ⊢[PRAAx] le B lo)
    (width : Γ ⊢[PRAAx] num 16*hi ≐ num 16*lo+B) :
    Γ ⊢[PRAAx] le (num 1700*hi+num 4*B) (num 1820*lo) := by
  have circ : Γ ⊢[PRAAx] le (num 16*hi) (num 17*lo) :=
    le_congr width.eqSymm (by ipra_ring) (add_le_add_left _ hB)
  let L := (num 1700*num 17+num 4*num 16)*lo
  have small : Γ ⊢[PRAAx] le (num 16*(num 1700*hi+num 4*B)) L :=
    le_congr (by ipra_ring) (by unfold L; ipra_ring)
      (add_le_add₂ (mul_le_mul_left (num 1700) circ) (mul_le_mul_left (num 4*num 16) hB))
  have sum : Γ ⊢[PRAAx] le (num 16*(num 1700*hi+num 4*B)) ((num 16*num 1820)*lo) :=
    le_trans small (le_congr (.eqRefl _) (by unfold L; ipra_ring) (le_add_right L (num 156*lo)))
  exact Common.mul_cancel_le (Common.one_le_succ (num 15))
    (le_congr (.eqRefl _) (mul_assoc _ _ _) sum)

private theorem budget_coefficient (X : PTm n) :
    Γ ⊢[PRAAx] le (num 256*(num 28*(num 3908*X))) (num 255*(num 115200*X)) := by
  let bump := (num 1363*num 1000+num 456)*X
  exact le_congr (.eqRefl _) (by unfold bump; ipra_ring) (le_add_right _ bump)

/-- A finite pole area bound of twenty per picked occurrence pays the
literal score threshold, with a separate bound on the number of picked
occurrences at the lower report charge. -/
theorem find_mark_of_pole_mass (q J R a c : PTm n)
    (charge : Γ ⊢[PRAAx] le (denominator q J (num 16)) (lowerNumerator q J (num 16)))
    (picked : Γ ⊢[PRAAx] le
      (denominator q J (num 16)*(diskCount J R a true+diskCount J R c false))
      (num 96*lowerNumerator q J (num 16)))
    (area : Γ ⊢[PRAAx] le (poleMass J R a c)
      (num 20*(diskCount J R a true+diskCount J R c false)*
        (succ (reportHeightDivisions R)*quadratureCount R*valueRounding R))) :
    let b := findMark q J R a c
    Γ ⊢[PRAAx] le b (reportHeightDivisions R) ⋏ eligible q J R a c b := by
  let N := succ (reportHeightDivisions R)
  let G := safetyDenominator R
  let Q := quadratureCount R
  let W := valueRounding R
  let B := denominator q J (num 16)
  let hi := upperNumerator q J (num 16)
  let lo := lowerNumerator q J (num 16)
  let C := diskCount J R a true+diskCount J R c false
  let V := poleMass J R a c
  let X := N*Q*W
  have width : Γ ⊢[PRAAx] num 16*hi ≐ num 16*lo+B := by
    unfold hi lo B upperNumerator denominator
    ipra_ring
  have fixed := constant_charge_bound B lo hi charge width
  have core : Γ ⊢[PRAAx] le (X*(num 1700*hi+num 4*B)) (num 1820*(lo*X)) :=
    le_congr (.eqRefl _) (by ipra_ring) (mul_le_mul_left X fixed)
  have area' : Γ ⊢[PRAAx] le V (num 20*C*X) := area
  have picked' : Γ ⊢[PRAAx] le (B*C) (num 96*lo) := picked
  have poles : Γ ⊢[PRAAx] le (B*V) (num 1920*(lo*X)) := by
    refine le_trans (mul_le_mul_left B area') ?_
    exact le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_left (num 20*X) picked')
  have hW : Γ ⊢[PRAAx] le one W := Common.one_le_succ (length R)
  have pq : Γ ⊢[PRAAx] le (G*G) Q :=
    le_congr (one_mul _) (by change Γ ⊢[PRAAx] W*(G*G) ≐ W*G*G; ipra_ring)
      (mul_le_mul_right (G*G) hW)
  have penalty : Γ ⊢[PRAAx] le (num 49*(B*C)*(G*G)*(N*W)) (num 28*(num 168*(lo*X))) :=
    le_congr (by ipra_ring) (by unfold X; ipra_ring)
      (mul_le_mul_left (num 49*(N*W)) (Common.mul_le_mul picked' pq))
  have upper : Γ ⊢[PRAAx] le (scoreMass q J R a c) (num 28*(num 3908*(lo*X))) := by
    have add := add_le_add₂ (mul_le_mul_left (num 28) (add_le_add₂ core poles)) penalty
    apply le_congr ?_ (by ipra_ring) add
    refine (show Γ ⊢[PRAAx] _ ≐ N*fixedScore q J R a c+poleWeight q J*V from ?_).eqTrans
      (score_mass_split q J R a c).eqSymm
    unfold fixedScore costScore poleWeight
    change Γ ⊢[PRAAx] _ ≐ N*(num 28*((num 1700*hi+num 4*B)*Q*W+B*zero)+
      num 49*B*C*G*G*W)+(num 28*B)*V
    unfold X
    ipra_ring
  have scaled := le_trans (mul_le_mul_left (num 256) upper) (budget_coefficient (lo*X))
  have cap : Γ ⊢[PRAAx] le (num 256*scoreMass q J R a c) ((num 255*N)*reportLimit q J R) :=
    le_congr (.eqRefl _) (by unfold reportLimit costLimit X Q W lo; ipra_ring) scaled
  have pos : Γ ⊢[PRAAx] le one (num 255*N) :=
    Common.one_le_mul _ _ (Common.one_le_succ (num 254)) (Common.one_le_succ _)
  have strict := Order.mul_lt_mul_left pos (le_refl (succ (reportLimit q J R)))
  exact find_mark_of_scaled_score_mass q J R a c (lt_of_le_of_lt cap strict)

theorem find_mark_of_pole_mass_at_positive_modulus (q J R a c : PTm n)
    (hq : Γ ⊢[PRAAx] le one q)
    (picked : Γ ⊢[PRAAx] le
      (denominator q J (num 16)*(diskCount J R a true+diskCount J R c false))
      (num 96*lowerNumerator q J (num 16)))
    (area : Γ ⊢[PRAAx] le (poleMass J R a c)
      (num 20*(diskCount J R a true+diskCount J R c false)*
        (succ (reportHeightDivisions R)*quadratureCount R*valueRounding R))) :
    let b := findMark q J R a c
    Γ ⊢[PRAAx] le b (reportHeightDivisions R) ⋏ eligible q J R a c b :=
  find_mark_of_pole_mass q J R a c (RetainedHorizontalReportCharge.lower_charge_at_least_one q J hq) picked area

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalScoreEnvelope
