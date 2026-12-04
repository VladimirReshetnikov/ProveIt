import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.CharacterMachinExponential
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.CharacterMachinExponentialCancellation
import IPRADerivations.Analysis.Exponential.Names.Identities.GaussianExponentialConstantPowers

/-!
# The full-turn exponential from the exact Machin Cayley identity

Cancel the 1/239 term at the exponential level. The result is the
positive imaginary unit, whose fourth power is exactly one.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.CharacterMachinCayleyPeriod

open_ipra
open CharacterMachinExponential (twiceF fourF fourData rightData four_input right_input machin_exponential_cross)
open GaussianArctangentCayleyValues (imaginaryPoint right_endpoint)
open GaussianExponentialConstantPowers (constant_cross_congr double_exponential_constant
  imaginary_square minusOne negative_one_square)
open GaussianArctangentPartialExponential (exponential_input exponential_cross)
open GaussianExponentialInverse (negative_input)
open GaussianExponentialRadiusIndependence (input_widen same_input_cross independent_radii_proper)
open GaussianExponentialReference (add_input)
open GaussianGammaCanonicalExponent (constantF constant_at constant_regular)
open GaussianNameArithmetic (addF addData)
open GaussianNameConjugation (equal_samples_cross)
open GaussianNameEquivalence (crossEquivalent cross_trans)
open GaussianNameRingLaws (oneF one_at one_fast negativeF negativeData)
open GaussianRationalReciprocal (qone)
open GaussianRadiusExponentialName (input)

variable {n : ℕ} {Γ : List (Fm PTm n)}

local notation "A" => GaussianArctangentPartialQuadrature.nameF
local notation "d" => GaussianArctangentPartialQuadrature.data
local notation "E" => GaussianRadiusExponentialName.nameF
local notation "D" => GaussianRadiusExponentialName.data
local notation "R" => ((two+two)+(two+two))
local notation "Q" => (R+R)
local notation "W" => ((Q+Q)+(Q+Q))

private theorem one_le_five : Γ ⊢[PRAAx] le one (num 5) := by ipra_le 4
private theorem one_le_239 : Γ ⊢[PRAAx] le one (num 239) := by ipra_le 238
private theorem one_le_R : Γ ⊢[PRAAx] le one R := by ipra_le 7
private theorem two_le_R : Γ ⊢[PRAAx] le two R := by ipra_le 6

def quarterF : PR 2 := GaussianNamedDifference.nameF fourF A
def twiceQuarterF : PR 2 := addF quarterF quarterF
def quadratureFullTurnF : PR 2 := addF twiceQuarterF twiceQuarterF

def quarterArgument : PTm n := GaussianNamedDifference.data (fourData (num 5)) (d one (num 239))
def twiceQuarterArgument : PTm n := addData (quarterArgument : PTm n) quarterArgument
def turnArgument : PTm n := addData (twiceQuarterArgument : PTm n) twiceQuarterArgument

private theorem quarter_input :
    Γ ⊢[PRAAx] input quarterF Q (quarterArgument : PTm n) := by
  let b := d one (num 239 : PTm n)
  have hb := input_widen A two R b (exponential_input one (num 239) (Γ := Γ) one_le_239 one_le_239) two_le_R
  exact add_input fourF (negativeF A) R (fourData (num 5)) (negativeData b)
    (four_input (num 5) one_le_five) (negative_input A R b hb)

theorem quarter_exponential_cross : Γ ⊢[PRAAx]
    crossEquivalent (E quarterF) constantF (D Q (quarterArgument : PTm n)) imaginaryPoint := by
  let a := fourData (num 5 : PTm n)
  let b := d one (num 239 : PTm n)
  let c := d one (one : PTm n)
  have ha := four_input (Γ := Γ) (num 5 : PTm n) one_le_five
  have hb := input_widen A two R b (exponential_input one (num 239) (Γ := Γ) one_le_239 one_le_239) two_le_R
  have hc0 := exponential_input (Γ := Γ) one (one : PTm n) (le_refl _) (le_refl _)
  have hc := input_widen A two R c hc0 two_le_R
  have sum := add_input A A R b c hb hc
  have eq := cross_trans _ _ _ _ _ _ machin_exponential_cross
    (same_input_cross twiceF (two+two) Q (rightData : PTm n) right_input sum)
  have sub := CharacterMachinExponentialCancellation.subtract_from_exponential_cross fourF A A R a b c
    one_le_R ha hb hc eq
  have endpoint := cross_trans _ _ _ _ _ _
    (same_input_cross A R two c hc hc0) (exponential_cross one one (le_refl _) (le_refl _))
  exact cross_trans _ _ _ _ _ _ sub (cross_trans _ _ _ _ _ _ endpoint
    (constant_cross_congr _ _ (right_endpoint one (le_refl _))))

private theorem turn_input :
    Γ ⊢[PRAAx] input quadratureFullTurnF W (turnArgument : PTm n) := by
  let f := quarterF
  let x : PTm n := quarterArgument
  have ha := add_input f f Q x x (Γ := Γ) quarter_input quarter_input
  exact add_input twiceQuarterF twiceQuarterF (Q+Q) twiceQuarterArgument twiceQuarterArgument ha ha

theorem quadrature_full_turn_exponential_cross : Γ ⊢[PRAAx]
    crossEquivalent (E quadratureFullTurnF) constantF (D W (turnArgument : PTm n)) qone := by
  let f := quarterF
  let x : PTm n := quarterArgument
  have hQ : Γ ⊢[PRAAx] le one Q := le_trans one_le_R (le_add_right _ _)
  have h2Q : Γ ⊢[PRAAx] le one (Q+Q) := le_trans hQ (le_add_right _ _)
  have first := double_exponential_constant f Q x imaginaryPoint minusOne hQ quarter_input
    quarter_exponential_cross imaginary_square
  exact double_exponential_constant twiceQuarterF (Q+Q) twiceQuarterArgument minusOne qone h2Q
    (add_input f f Q x x quarter_input quarter_input) first negative_one_square

theorem full_turn_constant_cross_of_phase_match (f : PR 2) (S z : PTm n)
    (hf : Γ ⊢[PRAAx] input f S z)
    (h : Γ ⊢[PRAAx] crossEquivalent f quadratureFullTurnF z turnArgument) :
    Γ ⊢[PRAAx] crossEquivalent (E f) constantF (D S z) qone :=
  cross_trans _ _ _ _ _ _
    (independent_radii_proper f quadratureFullTurnF S W z turnArgument hf turn_input h)
    quadrature_full_turn_exponential_cross

/-- A regular bounded name that agrees with the Machin quadrature full
turn has a named exponential equivalent to the constant one. -/
theorem full_turn_exponential_cross_of_phase_match (f : PR 2) (S z : PTm n)
    (hf : Γ ⊢[PRAAx] input f S z)
    (h : Γ ⊢[PRAAx] crossEquivalent f quadratureFullTurnF z turnArgument) :
    Γ ⊢[PRAAx] crossEquivalent (E f) oneF (D S z) z := by
  have c : Γ ⊢[PRAAx] crossEquivalent constantF oneF qone z := by
    apply equal_samples_cross _ _ _ _ (constant_regular _) (one_fast _)
    refine .allI ?_
    simpa only [Syn.shift,GaussianRationalReciprocal.subst_qone] using
      (constant_at (Γ := Γ.map Fm.shift) (var 0) (qone : PTm (n+1))).eqTrans
        (one_at (var 0) (Syn.shift z)).eqSymm
  exact cross_trans _ _ _ _ _ _ (full_turn_constant_cross_of_phase_match f S z hf h) c

end LeanProofs.IPRA.Analysis.CharacterMachinCayleyPeriod
