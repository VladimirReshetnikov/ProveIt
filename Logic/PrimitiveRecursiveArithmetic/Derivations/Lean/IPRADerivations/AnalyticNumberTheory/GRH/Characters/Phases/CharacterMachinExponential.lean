import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.CharacterMachinCayley
import IPRADerivations.Analysis.Trigonometry.Arctangent.PartialSums.GaussianArctangentPartialExponential
import IPRADerivations.Analysis.Exponential.Names.Identities.GaussianExponentialConstantPowers

/-!
# The Machin identity for the named arctangent exponentials

Each arctangent argument is the original rational quadrature name for
twice the imaginary arctangent. The fourfold sum at 1/5 and the sum at
1/239 and 1 have equivalent exponential names in iPRA.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.CharacterMachinExponential

open_ipra
open GaussianArctangentCayleyValues (value)
open GaussianArctangentPartialExponential (exponential_cross exponential_input)
open GaussianExponentialConstantPowers (constant_product constant_cross_congr double_exponential_constant)
open GaussianExponentialAddition (exponential_add_cross)
open GaussianExponentialReference (add_input)
open GaussianGammaCanonicalExponent (constantF constant_regular)
open GaussianNameArithmetic (addF addData multiply_equivalent)
open GaussianNameEquivalence (crossEquivalent cross_to_diagonal cross_trans cross_symm)
open GaussianRationalHorner (qmul)

variable {n : ℕ} {Γ : List (Fm PTm n)}

local notation "A" => GaussianArctangentPartialQuadrature.nameF
local notation "d" => GaussianArctangentPartialQuadrature.data
local notation "E" => GaussianRadiusExponentialName.nameF
local notation "D" => GaussianRadiusExponentialName.data

def twiceF : PR 2 := addF A A
def fourF : PR 2 := addF twiceF twiceF
def twiceData (b : PTm n) : PTm n := addData (d one b) (d one b)
def fourData (b : PTm n) : PTm n := addData (twiceData b) (twiceData b)
def rightData : PTm n := addData (d one (num 239)) (d one one)

private theorem one_le_five : Γ ⊢[PRAAx] le one (num 5) := by ipra_le 4
private theorem one_le_239 : Γ ⊢[PRAAx] le one (num 239) := by ipra_le 238
private theorem one_le_two : Γ ⊢[PRAAx] le one two := le_succ_self one

theorem twice_input (b : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] GaussianRadiusExponentialName.input twiceF (two+two) (twiceData b) :=
  add_input A A two (d one b) (d one b) (exponential_input one b hb hb) (exponential_input one b hb hb)

theorem four_input (b : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] GaussianRadiusExponentialName.input fourF ((two+two)+(two+two)) (fourData b) :=
  add_input twiceF twiceF (two+two) (twiceData b) (twiceData b) (twice_input b hb) (twice_input b hb)

theorem right_input : Γ ⊢[PRAAx] GaussianRadiusExponentialName.input twiceF (two+two) (rightData : PTm n) :=
  add_input A A two (d one (num 239)) (d one one)
    (exponential_input one (num 239) one_le_239 one_le_239)
    (exponential_input one one (le_refl _) (le_refl _))

theorem four_exponential_cross (b : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] crossEquivalent (E fourF) constantF
      (D ((two+two)+(two+two)) (fourData b))
      (qmul (qmul (value b one) (value b one)) (qmul (value b one) (value b one))) := by
  have input := exponential_input one b hb hb
  have twice := double_exponential_constant A two (d one b) (value b one)
    (qmul (value b one) (value b one)) one_le_two input (exponential_cross one b hb hb) (.eqRefl _)
  exact double_exponential_constant twiceF (two+two) (twiceData b) _ _
    (le_trans one_le_two (le_add_right _ _)) (add_input A A two (d one b) (d one b) input input)
    twice (.eqRefl _)

theorem right_exponential_cross : Γ ⊢[PRAAx]
    crossEquivalent (E twiceF) constantF (D (two+two) (rightData : PTm n))
      (qmul (value (num 239) one) (value one one)) := by
  let b : PTm n := num 239
  let x := d one b
  let y := d one (one : PTm n)
  let a := value b one
  let c := value (one : PTm n) one
  have hx := exponential_input one b (Γ := Γ) one_le_239 one_le_239
  have hy := exponential_input one (one : PTm n) (Γ := Γ) (le_refl _) (le_refl _)
  have hA := exponential_cross one b (Γ := Γ) one_le_239 one_le_239
  have hB := exponential_cross one (one : PTm n) (Γ := Γ) (le_refl _) (le_refl _)
  have hmul := multiply_equivalent (E A) constantF (E A) constantF (D two x) a (D two y) c
    (GaussianRadiusExponentialName.name_regular A two x hx) (constant_regular a)
    (GaussianRadiusExponentialName.name_regular A two y hy) (constant_regular c)
    (cross_to_diagonal _ _ _ _ hA) (cross_to_diagonal _ _ _ _ hB)
  exact cross_trans _ _ _ _ _ _ (cross_symm _ _ _ _
    (exponential_add_cross A A two x y one_le_two hx hy))
    (cross_trans _ _ _ _ _ _ hmul (constant_product a c))

/-- Equality of the exponential names of the two literal arctangent sums. -/
theorem machin_exponential_cross : Γ ⊢[PRAAx]
    crossEquivalent (E fourF) (E twiceF)
      (D ((two+two)+(two+two)) (fourData (num 5 : PTm n))) (D (two+two) rightData) := by
  have left := four_exponential_cross (Γ := Γ) (num 5 : PTm n) one_le_five
  have eq := constant_cross_congr (Γ := Γ) _ _ CharacterMachinCayley.machin_cayley
  exact cross_trans _ _ _ _ _ _ left (cross_trans _ _ _ _ _ _ eq
    (cross_symm _ _ _ _ right_exponential_cross))

end LeanProofs.IPRA.Analysis.CharacterMachinExponential
