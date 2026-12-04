import IPRADerivations.Analysis.Exponential.Names.Identities.GaussianExponentialInverse
import IPRADerivations.Analysis.Names.Differences.GaussianNamedDifference

/-!
# Exponential cancellation at the Machin quarter turn

Equivalent exponentials stay equivalent after subtracting the same
name from the arguments. This identifies the quarter-turn exponential
directly from the Cayley product.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.CharacterMachinExponentialCancellation

open_ipra
open GaussianExponentialAddition (exponential_add_cross)
open GaussianExponentialInverse (negative_input)
open GaussianExponentialRadiusIndependence (input_widen same_input_cross independent_radii_proper)
open GaussianExponentialReference (add_input)
open GaussianNameArithmetic (addF addData multiply_equivalent)
open GaussianNameEquivalence (crossEquivalent cross_symm cross_trans cross_to_diagonal)
open GaussianNameRingLaws (negativeF negativeData)
open GaussianRadiusExponentialName (input name_regular)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "E" => GaussianRadiusExponentialName.nameF
local notation "D" => GaussianRadiusExponentialName.data

theorem subtract_from_exponential_cross (f g h : PR 2) (R x y z : PTm n)
    (hR : Γ ⊢[PRAAx] le one R)
    (hf : Γ ⊢[PRAAx] input f R x) (hg : Γ ⊢[PRAAx] input g R y) (hh : Γ ⊢[PRAAx] input h R z)
    (eq : Γ ⊢[PRAAx] crossEquivalent (E f) (E (addF g h)) (D R x) (D (R+R) (addData y z))) :
    Γ ⊢[PRAAx] crossEquivalent (E (GaussianNamedDifference.nameF f g)) (E h)
      (D (R+R) (GaussianNamedDifference.data x y)) (D R z) := by
  let B := addF g h
  let b := addData y z
  let N := negativeF g
  let d := negativeData y
  let S := R+R
  have hn := negative_input g R y hg
  have hnS := input_widen N R S d hn (le_add_right _ _)
  have hb := add_input g h R y z hg hh
  have hS := le_trans hR (le_add_right R R)
  have addLeft := exponential_add_cross f N R x d hR hf hn
  have addRight := exponential_add_cross B N S b d hS hb hnS
  have product := multiply_equivalent (E f) (E B) (E N) (E N)
    (D R x) (D S b) (D R d) (D S d)
    (name_regular f R x hf) (name_regular B S b hb)
    (name_regular N R d hn) (name_regular N S d hnS)
    (cross_to_diagonal _ _ _ _ eq)
    (cross_to_diagonal _ _ _ _ (same_input_cross N R S d hn hnS))
  have reduction := GaussianNamedDifference.add_sub_cancel_left g h y z hg.andE₁ hh.andE₁
  have done := independent_radii_proper _ _ (S+S) R _ _ (add_input B N S b d hb hnS) hh reduction
  exact cross_trans _ _ _ _ _ _ (cross_symm _ _ _ _ addLeft)
    (cross_trans _ _ _ _ _ _ product (cross_trans _ _ _ _ _ _ addRight done))

end LeanProofs.IPRA.Analysis.CharacterMachinExponentialCancellation
