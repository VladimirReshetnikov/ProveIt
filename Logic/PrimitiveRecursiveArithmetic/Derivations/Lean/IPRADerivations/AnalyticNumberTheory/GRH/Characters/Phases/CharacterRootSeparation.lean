import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.CharacterMachinSampleReal
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.CharacterRootComplement
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.CharacterRootQuarterSeparation

/-! An explicit separation clock for the literal nonidentity root samples. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CharacterRootSeparation

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.PhiLower (le_mul_mono)
open CharacterPiObservation (piSample)
open CharacterRootObservation (rootSample)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open CharacterRootQuarterProduct (fourthPowerBudget)
open CharacterRootQuarterFactors (separationFactor)
open CharacterRootQuarterSeparation (halfTurnDenominator half_turn_apart_of_pi_readback)
open CharacterRootComplement (complementProductBudget complement_separation)
open ComplexLogarithmRemainder (code)
open GaussianRationalHorner (positive_product represents)
open GaussianRationalLowerBounds (lower)
open GaussianRationalMetric (qsub comparison_of_cleared squared_tolerance_represents)
open GaussianRationalReciprocal (qone)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def separationDenominator (h : PTm n) : PTm n :=
  (two*halfTurnDenominator h)*pw (num 3) (num 8)

def separationPrecision (h : PTm n) : PTm n :=
  GaussianRootSchedule.binaryLength
    ((fourthPowerBudget+two*complementProductBudget)*halfTurnDenominator h)

private theorem half_denominator_positive (h : PTm n) (hh : Γ ⊢[PRAAx] le one h) :
    Γ ⊢[PRAAx] le one (halfTurnDenominator h) := by
  have h16 : Γ ⊢[PRAAx] le one (num 16) := Common.one_le_succ (num 15)
  have h256 := positive_product _ _ h16 h16
  exact positive_product _ _ (le_succ_self one)
    (positive_product _ _ (positive_product _ _ h256 h256) hh)

theorem separation_denominator_positive (h : PTm n) (hh : Γ ⊢[PRAAx] le one h) :
    Γ ⊢[PRAAx] le one (separationDenominator h) :=
  positive_product _ _ (positive_product _ _ (le_succ_self one) (half_denominator_positive h hh))
    (GaussianFactorBudget.power_positive _ _ (Common.one_le_succ two))

private theorem weaken_denominator (z B C : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hBC : Γ ⊢[PRAAx] le B C)
    (w : Γ ⊢[PRAAx] lower z one B) : Γ ⊢[PRAAx] lower z one C := by
  have hC := le_trans hB hBC
  refine RationalArgmin.transitive (comparison_of_cleared _ _ _ _ (C*C) (B*B)
    (positive_product _ _ hC hC) (positive_product _ _ hB hB)
    (squared_tolerance_represents one C hC) (squared_tolerance_represents one B hB) ?_) w
  exact le_congr (by ipra_ring) (by ipra_ring) (le_mul_mono hBC hBC)

private theorem clock_budget (h t : PTm n) (ht : Γ ⊢[PRAAx] le (separationPrecision h) t) :
    Γ ⊢[PRAAx] le ((fourthPowerBudget+two*complementProductBudget)*halfTurnDenominator h)
      (pw two t) :=
  le_trans (GaussianRootSchedule.binary_length_correct _).andE₁
    (pw_le_pw_exp (le_succ_self one) ht)

/-- A positive-real readback of the actual Machin sample gives separation
for every live nonidentity exponent, with a common computed precision. -/
theorem root_sample_lower_of_pi_readback (p h r t a b : PTm n)
    (hh : Γ ⊢[PRAAx] le one h) (hr : Γ ⊢[PRAAx] le one r) (hrh : Γ ⊢[PRAAx] lt r h)
    (ht : Γ ⊢[PRAAx] le (separationPrecision h) t)
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor t) p)
    (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] le (two*b) a)
    (hpi : Γ ⊢[PRAAx] represents (piSample (p+num 3)) (code (ZT.ofNat a) (ZT.ofNat zero)) b) :
    Γ ⊢[PRAAx] lower (qsub (rootSample p h r) qone) one (separationDenominator h) := by
  let H := halfTurnDenominator h
  let d := monus h r
  have hH := half_denominator_positive h hh
  have hTotal := clock_budget h t ht
  have hQuarter : Γ ⊢[PRAAx] le (fourthPowerBudget*H) (pw two t) :=
    le_trans (mul_le_mul_right H (le_add_right fourthPowerBudget (two*complementProductBudget))) hTotal
  have hComp : Γ ⊢[PRAAx] le ((two*H)*complementProductBudget) (pw two t) :=
    le_trans (le_congr (by ipra_ring) (.eqRefl _)
      (mul_le_mul_right H (le_add_left (two*complementProductBudget) fourthPowerBudget))) hTotal
  refine .orE (le_total (two*r) h) ?_ ?_
  · have hWide : (le (two*r) h :: Γ) ⊢[PRAAx] le H (separationDenominator h) := by
      unfold separationDenominator
      exact le_trans (le_congr (one_mul H) (.eqRefl _) (mul_le_mul_right H (le_succ_self one)))
        (le_congr (Common.mul_one_right (two*H)) (.eqRefl _)
          (mul_le_mul_left (two*H) (GaussianFactorBudget.power_positive _ _ (Common.one_le_succ two))))
    exact weaken_denominator _ _ _ hH.wk hWide
      (half_turn_apart_of_pi_readback p h r t a b hh.wk hr.wk Prf.hyp0 hp.wk hb.wk ha.wk hpi.wk hQuarter.wk)
  · let Δ := le h (two*r) :: Γ
    have hsum : Δ ⊢[PRAAx] h ≐ r+d := eq_add_of_le (le_of_lt hrh.wk)
    have hdr : Δ ⊢[PRAAx] le d r := Order.monus_le_of_le_add
      (le_congr (.eqRefl h) (show Δ ⊢[PRAAx] two*r ≐ r+r by ipra_ring) Prf.hyp0)
    have hd : Δ ⊢[PRAAx] le (two*d) h :=
      le_congr (by ipra_ring) hsum.eqSymm (add_le_add₂ hdr (le_refl d))
    have hdpos : Δ ⊢[PRAAx] le one d := Common.one_le_monus_of_lt r h hrh.wk
    exact complement_separation p h r t H hh.wk (le_of_lt hrh.wk) hp.wk hH.wk
      (half_turn_apart_of_pi_readback p h d t a b hh.wk hdpos hd hp.wk hb.wk ha.wk hpi.wk hQuarter.wk)
      hComp.wk


/-- Every live nonidentity residue of the actual sampler is separated
from one at the computed precision. -/
theorem root_sample_lower (p h r t : PTm n)
    (hh : Γ ⊢[PRAAx] le one h) (hr : Γ ⊢[PRAAx] le one r) (hrh : Γ ⊢[PRAAx] lt r h)
    (ht : Γ ⊢[PRAAx] le (separationPrecision h) t)
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor t) p) :
    Γ ⊢[PRAAx] lower (qsub (rootSample p h r) qone) one (separationDenominator h) := by
  have π := CharacterMachinSampleReal.pi_sample_positive_readback (Γ := Γ) (p+num 3)
  exact root_sample_lower_of_pi_readback p h r t _ _ hh hr hrh ht hp
    π.andE₂.andE₁ π.andE₂.andE₂ π.andE₁

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CharacterRootSeparation
