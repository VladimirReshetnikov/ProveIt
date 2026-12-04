import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Tables.RetainedCharacterColumnCancellation
import IPRADerivations.Analysis.Euler.Integration.Incomplete.IntegerValues.GaussianEulerIncompleteFactorialDenominator

/-! Pointwise orthogonality with the literal comparator residue test. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCharacterProgressionColumn

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Multiplicative (rem_lt')
open LeanProofs.IPRA.DiophantineNumberTheory.ModularCertificate (rem_add_mul)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open GeneratedExponentTables (count subst_count)
open GaussianRationalMetric (distanceBounded bounded qsub)
open GaussianRationalHorner (qzero canonical qadd_canonical)
open GaussianRationalReciprocal (qone)
open GaussianRationalReconstruction (qsub_zero_right)
open GaussianCoefficientNameBounds (unit_positive)
open GaussianRationalPowerDifference (distance_refl_zero)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono_same)
open GaussianDominantPairAlgebra (radiusPoint radius_one radius_congr)
open GaussianEulerIncompleteFactorialDenominator (scaled_radius)
open GaussianRationalNaturalScale (natScale natScale_congr)
open NonprincipalExponentCoefficient (subst_naturalPoint)
open StandardGaussianFiniteFolds (naturalPoint)
open RetainedCharacterColumn (characterColumn character_column_at_identity character_column_at_nonunit)
open RetainedCharacterColumnCancellation (columnPrecision nonidentity_column_dyadic)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- This is the exact bit in the compiled comparator harmonic row. -/
def residueBit (z q : PTm n) : PTm n := eqb (rem (monus z one) q) zero

ipra_subst residueBit [rem,subst_ap2,subst_eqb]

/-- The positive cutoff powers agree with the comparator's shifted
residue test exactly at the identity residue. -/
theorem residue_iff_identity (z q : PTm n) (hz : Γ ⊢[PRAAx] le one z) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] Fm.iff (rem (monus z one) q ≐ zero) (rem z q ≐ rem one q) := by
  let a := monus z one
  let b := monus q one
  have pos := Common.pos_of_one_le hq
  have za : Γ ⊢[PRAAx] z ≐ a+one := (eq_add_of_le hz).eqTrans (add_comm _ _)
  have qb : Γ ⊢[PRAAx] one+b ≐ q := (eq_add_of_le hq).eqSymm
  have zq : Γ ⊢[PRAAx] z+b ≐ q*one+a :=
    (congrAdd za (.eqRefl b)).eqTrans ((add_assoc a one b).eqTrans
      ((congrAdd (.eqRefl a) qb).eqTrans ((add_comm _ _).eqTrans (congrAdd (Common.mul_one_right q).eqSymm (.eqRefl a)))))
  have readZ := (congrAp2 remF zq (.eqRefl q)).eqTrans (rem_add_mul pos one a)
  have readOne : Γ ⊢[PRAAx] rem (one+b) q ≐ zero :=
    (congrAp2 remF (qb.eqTrans ((Common.mul_one_right q).eqSymm.eqTrans (add_zero (q*one)).eqSymm)) (.eqRefl q)).eqTrans
      ((rem_add_mul pos one zero).eqTrans (rem_zero q))
  refine .iffI (.impI ?_) (.impI ?_)
  · exact (congrAp2 remF za.wk (.eqRefl q)).eqTrans
      ((rem_add_congr pos.wk (Prf.hyp0.eqTrans (rem_zero q).eqSymm) (.eqRefl (rem one q))).eqTrans
        (congrAp2 remF (zero_add one) (.eqRefl q)))
  · exact readZ.wk.eqSymm.eqTrans ((rem_add_congr pos.wk Prf.hyp0 (.eqRefl (rem b q))).eqTrans readOne.wk)

/-- The exact natural value of the character sum at an identity residue,
and zero at the remaining residues. -/
def progressionValue (q z : PTm n) : PTm n := naturalPoint (succ (count q)*residueBit z q)

ipra_subst progressionValue [subst_naturalPoint,subst_residueBit,subst_count]

private theorem natural_congr {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) : Γ ⊢[PRAAx] naturalPoint a ≐ naturalPoint b := by
  ipra_congr (naturalPoint (var 0) : PTm 1) with [h] using [subst_naturalPoint]

private theorem rem_mod_one (z : PTm n) : Γ ⊢[PRAAx] rem z one ≐ zero :=
  le_antisymm (LeanProofs.IPRA.Order.le_of_lt_succ (rem_lt' (Common.pos_of_succ (.eqRefl one)) z)) (zero_le _)

private theorem nonidentity_modulus (z q : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hne : Γ ⊢[PRAAx] neg (rem z q ≐ rem one q)) : Γ ⊢[PRAAx] le two q := by
  refine LeanProofs.IPRA.Order.lt_of_le_of_ne hq (.impI ?_)
  have e : (one ≐ q) :: Γ ⊢[PRAAx] q ≐ one := Prf.hyp0.eqSymm
  have rez := (congrAp2 remF (.eqRefl z) e).eqTrans (rem_mod_one z)
  have reo := (congrAp2 remF (.eqRefl one) e).eqTrans (rem_mod_one one)
  exact .impE hne.wk (rez.eqTrans reo.eqSymm)

/-- All three cases of the original character fold compare to its exact
progression indicator at one common root clock. -/
theorem column_against_progression (q p z s : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hz : Γ ⊢[PRAAx] le one z) (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor (columnPrecision q s)) p) :
    Γ ⊢[PRAAx] distanceBounded (characterColumn q p z) (progressionValue q z) one (pw two s) := by
  let N := succ (count q)
  let a := rem (monus z one) q
  let E := pw two s
  let pos := Common.pos_of_one_le hq
  have residue := residue_iff_identity z q hz hq
  have zeroErr (v : PTm n) : Γ ⊢[PRAAx] distanceBounded v v one E :=
    distance_radius_mono_same (unit_positive s) (zero_le one) (distance_refl_zero v E (unit_positive s))
  refine .orE (eq_or_ne a zero) ?_ ?_
  · let Δ := (a ≐ zero) :: Γ
    have on : Δ ⊢[PRAAx] a ≐ zero := Prf.hyp0
    have scaled : Δ ⊢[PRAAx] natScale N qone ≐ naturalPoint N :=
      (natScale_congr (.eqRefl N) radius_one.eqSymm).eqTrans ((scaled_radius N one one (le_refl one)).eqTrans
        (radius_congr (Common.mul_one_right N) (.eqRefl one)))
    have A : Δ ⊢[PRAAx] characterColumn q p z ≐ naturalPoint N :=
      (character_column_at_identity q p z pos.wk (residue.wk.iffMp on)).eqTrans scaled
    have B : Δ ⊢[PRAAx] progressionValue q z ≐ naturalPoint N :=
      natural_congr ((congrMul (.eqRefl N) (eqb_of_eq on)).eqTrans (Common.mul_one_right N))
    exact distance_congr A.eqSymm B.eqSymm (.eqRefl _) (.eqRefl _) (zeroErr (naturalPoint N)).wk
  · let Δ := neg (a ≐ zero) :: Γ
    have off : Δ ⊢[PRAAx] neg (a ≐ zero) := Prf.hyp0
    have B : Δ ⊢[PRAAx] progressionValue q z ≐ qzero :=
      natural_congr ((congrMul (.eqRefl N) (eqb_of_ne off)).eqTrans (mul_zero N))
    have hn : Δ ⊢[PRAAx] neg (rem z q ≐ rem one q) := .impI (.impE off.wk (residue.wk.wk.iffMpr Prf.hyp0))
    have q₂ := nonidentity_modulus z q hq.wk hn
    refine .orE (eq_or_ne (gcd z q) one) ?_ ?_
    · have h : (gcd z q ≐ one) :: Δ ⊢[PRAAx] bounded (characterColumn q p z) one E :=
        nonidentity_column_dyadic q p z s q₂.wk Prf.hyp0 hn.wk hp.wk.wk
      have cc : (gcd z q ≐ one) :: Δ ⊢[PRAAx] canonical (characterColumn q p z) := by
        unfold characterColumn
        exact qadd_canonical _ _
      have d : (gcd z q ≐ one) :: Δ ⊢[PRAAx] qsub (characterColumn q p z) qzero ≐ characterColumn q p z :=
        qsub_zero_right _ cc
      have asDistance : (gcd z q ≐ one) :: Δ ⊢[PRAAx] distanceBounded (characterColumn q p z) qzero one E :=
        GaussianRationalReciprocal.bound_congr d.eqSymm (.eqRefl _) (.eqRefl _) h
      exact distance_congr (.eqRefl _) B.wk.eqSymm (.eqRefl _) (.eqRefl _) asDistance
    · have A : neg (gcd z q ≐ one) :: Δ ⊢[PRAAx] characterColumn q p z ≐ qzero := character_column_at_nonunit q p z pos.wk.wk Prf.hyp0
      exact distance_congr A.eqSymm B.wk.eqSymm (.eqRefl _) (.eqRefl _) (zeroErr qzero).wk.wk

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCharacterProgressionColumn
