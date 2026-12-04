import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.RetainedContourFactorBudget
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedSignedRectangleClearance

/-! # Right reciprocal payment and the common signed rectangle clock -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedSignedRectangleClock

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GeneratedExponentTables (block count)
open NonprincipalExponentTaylorSplit (roots status)
open RetainedContourFoldPrecision (factorBounds)
open RetainedContourFactorBudget (factorBudget factor_bounds_of_budget)
open RetainedRightContourPrecision (windowQueries)
open RetainedHorizontalContourClearance (heightGuard subst_heightGuard height_guard_at)
open RetainedVerticalContourClearance (realGuard subst_realGuard real_guard_at)
open RetainedSignedGaussianResidual (value)
open RetainedSignedRectanglePrecision (commonClock)
open RetainedSignedRectangleClearance (signed_later_of_clearance)
open RetainedRectangleRootSelection (meshDenominator leftNumerator)
open GaussianCoefficientNameBounds (unit)
open GaussianRationalMetric (distanceBounded)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

def rightBudget (q ordinal J k H S U A : PTm n) : PTm n :=
  let T := entry (block q) ordinal
  let R := roots (sndT T) q (fstT T) J k
  A*factorBudget R (windowQueries J S H U) (two*U)

theorem right_factor_bounds (q ordinal J k H S U A B : PTm n)
    (hA : Γ ⊢[PRAAx] le one A) (hB : Γ ⊢[PRAAx] le (rightBudget q ordinal J k H S U A) B) :
    let T := entry (block q) ordinal
    let R := roots (sndT T) q (fstT T) J k
    Γ ⊢[PRAAx] factorBounds R (windowQueries J S H U) (two*U) B A :=
  factor_bounds_of_budget _ _ _ B A hA hB

private theorem height_guard_mono (R S a b A B B' : PTm n)
    (h : Γ ⊢[PRAAx] heightGuard R S a b A B) (hB : Γ ⊢[PRAAx] le B B') :
    Γ ⊢[PRAAx] heightGuard R S a b A B' := by
  refine .allI (.impI ?_)
  let s (z : PTm n) := Syn.shift z
  let i : PTm (n+1) := var 0
  let Δ := lt i (length (s R)) :: Γ.map Fm.shift
  have g : Δ ⊢[PRAAx] heightGuard (s R) (s S) (s a) (s b) (s A) (s B) := by
    simpa only [Δ,s,Fm.shift,Syn.shift,subst_heightGuard] using h.shift.wk
  exact le_trans (height_guard_at _ _ _ _ _ _ i g Prf.hyp0)
    (mul_le_mul_right _ (Order.shift_le hB).wk)

private theorem real_guard_mono (R J L S A B B' : PTm n)
    (h : Γ ⊢[PRAAx] realGuard R J L S A B) (hB : Γ ⊢[PRAAx] le B B') :
    Γ ⊢[PRAAx] realGuard R J L S A B' := by
  refine .allI (.impI ?_)
  let s (z : PTm n) := Syn.shift z
  let i : PTm (n+1) := var 0
  let Δ := lt i (length (s R)) :: Γ.map Fm.shift
  have g : Δ ⊢[PRAAx] realGuard (s R) (s J) (s L) (s S) (s A) (s B) := by
    simpa only [Δ,s,Fm.shift,Syn.shift,subst_realGuard] using h.shift.wk
  exact le_trans (real_guard_at _ _ _ _ _ _ i g Prf.hyp0)
    (mul_le_mul_right _ (Order.shift_le hB).wk)

/-- The original selected abscissa is at least one quarter in the
literal shared-denominator integer coordinates. -/
theorem selected_left_at_least_quarter (N M a : PTm n) :
    Γ ⊢[PRAAx] le (meshDenominator N M) (num 4*leftNumerator N M a) := by
  apply le_of_eq_add (d := num 4*a*M)
  dsimp only [meshDenominator,leftNumerator]
  ipra_ring

/-- One computed phase clock pays all original fixed folds, with no
incoming norm bounds on reciprocal cells. The right cap is computed
from the fixed query and returned root arrays. -/
def clock (v y h q ordinal J k H S L U A B : PTm n) : PTm n :=
  commonClock v y h q ordinal J k S L U (B+rightBudget q ordinal J k H S U A)

theorem signed_later (v r p t y h q ordinal J k H S L U A B : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hy : Γ ⊢[PRAAx] le one y) (hh : Γ ⊢[PRAAx] le one h)
    (hS : Γ ⊢[PRAAx] le one S) (hL : Γ ⊢[PRAAx] le S (num 4*L))
    (hA : Γ ⊢[PRAAx] le one A) (hB : Γ ⊢[PRAAx] le one B)
    (hJ : Γ ⊢[PRAAx] le H (J+num 8)) (hk : Γ ⊢[PRAAx] le (num 550) k)
    (hU₀ : Γ ⊢[PRAAx] le one U) (hU₁ : Γ ⊢[PRAAx] le U (S*H))
    (hclock : Γ ⊢[PRAAx] le (clock v y h q ordinal J k H S L U A B) p) (hpt : Γ ⊢[PRAAx] le p t)
    (hs : let T := entry (block q) ordinal
      Γ ⊢[PRAAx] status (sndT T) q (fstT T) J k ≐ one)
    (hLower : let T := entry (block q) ordinal
      Γ ⊢[PRAAx] heightGuard (roots (sndT T) q (fstT T) J k) S zero U A B)
    (hUpper : let T := entry (block q) ordinal
      Γ ⊢[PRAAx] heightGuard (roots (sndT T) q (fstT T) J k) S U zero A B)
    (hLeft : let T := entry (block q) ordinal
      Γ ⊢[PRAAx] realGuard (roots (sndT T) q (fstT T) J k) J L S A B) :
    Γ ⊢[PRAAx] distanceBounded (value r t y h q ordinal J k H S L U)
      (value r p y h q ordinal J k H S L U) one (unit v) := by
  let T := entry (block q) ordinal
  let R := roots (sndT T) q (fstT T) J k
  let C := rightBudget q ordinal J k H S U A
  let B' := B+C
  have hBB' : Γ ⊢[PRAAx] le B B' := le_add_right B C
  have hright := right_factor_bounds q ordinal J k H S U A B' hA (le_add_left C B)
  exact signed_later_of_clearance v r p t y h q ordinal J k H S L U B' A
    hq ho hy hh hS hL hA (le_trans hB hBB') hJ hk hU₀ hU₁ hclock hpt hs
    (height_guard_mono R S zero U A B B' hLower hBB') (height_guard_mono R S U zero A B B' hUpper hBB')
    hright (real_guard_mono R J L S A B B' hLeft hBB')

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedSignedRectangleClock
