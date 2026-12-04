import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedExteriorPoleTolerance
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.RetainedRectangleRootSelection

/-! # The exterior bare pole on the original selected and refined rectangle -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedSelectedExteriorPole

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qzero positive_product)
open GaussianRationalMetric (distanceBounded)
open RetainedRectangleRootSelection (meshDenominator leftNumerator heightNumerator)
open RetainedExteriorPoleRectangle (poleFold)
open RetainedExteriorPoleTolerance (minDegree minMesh pole_fold_tolerance)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

def refinement (H V : PTm n) : PTm n := succ (minMesh H (minDegree H V) V)

theorem refined_coordinates (H V J N M a b : PTm n) :
    let F := refinement H V
    Γ ⊢[PRAAx]
      (meshDenominator (F*N) M ≐ F*meshDenominator N M) ⋏
      (leftNumerator (F*N) M (F*a) ≐ F*leftNumerator N M a) ⋏
      (heightNumerator J (F*N) M b ≐ F*heightNumerator J N M b) := by
  let F := refinement H V
  change Γ ⊢[PRAAx] _ ⋏ _ ⋏ _
  refine .andI ?_ (.andI ?_ ?_)
  · unfold meshDenominator
    ipra_ring
  · unfold leftNumerator
    ipra_ring
  · unfold heightNumerator
    ipra_ring

/-- The literal exterior bare-pole sum meets the requested tolerance
on the same selected rectangle with an explicit integer refinement. -/
theorem selected_pole_fold_tolerance (H J N M a b V : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hM : Γ ⊢[PRAAx] le one M)
    (ha : Γ ⊢[PRAAx] le a N) (hb : Γ ⊢[PRAAx] le b M)
    (hH : Γ ⊢[PRAAx] le (J+one) H) (hV : Γ ⊢[PRAAx] le one V) :
    let F := refinement H V
    Γ ⊢[PRAAx] distanceBounded
      (poleFold (meshDenominator (F*N) M) (leftNumerator (F*N) M (F*a)) (heightNumerator J (F*N) M b))
      qzero one V := by
  let d := minDegree H V
  let F := refinement H V
  let X := F*N
  let A := F*a
  let S := meshDenominator X M
  let L := leftNumerator X M A
  let U := heightNumerator J X M b
  have hF : Γ ⊢[PRAAx] le one F := Common.one_le_succ (minMesh H d V)
  have hX := positive_product _ _ hF hN
  have h₀ : Γ ⊢[PRAAx] le one (meshDenominator N M) :=
    positive_product _ _ (positive_product _ _ (Common.one_le_succ (num 7)) hN) hM
  have hS : Γ ⊢[PRAAx] le one S :=
    positive_product _ _ (positive_product _ _ (Common.one_le_succ (num 7)) hX) hM
  have upper : Γ ⊢[PRAAx] le L (two*S) := by
    have ia : Γ ⊢[PRAAx] le A X := mul_le_mul_left F ha
    have e : Γ ⊢[PRAAx] le (two*X+X) (num 16*X) := by ipra_le 13*𝔞 X
    exact le_congr (.eqRefl _) (by unfold S meshDenominator; ipra_ring)
      (mul_le_mul_right M (le_trans (add_le_add_left (two*X) ia) e))
  have lower : Γ ⊢[PRAAx] le S (num 4*L) := by
    unfold S L meshDenominator leftNumerator
    ipra_le 4*𝔞 A*𝔞 M
  have height : Γ ⊢[PRAAx] le U (H*S) := by
    have q := add_le_add_left (J*M) hb
    have r : Γ ⊢[PRAAx] le (J*M+M) (H*M) :=
      le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_right M hH)
    exact le_congr (.eqRefl _) (by unfold S meshDenominator; ipra_ring)
      (mul_le_mul_right (num 8*X) (le_trans q r))
  have e := (refined_coordinates (Γ := Γ) H V J N M a b).andE₁
  have pay : Γ ⊢[PRAAx] le (minMesh H d V) S :=
    le_trans (le_succ_self _)
      (le_congr (Common.mul_one_right F) e.eqSymm (mul_le_mul_left F h₀))
  exact pole_fold_tolerance H d S L U V hS upper lower height hV (le_refl d) pay

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedSelectedExteriorPole
