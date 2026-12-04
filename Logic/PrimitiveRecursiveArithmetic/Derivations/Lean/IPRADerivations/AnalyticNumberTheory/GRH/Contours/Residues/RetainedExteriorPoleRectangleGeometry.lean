import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedExteriorPolePrimitiveStep
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.RetainedRectanglePrimitiveError

/-! # Physical queries and unit-cell steps of the original selected rectangle -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedExteriorPoleRectangleGeometry

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (code scale oneCode eval_re_code eval_im_code normSq normSq_one normSq_code)
open GaussianRootAlgebra (equal equal_of_values re_add im_add re_sub im_sub re_scale im_scale re_one im_one)
open GaussianRationalHorner (represents qadd ofGaussian ofGaussian_represents ofGaussian_canonical qadd_canonical
  qadd_represents canonical_unique represents_congr)
open GaussianRationalMetric (qsub qsub_represents qsub_canonical bounded distanceBounded bounded_of_same_denominator)
open GaussianRationalNaturalScale (naturalPoint natural_point_represents)
open RetainedHorizontalContourGeometry (point centered)
open QuarticTaylorCoefficientProgram (anchor)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def numerator (x a b : PTm n) : PTm n :=
  code (ZT.ofNat x) (⟨a,b⟩ : ZT n)

theorem physical_query (J x S a b : PTm n) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] qadd (centered J x S a b) (naturalPoint (anchor J)) ≐ point x S a b := by
  let A := code (⟨x,S*anchor J⟩ : ZT n) (⟨a,b⟩ : ZT n)
  let B := scale S (scale (anchor J) oneCode)
  let C := numerator x a b
  have hp : Γ ⊢[PRAAx] represents (naturalPoint (anchor J)) B S :=
    GaussianRationalSyntheticDivision.rescale_to _ _ one S S (natural_point_represents (anchor J)) (one_mul S)
  have he : Γ ⊢[PRAAx] equal (ComplexLogarithmRemainder.add A B) C := by
    apply equal_of_values
    · rw [re_add,re_scale,re_scale,re_one]
      dsimp only [A,C,numerator]
      rw [eval_re_code,eval_re_code,ZT.toZ_ofNat]
      simp only [ZT.toZ]
      ipra_simps
      ring
    · rw [im_add,im_scale,im_scale,im_one]
      dsimp only [A,C,numerator]
      rw [eval_im_code,eval_im_code]
      ring
  exact canonical_unique _ _ C S (qadd_canonical _ _) (ofGaussian_canonical _ _ hS) hS
    (represents_congr (.eqRefl _) he (.eqRefl _) (qadd_represents _ _ A B S hS (ofGaussian_represents A S hS) hp))
    (ofGaussian_represents C S hS)

/-- One physical horizontal cell runs to the right by 1/S. -/
def horizontalStep (S : PTm n) : PTm n := ofGaussian oneCode S

ipra_subst horizontalStep

private theorem difference_of_numerators (x X S a b A B C : PTm n)
    (hS : Γ ⊢[PRAAx] le one S)
    (he : Γ ⊢[PRAAx] equal (GaussianRootAlgebra.sub (numerator X A B) (numerator x a b)) C) :
    Γ ⊢[PRAAx] qsub (point X S A B) (point x S a b) ≐ ofGaussian C S := by
  have rep := qsub_represents (point X S A B) (point x S a b) _ _ S hS
    (ofGaussian_represents (numerator X A B) S hS) (ofGaussian_represents (numerator x a b) S hS)
  exact canonical_unique _ _ C S (qsub_canonical _ _) (ofGaussian_canonical _ _ hS) hS
    (represents_congr (.eqRefl _) he (.eqRefl _) rep) (ofGaussian_represents C S hS)

theorem horizontal_displacement (x S a b : PTm n) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] qsub (point (succ x) S a b) (point x S a b) ≐ horizontalStep S := by
  apply difference_of_numerators _ _ _ _ _ _ _ _ hS
  apply equal_of_values
  · rw [re_sub,re_one]
    simp only [numerator,eval_re_code,ZT.toZ_ofNat]
    ipra_simps
    ring
  · rw [im_sub,im_one]
    simp only [numerator,eval_im_code]
    ring

theorem vertical_displacement (x S a b : PTm n) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] qsub (point x S (succ a) b) (point x S a b) ≐ RetainedRightContourRootSum.contourStep S := by
  apply difference_of_numerators _ _ _ _ _ _ _ _ hS
  apply equal_of_values
  · rw [re_sub]
    simp only [numerator,eval_re_code,ZT.toZ_ofNat,ComplexPhase.numerator]
    ipra_simps
    ring
  · rw [im_sub]
    dsimp only [numerator,ComplexPhase.numerator]
    rw [eval_im_code,eval_im_code,eval_im_code]
    simp only [ZT.toZ]
    ipra_simps
    ring

theorem horizontal_distance (x S a b : PTm n) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] distanceBounded (point (succ x) S a b) (point x S a b) one S :=
  GaussianRationalReciprocal.bound_congr (horizontal_displacement x S a b hS).eqSymm (.eqRefl _) (.eqRefl _)
    (bounded_of_same_denominator hS (ofGaussian_represents oneCode S hS)
      (le_congr normSq_one.eqSymm (one_mul one).eqSymm (le_refl one)))

theorem vertical_distance (x S a b : PTm n) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] distanceBounded (point x S (succ a) b) (point x S a b) one S := by
  have e : Γ ⊢[PRAAx] normSq (ComplexPhase.numerator one zero) ≐ one*one := by
    apply deriveNat
    rw [ComplexPhase.numerator,normSq_code,ZT.toZ_ofNat]
    simp only [ZT.toZ]
    ipra_simps
    ring
  exact GaussianRationalReciprocal.bound_congr (vertical_displacement x S a b hS).eqSymm (.eqRefl _) (.eqRefl _)
    (bounded_of_same_denominator hS (ofGaussian_represents _ _ hS) (le_congr e.eqSymm (.eqRefl _) (le_refl _)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedExteriorPoleRectangleGeometry
