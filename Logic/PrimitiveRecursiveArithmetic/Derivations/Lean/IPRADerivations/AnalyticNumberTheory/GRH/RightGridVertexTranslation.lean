import IPRADerivations.AnalyticNumberTheory.GRH.QuadraticRightBoxGrid

/-!
# Translate a report vertex between Taylor centers

The same rational mesh indices describe the same report point at both
cutoffs. Different Taylor centers change only the real coordinate by
the difference of the two centers.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RightGridVertexTranslation

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (code add eval_re_code eval_im_code)
open GaussianRootAlgebra (equal_of_values re_add im_add)
open GaussianRationalHorner (ofGaussian represents scalar_congr canonical_pair canonical_unique qadd
  qadd_canonical qadd_represents ofGaussian_represents represents_congr)
open RationalIntegerNormalization (normalize_preserves_value)
open RationalNormalForm (normalize_well_formed)
open QuadraticRightBoxGrid (centeredVertex)
open QuarticTaylorCoefficientProgram (anchor)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def vertexNumerator (J S H i j : PTm n) : PTm n :=
  code ⟨i, S * anchor J⟩ ⟨j, S * H⟩

private def shiftNumerator (J K S : PTm n) : PTm n :=
  code ⟨S * anchor J, S * anchor K⟩ (ZT.ofNat zero)

/-- The change of center, represented at the actual mesh denominator. -/
def centerShift (J K S : PTm n) : PTm n := ofGaussian (shiftNumerator J K S) S

private theorem original_represents (J S H i j : PTm n) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] represents (centeredVertex J S H i j) (vertexNumerator J S H i j) S := by
  refine .andI
    (scalar_congr (fst_pair _ _).eqSymm ?_ (.eqRefl _) (normalize_preserves_value _ _ hS))
    (scalar_congr (snd_pair _ _).eqSymm ?_ (.eqRefl _) (normalize_preserves_value _ _ hS))
  · apply ZT.derive
    rw [vertexNumerator, eval_re_code]
  · apply ZT.derive
    rw [vertexNumerator, eval_im_code]

/-- Adding the real shift to the actual centered code exactly gives the
query code used by the other Taylor center at the same report vertex. -/
theorem centered_vertex_translate (J K S H i j : PTm n) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] qadd (centeredVertex J S H i j) (centerShift J K S) ≐
      centeredVertex K S H i j := by
  have hv := original_represents J S H i j hS
  have hs := ofGaussian_represents (Γ := Γ) (shiftNumerator J K S) S hS
  have sum := qadd_represents _ _ _ _ _ hS hv hs
  have hsum : Γ ⊢[PRAAx] GaussianRootAlgebra.equal
      (add (vertexNumerator J S H i j) (shiftNumerator J K S)) (vertexNumerator K S H i j) := by
    apply equal_of_values
    · simp only [re_add, vertexNumerator, shiftNumerator, eval_re_code]
      simp only [ZT.toZ]
      ring
    · simp only [im_add, vertexNumerator, shiftNumerator, eval_im_code, ZT.toZ_ofNat]
      ipra_simps
      exact _root_.add_zero _
  exact canonical_unique _ _ _ _ (qadd_canonical _ _)
    (canonical_pair _ _ (normalize_well_formed _ _ hS) (normalize_well_formed _ _ hS)) hS
    (represents_congr (.eqRefl _) hsum (.eqRefl _) sum) (original_represents K S H i j hS)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RightGridVertexTranslation
