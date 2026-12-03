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
local notation "𝔞" x:max => Groth.ι (IPRA.Q.mk Γ x)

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

/-- On the original report rectangle the centered rational query lies within
the radius used by the literal Taylor coefficient clock. -/
theorem centered_vertex_bounded (J S H i j : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hH : Γ ⊢[PRAAx] le H J)
    (hi : Γ ⊢[PRAAx] le i (num 4*S)) (hj : Γ ⊢[PRAAx] le j (two*H*S)) :
    Γ ⊢[PRAAx] GaussianRationalMetric.bounded (centeredVertex J S H i j) (succ (anchor J)) one := by
  let A := anchor J
  let a := S*A
  let b := S*H
  let X := J+num 12
  have hX : Γ ⊢[PRAAx] le one X :=
    le_trans (Common.one_le_succ (num 11)) (le_add_left (num 12) J)
  have hP := GaussianFactorBudget.power_positive (Γ := Γ) X two hX
  have hB := GaussianFactorBudget.power_positive (Γ := Γ) two (num 10) Common.one_le_two
  have ha : Γ ⊢[PRAAx] le two A := by
    have hl : Γ ⊢[PRAAx] le one (num 10) := Common.one_le_succ (num 9)
    have ht := le_congr (Common.pw_one two) (.eqRefl _) (pw_le_pw_exp Common.one_le_two hl)
    exact le_trans ht (le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left (pw two (num 10)) hP))
  have hb : Γ ⊢[PRAAx] le (H*H) A := by
    have hs := le_trans hH (le_add_right J (num 12))
    have hh := AnalyticNumberTheory.PhiLower.le_mul_mono hs hs
    have he : Γ ⊢[PRAAx] le (pw X two) A :=
      le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right (pw X two) hB)
    exact le_trans (le_congr (.eqRefl _) (Common.pw_two X).eqSymm hh) he
  have hi' : Γ ⊢[PRAAx] le i (two*a) :=
    le_trans hi (le_congr (by ipra_ring) (by dsimp only [a]; ipra_ring)
      (mul_le_mul_left (two*S) ha))
  have hj' : Γ ⊢[PRAAx] le j (two*b) :=
    le_congr (.eqRefl _) (by dsimp only [b]; ipra_ring) hj
  have xi := mul_le_mul_right i hi'
  have yj := mul_le_mul_right j hj'
  have numBound : Γ ⊢[PRAAx] le (ComplexLogarithmRemainder.normSq (vertexNumerator J S H i j))
      (a*a+b*b) := by
    have e : 𝔞 (ComplexLogarithmRemainder.normSq (vertexNumerator J S H i j)) =
        (𝔞 i - 𝔞 a)^2 + (𝔞 j - 𝔞 b)^2 := by
      rw [ComplexLogarithmRemainder.normSq_eval,vertexNumerator,eval_re_code,eval_im_code]
      rfl
    ipra_le sl xi + sl yj with e
  have radii : Γ ⊢[PRAAx] le (A*A+H*H) (succ A*succ A) := by
    ipra_le sl hb + 𝔞 A + 1
  have cap : Γ ⊢[PRAAx] le (a*a+b*b) (succ A*succ A*(S*S)) :=
    le_congr (by dsimp only [a,b]; ipra_ring) (.eqRefl _) (mul_le_mul_right (S*S) radii)
  exact GaussianRationalMetric.bounded_of_cleared _ _ S _ one hS (le_refl one)
    (original_represents J S H i j hS)
    (le_congr (by ipra_ring) (.eqRefl _) (le_trans numBound cap))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RightGridVertexTranslation
