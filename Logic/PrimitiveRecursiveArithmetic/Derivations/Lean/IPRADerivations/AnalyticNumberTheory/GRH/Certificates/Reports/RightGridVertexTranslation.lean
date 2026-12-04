import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quadratic.QuadraticRightBoxGrid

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
open ComplexLogarithmRemainder (code add normSq normSq_code eval_re_code eval_im_code)
open GaussianRootAlgebra (equal_of_values re_add im_add)
open GaussianRationalHorner (ofGaussian represents scalar_congr canonical_pair canonical_unique qadd
  qadd_canonical qadd_represents ofGaussian_represents represents_congr)
open GaussianRationalMetric (bounded bounded_of_cleared)
open RationalIntegerNormalization (normalize_preserves_value)
open RationalNormalForm (normalize_well_formed)
open QuadraticRightBoxGrid (centeredVertex)
open QuarticTaylorCoefficientProgram (anchor)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" x:max => Groth.ι (IPRA.Q.mk Γ x)

def vertexNumerator (J S H i j : PTm n) : PTm n :=
  code ⟨i, S * anchor J⟩ ⟨j, S * H⟩

private def shiftNumerator (J K S : PTm n) : PTm n :=
  code ⟨S * anchor J, S * anchor K⟩ (ZT.ofNat zero)

/-- The change of center, represented at the actual mesh denominator. -/
def centerShift (J K S : PTm n) : PTm n := ofGaussian (shiftNumerator J K S) S

theorem centered_vertex_represents (J S H i j : PTm n) (hS : Γ ⊢[PRAAx] le one S) :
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
  have hv := centered_vertex_represents J S H i j hS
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
    (represents_congr (.eqRefl _) hsum (.eqRefl _) sum) (centered_vertex_represents K S H i j hS)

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
    (centered_vertex_represents J S H i j hS)
    (le_congr (by ipra_ring) (.eqRefl _) (le_trans numBound cap))

/-- At a mesh vertex with real part in `[1/32,4]` and height at most
`J+8`, the actual centered code satisfies the exact radius `A-1/64`. -/
theorem centered_vertex_inner_disk (J S H i j : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hl : Γ ⊢[PRAAx] le S (num 32*i))
    (hr : Γ ⊢[PRAAx] le i (num 4*S)) (hj : Γ ⊢[PRAAx] le j (two*(H*S)))
    (hH : Γ ⊢[PRAAx] le H (J+num 8)) : Γ ⊢[PRAAx]
    bounded (centeredVertex J S H i j) (monus (num 64*anchor J) one) (num 64) := by
  let A := anchor J
  let G := monus (num 64*A) two
  let R := monus (num 64*A) one
  let X := monus (S*A) i
  let Y := S*H
  let Z := code (ZT.ofNat zero) ⟨j,Y⟩
  have ha : Γ ⊢[PRAAx] A ≐ num 1024*((J+num 12)*(J+num 12)) :=
    congrMul (pw_numeral 2 10) (Common.pw_two _)
  have hq : Γ ⊢[PRAAx] le (num 4) A := by
    have hJ : Γ ⊢[PRAAx] le one (J+num 12) :=
      le_trans (Common.one_le_succ (num 11)) (le_add_left (num 12) J)
    have hsquare := Common.mul_le_mul hJ hJ
    have hk : Γ ⊢[PRAAx] le (num 4) (num 1024*((J+num 12)*(J+num 12))) := by
      ipra_le 1024*sl hsquare + sl (zero_le (num 1020))
    exact le_congr (.eqRefl _) ha.eqSymm hk
  have hA : Γ ⊢[PRAAx] le i (S*A) :=
    le_trans hr (le_congr (mul_comm _ _) (.eqRefl _) (mul_le_mul_left S hq))
  have h64 : Γ ⊢[PRAAx] le (num 64*num 4) (num 64*A) := mul_le_mul_left (num 64) hq
  have hG : Γ ⊢[PRAAx] le two (num 64*A) :=
    le_trans (le_of_eq_add (d := num 254) (by ipra_ring)) h64
  have hR : Γ ⊢[PRAAx] le one (num 64*A) := le_trans Common.one_le_two hG
  have ex := natEq (eq_add_of_le hA)
  have eg := natEq (eq_add_of_le hG)
  have er := natEq (eq_add_of_le hR)
  ipra_simps
  have hX : Γ ⊢[PRAAx] le (num 64*X) (G*S) := by
    ipra_le 2*sl hl using
      try dsimp only [X,G]
      try ipra_simps
      linear_combination 64*ex - 𝔞 S*eg
  have hY : Γ ⊢[PRAAx] le (normSq Z) (Y*Y) := by
    ipra_le 𝔞 j*sl hj using
      simp only [Z, normSq_code, ZT.toZ_ofNat]
      simp only [ZT.toZ]
      dsimp only [Y]
      ipra_simps
      ring
  have hGrow : Γ ⊢[PRAAx] le (num 4096*(H*H)) (two*G+one) := by
    have hH' : Γ ⊢[PRAAx] le H (J+num 12) :=
      le_trans hH (le_of_eq_add (d := num 4) (by ipra_ring))
    have hH2 := Common.mul_le_mul hH' hH'
    have ea := natEq ha
    ipra_simps
    ipra_le 4096*sl hH2 + 124*sl hq + sl (zero_le (num 493)) using
      try dsimp only [G]
      try ipra_simps
      linear_combination 4*ea - 2*eg
  have hRNext : Γ ⊢[PRAAx] R ≐ G+one := by
    apply deriveNat
    dsimp only [R,G]
    ipra_simps
    linear_combination eg-er
  have eNorm : Γ ⊢[PRAAx] normSq (vertexNumerator J S H i j) ≐ X*X+normSq Z := by
    apply deriveNat
    ipra_simps
    simp only [vertexNumerator, Z, normSq_code, ZT.toZ_ofNat]
    simp only [ZT.toZ]
    dsimp only [A,X,Y] at ex ⊢
    ipra_simps
    rw [ex]
    ring
  apply bounded_of_cleared _ _ _ _ _ hS (Common.one_le_succ (num 63)) (centered_vertex_represents J S H i j hS)
  have eNorm' := natEq eNorm
  have eNext := natEq hRNext
  ipra_simps
  have hx2 := Common.mul_le_mul hX hX
  have hg := mul_le_mul_right (S*S) hGrow
  ipra_le sl hx2 + 4096*sl hY + sl hg using
    dsimp only [R] at eNext
    try ipra_simps
    rw [eNorm', eNext]
    try dsimp only [Y]
    try ipra_simps
    ring

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RightGridVertexTranslation
