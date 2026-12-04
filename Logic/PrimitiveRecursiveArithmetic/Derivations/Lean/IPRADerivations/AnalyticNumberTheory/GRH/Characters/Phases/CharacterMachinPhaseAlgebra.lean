import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.CharacterPiRadius
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.CharacterMachinFullTurnName
import IPRADerivations.Analysis.Trigonometry.Arctangent.Cayley.Coordinates.GaussianArctangentCayleyValues
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianRationalMatrixFiniteSums

/-!
# Exact finite Machin phase algebra

At every literal precision the report's full-turn argument is four
times the signed combination of the two arctangent prefix arguments.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CharacterMachinPhaseAlgebra

open_ipra
open LeanProofs.IPRA.Analysis
open CharacterPiObservation (arctanSample piSample)
open CharacterPiRadius (machin piSample_eq_machin)
open CharacterRootObservation (phaseInput)
open ComplexLogarithmRemainder (code mul scale eval_re_code eval_im_code)
open GaussianArctangentCayleyValues (imaginaryCode)
open GaussianRationalCoefficientScaling (qmul_add)
open GaussianRationalHorner (ofGaussian qmul canonical_unique ofGaussian_canonical ofGaussian_represents
  ofGaussian_congr qmul_canonical qmul_represents represents_rescale represents_congr)
open GaussianRationalMetric (qnegative qnegative_canonical qnegative_represents qsub)
open GaussianRationalMatrixFiniteSums (negative_as_minusOne)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr)
open GaussianReciprocalHorner (qmul_associative)
open GaussianRootAlgebra (equal equal_of_values equal_refl re_mul im_mul re_scale im_scale re_neg im_neg)
open StandardGaussianFiniteFolds (naturalPoint)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def realCode (a : PTm n) : PTm n := code (ZT.ofNat a) (ZT.ofNat zero)
private def twiceImaginaryCode : PTm n := code (ZT.ofNat zero) (ZT.ofNat two)
private def negativeFourCode : PTm n := code (-(ZT.ofNat (num 4))) (ZT.ofNat zero)
private def negativeFour : PTm n := ofGaussian negativeFourCode one

def halfImaginary : PTm n := ofGaussian imaginaryCode two
def twiceImaginary : PTm n := ofGaussian twiceImaginaryCode one

/-- Four times the first twice-imaginary arctangent prefix minus the second. -/
def quarterExpression (x y : PTm n) : PTm n :=
  qsub (qmul (naturalPoint (num 4)) (qmul twiceImaginary x)) (qmul twiceImaginary y)

private theorem scaled_positive :
    Γ ⊢[PRAAx] qmul (halfImaginary : PTm n) (naturalPoint (num 16)) ≐
      qmul (naturalPoint (num 4)) twiceImaginary := by
  let a : PTm n := imaginaryCode
  let b := realCode (num 16 : PTm n)
  let c := realCode (num 4 : PTm n)
  let d : PTm n := twiceImaginaryCode
  have h₁ : Γ ⊢[PRAAx] le one one := le_refl one
  have h₂ : Γ ⊢[PRAAx] le one two := le_succ_self one
  have hleft := qmul_represents (ofGaussian a two) (ofGaussian b one) a b two one h₂ h₁
    (ofGaussian_represents a two h₂) (ofGaussian_represents b one h₁)
  have hright := qmul_represents (ofGaussian c one) (ofGaussian d one) c d one one h₁ h₁
    (ofGaussian_represents c one h₁) (ofGaussian_represents d one h₁)
  have heq : Γ ⊢[PRAAx] equal (scale two (mul c d)) (mul a b) := by
    dsimp only [a,b,c,d]
    apply equal_of_values <;>
      simp only [realCode,imaginaryCode,twiceImaginaryCode,re_mul,im_mul,re_scale,im_scale,
        eval_re_code,eval_im_code,ZT.toZ_ofNat] <;> ipra_simps <;> ring
  exact canonical_unique _ _ _ two (qmul_canonical _ _) (qmul_canonical _ _) h₂
    (represents_congr (.eqRefl _) (equal_refl _) (Common.mul_one_right two) hleft)
    (represents_congr (.eqRefl _) heq (by ipra_ring) (represents_rescale _ _ _ two hright))

private theorem scaled_negative :
    Γ ⊢[PRAAx] qmul (halfImaginary : PTm n) negativeFour ≐ qnegative twiceImaginary := by
  let a : PTm n := imaginaryCode
  let b : PTm n := negativeFourCode
  let c : PTm n := twiceImaginaryCode
  have h₁ : Γ ⊢[PRAAx] le one one := le_refl one
  have h₂ : Γ ⊢[PRAAx] le one two := le_succ_self one
  have hleft := qmul_represents (ofGaussian a two) (ofGaussian b one) a b two one h₂ h₁
    (ofGaussian_represents a two h₂) (ofGaussian_represents b one h₁)
  have hright := qnegative_represents (ofGaussian c one) c one (ofGaussian_represents c one h₁)
  have heq : Γ ⊢[PRAAx] equal (scale two (ComplexLogarithmRemainder.neg c)) (mul a b) := by
    dsimp only [a,b,c]
    apply equal_of_values <;>
      simp only [imaginaryCode,negativeFourCode,twiceImaginaryCode,re_mul,im_mul,re_neg,im_neg,re_scale,im_scale,
        eval_re_code,eval_im_code,ZT.toZ_ofNat,ZT.toZ_neg] <;> ipra_simps <;> ring
  exact canonical_unique _ _ _ two (qmul_canonical _ _) (qnegative_canonical _) h₂
    (represents_congr (.eqRefl _) (equal_refl _) (Common.mul_one_right two) hleft)
    (represents_congr (.eqRefl _) heq (one_mul two) (represents_rescale _ _ _ two hright))

private theorem four_half :
    Γ ⊢[PRAAx] qmul (naturalPoint (num 4 : PTm n)) halfImaginary ≐ twiceImaginary := by
  let a := realCode (num 4 : PTm n)
  let b : PTm n := imaginaryCode
  let c : PTm n := twiceImaginaryCode
  have h₁ : Γ ⊢[PRAAx] le one one := le_refl one
  have h₂ : Γ ⊢[PRAAx] le one two := le_succ_self one
  have hleft := qmul_represents (ofGaussian a one) (ofGaussian b two) a b one two h₁ h₂
    (ofGaussian_represents a one h₁) (ofGaussian_represents b two h₂)
  have hright := represents_rescale (ofGaussian c one) c one two (ofGaussian_represents c one h₁)
  have heq : Γ ⊢[PRAAx] equal (scale two c) (mul a b) := by
    dsimp only [a,b,c]
    apply equal_of_values <;>
      simp only [realCode,imaginaryCode,twiceImaginaryCode,re_mul,im_mul,re_scale,im_scale,
        eval_re_code,eval_im_code,ZT.toZ_ofNat] <;> ipra_simps <;> ring
  exact canonical_unique _ _ _ (one*two) (qmul_canonical _ _) (ofGaussian_canonical _ _ h₁)
    (le_congr (.eqRefl _) (one_mul two).eqSymm h₂) hleft
    (represents_congr (.eqRefl _) heq (.eqRefl _) hright)

private theorem negative_left (z w : PTm n) :
    Γ ⊢[PRAAx] qmul (qnegative z) w ≐ qnegative (qmul z w) :=
  (qmul_congr (negative_as_minusOne z) (.eqRefl _)).eqTrans
    ((qmul_associative _ _ _).eqTrans (negative_as_minusOne (qmul z w)).eqSymm)

/-- The half-imaginary multiple of the literal Machin weights is the quarter-turn combination. -/
theorem quarter_machin (x y : PTm n) :
    Γ ⊢[PRAAx] qmul halfImaginary (machin x y) ≐ quarterExpression x y := by
  let c := naturalPoint (num 16 : PTm n)
  change Γ ⊢[PRAAx] qmul halfImaginary (GaussianRationalHorner.qadd (qmul c x) (qmul negativeFour y)) ≐ _
  have left := (qmul_associative (Γ := Γ) halfImaginary c x).eqSymm.eqTrans
    ((qmul_congr scaled_positive (.eqRefl x)).eqTrans (qmul_associative _ _ _))
  have right := (qmul_associative (Γ := Γ) halfImaginary negativeFour y).eqSymm.eqTrans
    ((qmul_congr scaled_negative (.eqRefl y)).eqTrans (negative_left twiceImaginary y))
  exact (qmul_add _ _ _).eqTrans (qadd_congr left right)

/-- The literal full turn is twice the imaginary unit times the same
Machin sample used by the signed contour normalizer. -/
theorem full_turn_phase_literal (p : PTm n) : Γ ⊢[PRAAx] phaseInput p one one ≐
    qmul twiceImaginary (piSample (p+num 3)) := by
  unfold phaseInput
  have hcoef : Γ ⊢[PRAAx] ofGaussian (code (ZT.ofNat zero) (ZT.ofNat (two*one))) one ≐ twiceImaginary := by
    apply ofGaussian_congr _ (.eqRefl _)
    unfold twiceImaginaryCode
    have hmul : Γ ⊢[PRAAx] two*one ≐ two := Common.mul_one_right two
    ipra_congr (code (ZT.ofNat zero) (ZT.ofNat (var 0)) : PTm 1) with [hmul] using
      [ComplexLogarithmRemainder.subst_code,ZT.subst,ZT.ofNat]
  exact qmul_congr hcoef (.eqRefl _)

/-- The original finite phase uses both arctangent prefixes at the same literal cutoff. -/
theorem full_turn_phase (p : PTm n) : Γ ⊢[PRAAx] phaseInput p one one ≐
    qmul (naturalPoint (num 4))
      (quarterExpression (arctanSample (num 5) ((p+num 3)+num 5))
        (arctanSample (num 239) ((p+num 3)+num 5))) := by
  let x := arctanSample (num 5) ((p+num 3)+num 5)
  let y := arctanSample (num 239) ((p+num 3)+num 5)
  exact (full_turn_phase_literal p).eqTrans ((qmul_congr (.eqRefl _) (piSample_eq_machin (p+num 3))).eqTrans
    ((qmul_congr four_half.eqSymm (.eqRefl (machin x y))).eqTrans
      ((qmul_associative _ _ _).eqTrans (qmul_congr (.eqRefl _) (quarter_machin x y)))))

theorem full_turn_name_at (p z : PTm n) : Γ ⊢[PRAAx]
    ap2 CharacterMachinFullTurnName.fullTurnName p z ≐
      qmul (naturalPoint (num 4))
        (quarterExpression (arctanSample (num 5) ((p+num 3)+num 5))
          (arctanSample (num 239) ((p+num 3)+num 5))) :=
  (CharacterMachinFullTurnName.name_at p one z (le_refl one)).eqTrans (full_turn_phase p)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CharacterMachinPhaseAlgebra
