import IPRADerivations.AnalyticNumberTheory.GRH.RetainedVerticalContourClearance

/-! # Certified rational edge gaps survive common contour refinement -/

set_option autoImplicit false
set_option maxHeartbeats 430000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedContourGuardScaling

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open LeanProofs.IPRA.Probability.Variance (ad)
open LeanProofs.IPRA.Probability.MedianWeighted (ad_mul)
open GaussianRationalL1 (rawDen rawGaussian)
open ComplexLogarithmRemainder (re im)
open RetainedHorizontalContourClearance (rootGapDenominator rootGapNumerator heightGuard height_guard_at)
open RetainedVerticalContourClearance (realGapNumerator realGuard real_guard_at)
open QuarticTaylorCoefficientProgram (anchor)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem ad_congr {a b c d : PTm n} (h : Γ ⊢[PRAAx] a ≐ c) (j : Γ ⊢[PRAAx] b ≐ d) :
    Γ ⊢[PRAAx] ad a b ≐ ad c d := by
  ipra_congr (ad (var 0) (var 1) : PTm 2) with [h,j] using [ad]

theorem height_gap_scale (F S a b r : PTm n) :
    Γ ⊢[PRAAx] rootGapNumerator (F*S) (F*a) (F*b) r ≐ F*rootGapNumerator S a b r := by
  let g := im (rawGaussian r)
  let d := rawDen r
  have x : Γ ⊢[PRAAx] d*(F*a)+(F*S)*g.neg ≐ F*(d*a+S*g.neg) := by ipra_ring
  have y : Γ ⊢[PRAAx] d*(F*b)+(F*S)*g.pos ≐ F*(d*b+S*g.pos) := by ipra_ring
  exact (ad_congr x y).eqTrans (ad_mul F _ _)

theorem real_gap_scale (F J x S r : PTm n) :
    Γ ⊢[PRAAx] realGapNumerator J (F*x) (F*S) r ≐ F*realGapNumerator J x S r := by
  let g := re (rawGaussian r)
  let d := rawDen r
  have a : Γ ⊢[PRAAx] d*(F*x)+(F*S)*g.neg ≐ F*(d*x+S*g.neg) := by ipra_ring
  have b : Γ ⊢[PRAAx] d*((F*S)*anchor J)+(F*S)*g.pos ≐ F*(d*(S*anchor J)+S*g.pos) := by ipra_ring
  exact (ad_congr a b).eqTrans (ad_mul F _ _)

private theorem denominator_scale (F S r : PTm n) :
    Γ ⊢[PRAAx] rootGapDenominator (F*S) r ≐ F*rootGapDenominator S r := mul_assoc _ _ _

/-- Literal clearance of each root is scaled by the same integer in
the numerator and denominator. The original rational bound is reused. -/
theorem height_guard_scale (F R S a b G E : PTm n) (h : Γ ⊢[PRAAx] heightGuard R S a b G E) :
    Γ ⊢[PRAAx] heightGuard R (F*S) (F*a) (F*b) G E := by
  refine .allI (.impI ?_)
  let s (p : PTm n) := Syn.shift p
  let j : PTm (n+1) := var 0
  let Δ := lt j (length (s R)) :: Γ.map Fm.shift
  let r := entry (s R) j
  have hs : Δ ⊢[PRAAx] heightGuard (s R) (s S) (s a) (s b) (s G) (s E) := by
    simpa [Δ,s,Fm.shift,Syn.shift] using h.shift.wk
  have g := height_guard_at (s R) (s S) (s a) (s b) (s G) (s E) j hs (.hyp0 : Δ ⊢[PRAAx] lt j (length (s R)))
  have d := (congrMul (.eqRefl (s G)) (denominator_scale (Γ := Δ) (s F) (s S) r)).eqTrans
    (by ipra_ring : Δ ⊢[PRAAx] s G*(s F*rootGapDenominator (s S) r) ≐ s F*(s G*rootGapDenominator (s S) r))
  have u := (congrMul (.eqRefl (s E)) (height_gap_scale (Γ := Δ) (s F) (s S) (s a) (s b) r)).eqTrans
    (by ipra_ring : Δ ⊢[PRAAx] s E*(s F*rootGapNumerator (s S) (s a) (s b) r) ≐
      s F*(s E*rootGapNumerator (s S) (s a) (s b) r))
  simpa [Δ,s,j,r,Syn.shift] using le_congr d.eqSymm u.eqSymm (mul_le_mul_left (s F) g)

theorem real_guard_scale (F R J x S G E : PTm n) (h : Γ ⊢[PRAAx] realGuard R J x S G E) :
    Γ ⊢[PRAAx] realGuard R J (F*x) (F*S) G E := by
  refine .allI (.impI ?_)
  let s (p : PTm n) := Syn.shift p
  let j : PTm (n+1) := var 0
  let Δ := lt j (length (s R)) :: Γ.map Fm.shift
  let r := entry (s R) j
  have hs : Δ ⊢[PRAAx] realGuard (s R) (s J) (s x) (s S) (s G) (s E) := by
    simpa [Δ,s,Fm.shift,Syn.shift] using h.shift.wk
  have g := real_guard_at (s R) (s J) (s x) (s S) (s G) (s E) j hs (.hyp0 : Δ ⊢[PRAAx] lt j (length (s R)))
  have d := (congrMul (.eqRefl (s G)) (denominator_scale (Γ := Δ) (s F) (s S) r)).eqTrans
    (by ipra_ring : Δ ⊢[PRAAx] s G*(s F*rootGapDenominator (s S) r) ≐ s F*(s G*rootGapDenominator (s S) r))
  have u := (congrMul (.eqRefl (s E)) (real_gap_scale (Γ := Δ) (s F) (s J) (s x) (s S) r)).eqTrans
    (by ipra_ring : Δ ⊢[PRAAx] s E*(s F*realGapNumerator (s J) (s x) (s S) r) ≐
      s F*(s E*realGapNumerator (s J) (s x) (s S) r))
  simpa [Δ,s,j,r,Syn.shift] using le_congr d.eqSymm u.eqSymm (mul_le_mul_left (s F) g)

theorem refined_side_guards (F R J S L U G E : PTm n)
    (hb : Γ ⊢[PRAAx] heightGuard R S zero U G E)
    (ht : Γ ⊢[PRAAx] heightGuard R S U zero G E)
    (hl : Γ ⊢[PRAAx] realGuard R J L S G E) :
    Γ ⊢[PRAAx] heightGuard R (F*S) zero (F*U) G E ⋏
      (heightGuard R (F*S) (F*U) zero G E ⋏ realGuard R J (F*L) (F*S) G E) := by
  have e := mul_zero (Γ := Γ) F
  have b : Γ ⊢[PRAAx] heightGuard R (F*S) zero (F*U) G E := by
    let P : Fm PTm 6 := heightGuard (var 0) (var 1) (var 2) (var 3) (var 4) (var 5)
    exact by
      simpa [P] using (Prf.eqSubst P ![R,F*S,F*zero,F*U,G,E] ![R,F*S,zero,F*U,G,E]
        (fun i => by fin_cases i <;> first | exact e | exact .eqRefl _)
        (by simpa [P] using height_guard_scale F R S zero U G E hb))
  have t : Γ ⊢[PRAAx] heightGuard R (F*S) (F*U) zero G E := by
    let P : Fm PTm 6 := heightGuard (var 0) (var 1) (var 2) (var 3) (var 4) (var 5)
    exact by
      simpa [P] using (Prf.eqSubst P ![R,F*S,F*U,F*zero,G,E] ![R,F*S,F*U,zero,G,E]
        (fun i => by fin_cases i <;> first | exact e | exact .eqRefl _)
        (by simpa [P] using height_guard_scale F R S U zero G E ht))
  exact .andI b (.andI t (real_guard_scale F R J L S G E hl))

/-- The signed coordinate conventions of all original sides are
preserved when scaling the contour by one common positive factor. -/
theorem refined_guards (F R J S L U G E : PTm n)
    (hb : Γ ⊢[PRAAx] heightGuard R S zero U G E)
    (ht : Γ ⊢[PRAAx] heightGuard R S U zero G E)
    (hr : Γ ⊢[PRAAx] realGuard R J (two*S) S G E)
    (hl : Γ ⊢[PRAAx] realGuard R J L S G E) :
    Γ ⊢[PRAAx] heightGuard R (F*S) zero (F*U) G E ⋏
      (heightGuard R (F*S) (F*U) zero G E ⋏
        (realGuard R J (two*(F*S)) (F*S) G E ⋏ realGuard R J (F*L) (F*S) G E)) := by
  have u : Γ ⊢[PRAAx] F*(two*S) ≐ two*(F*S) := by ipra_ring
  have r : Γ ⊢[PRAAx] realGuard R J (two*(F*S)) (F*S) G E := by
    let P : Fm PTm 6 := realGuard (var 0) (var 1) (var 2) (var 3) (var 4) (var 5)
    exact by
      simpa [P] using (Prf.eqSubst P ![R,J,F*(two*S),F*S,G,E] ![R,J,two*(F*S),F*S,G,E]
        (fun i => by fin_cases i <;> first | exact u | exact .eqRefl _)
        (by simpa [P] using real_guard_scale F R J (two*S) S G E hr))
  have sides := refined_side_guards F R J S L U G E hb ht hl
  exact .andI sides.andE₁ (.andI sides.andE₂.andE₁ (.andI r sides.andE₂.andE₂))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedContourGuardScaling
