import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.RetainedVerticalContourClearance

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
open RetainedHorizontalContourClearance (rootGapDenominator rootGapNumerator heightGuard subst_rootGapNumerator)
open RetainedVerticalContourClearance (realGapNumerator realGuard subst_realGapNumerator)
open QuarticTaylorCoefficientProgram (anchor)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem ad_congr {a b c d : PTm n} (h : Γ ⊢[PRAAx] a ≐ c) (j : Γ ⊢[PRAAx] b ≐ d) :
    Γ ⊢[PRAAx] ad a b ≐ ad c d := by
  ipra_congr (ad (var 0) (var 1) : PTm 2) with [h,j] using [ad]

private theorem factor_gap (F d x S g : PTm n) :
    Γ ⊢[PRAAx] d*(F*x)+(F*S)*g ≐ F*(d*x+S*g) := by ipra_ring

private theorem swap_factors (a b c : PTm n) :
    Γ ⊢[PRAAx] a*(b*c) ≐ b*(a*c) :=
  (mul_assoc a b c).eqSymm.eqTrans
    ((congrMul (mul_comm a b) (.eqRefl c)).eqTrans (mul_assoc b a c))

theorem height_gap_scale (F S a b r : PTm n) :
    Γ ⊢[PRAAx] rootGapNumerator (F*S) (F*a) (F*b) r ≐ F*rootGapNumerator S a b r := by
  let g := im (rawGaussian r)
  let d := rawDen r
  exact (ad_congr (factor_gap F d a S g.neg) (factor_gap F d b S g.pos)).eqTrans (ad_mul F _ _)

theorem real_gap_scale (F J x S r : PTm n) :
    Γ ⊢[PRAAx] realGapNumerator J (F*x) (F*S) r ≐ F*realGapNumerator J x S r := by
  let g := re (rawGaussian r)
  let d := rawDen r
  have h := (mul_assoc (Γ := Γ) F S (anchor J))
  have b := (congrAdd (congrMul (.eqRefl d) h) (.eqRefl ((F*S)*g.pos))).eqTrans
    (factor_gap F d (S*anchor J) S g.pos)
  exact (ad_congr (factor_gap F d x S g.neg) b).eqTrans (ad_mul F _ _)

private theorem denominator_scale (F S r : PTm n) :
    Γ ⊢[PRAAx] rootGapDenominator (F*S) r ≐ F*rootGapDenominator S r := mul_assoc _ _ _

theorem scale_clearance (F S r G E u v : PTm n)
    (gap : Γ ⊢[PRAAx] v ≐ F*u)
    (guard : Γ ⊢[PRAAx] le (G*rootGapDenominator S r) (E*u)) :
    Γ ⊢[PRAAx] le (G*rootGapDenominator (F*S) r) (E*v) := by
  have left := (congrMul (.eqRefl G) (denominator_scale (Γ := Γ) F S r)).eqTrans
    (swap_factors G F (rootGapDenominator S r))
  have right := (congrMul (.eqRefl E) gap).eqTrans (swap_factors E F u)
  exact le_congr left.eqSymm right.eqSymm (mul_le_mul_left F guard)

private theorem shift_scale_eq (F a a' : PTm n) (h : Γ ⊢[PRAAx] a' ≐ F*a) :
    Γ.map Fm.shift ⊢[PRAAx] Syn.shift a' ≐ Syn.shift F*Syn.shift a := by
  simpa only [Fm.shift, Syn.shift, Fm.subst_eq, PTm.subst_mul] using h.shift

private theorem height_guard_scale_to (F R S a b a' b' G E : PTm n)
    (ha : Γ ⊢[PRAAx] a' ≐ F*a) (hb : Γ ⊢[PRAAx] b' ≐ F*b)
    (h : Γ ⊢[PRAAx] heightGuard R S a b G E) :
    Γ ⊢[PRAAx] heightGuard R (F*S) a' b' G E := by
  refine .allI (.impI ?_)
  let s (p : PTm n) := Syn.shift p
  let Δ := lt (var 0) (length (s R)) :: Γ.map Fm.shift
  let r := entry (s R) (var 0)
  have guard : Δ ⊢[PRAAx] le (s G*rootGapDenominator (s S) r) (s E*rootGapNumerator (s S) (s a) (s b) r) :=
    h.allOpen.wk.impE Prf.hyp0
  have changed : Δ ⊢[PRAAx] rootGapNumerator (s F*s S) (s a') (s b') r ≐
      rootGapNumerator (s F*s S) (s F*s a) (s F*s b) r := by
    ipra_congr (rootGapNumerator (var 0) (var 1) (var 2) (var 3) : PTm 4)
      with [.eqRefl _, (shift_scale_eq F a a' ha).wk, (shift_scale_eq F b b' hb).wk, .eqRefl _]
      using [subst_rootGapNumerator]
  have gap := changed.eqTrans (height_gap_scale (s F) (s S) (s a) (s b) r)
  simpa only [s, r, Δ, Syn.shift, PTm.subst_mul] using scale_clearance (s F) (s S) r (s G) (s E) _ _ gap guard

/-- Literal clearance of each root is scaled by the same integer in
the numerator and denominator. The original rational bound is reused. -/
theorem height_guard_scale (F R S a b G E : PTm n) (h : Γ ⊢[PRAAx] heightGuard R S a b G E) :
    Γ ⊢[PRAAx] heightGuard R (F*S) (F*a) (F*b) G E :=
  height_guard_scale_to F R S a b (F*a) (F*b) G E (.eqRefl _) (.eqRefl _) h

private theorem real_guard_scale_to (F R J x x' S G E : PTm n)
    (hx : Γ ⊢[PRAAx] x' ≐ F*x) (h : Γ ⊢[PRAAx] realGuard R J x S G E) :
    Γ ⊢[PRAAx] realGuard R J x' (F*S) G E := by
  refine .allI (.impI ?_)
  let s (p : PTm n) := Syn.shift p
  let Δ := lt (var 0) (length (s R)) :: Γ.map Fm.shift
  let r := entry (s R) (var 0)
  have guard : Δ ⊢[PRAAx] le (s G*rootGapDenominator (s S) r) (s E*realGapNumerator (s J) (s x) (s S) r) :=
    h.allOpen.wk.impE Prf.hyp0
  have changed : Δ ⊢[PRAAx] realGapNumerator (s J) (s x') (s F*s S) r ≐
      realGapNumerator (s J) (s F*s x) (s F*s S) r := by
    ipra_congr (realGapNumerator (var 0) (var 1) (var 2) (var 3) : PTm 4)
      with [.eqRefl _, (shift_scale_eq F x x' hx).wk, .eqRefl _, .eqRefl _] using [subst_realGapNumerator]
  have gap := changed.eqTrans (real_gap_scale (s F) (s J) (s x) (s S) r)
  simpa only [s, r, Δ, Syn.shift, PTm.subst_mul] using scale_clearance (s F) (s S) r (s G) (s E) _ _ gap guard

theorem real_guard_scale (F R J x S G E : PTm n) (h : Γ ⊢[PRAAx] realGuard R J x S G E) :
    Γ ⊢[PRAAx] realGuard R J (F*x) (F*S) G E :=
  real_guard_scale_to F R J x (F*x) S G E (.eqRefl _) h

theorem refined_side_guards (F R J S L U G E : PTm n)
    (hb : Γ ⊢[PRAAx] heightGuard R S zero U G E)
    (ht : Γ ⊢[PRAAx] heightGuard R S U zero G E)
    (hl : Γ ⊢[PRAAx] realGuard R J L S G E) :
    Γ ⊢[PRAAx] heightGuard R (F*S) zero (F*U) G E ⋏
      (heightGuard R (F*S) (F*U) zero G E ⋏ realGuard R J (F*L) (F*S) G E) := by
  have e := mul_zero (Γ := Γ) F
  have b := height_guard_scale_to F R S zero U zero (F*U) G E e.eqSymm (.eqRefl _) hb
  have t := height_guard_scale_to F R S U zero (F*U) zero G E (.eqRefl _) e.eqSymm ht
  exact .andI b (.andI t (real_guard_scale F R J L S G E hl))

/-- Scale the right-side clearance while preserving its literal coordinate. -/
theorem refined_right_guard (F R J S G E : PTm n)
    (hr : Γ ⊢[PRAAx] realGuard R J (two*S) S G E) :
    Γ ⊢[PRAAx] realGuard R J (two*(F*S)) (F*S) G E :=
  real_guard_scale_to F R J (two*S) (two*(F*S)) S G E (swap_factors two F S) hr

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
  have r := refined_right_guard F R J S G E hr
  have sides := refined_side_guards F R J S L U G E hb ht hl
  exact .andI sides.andE₁ (.andI sides.andE₂.andE₁ (.andI r sides.andE₂.andE₂))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedContourGuardScaling
