import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.ComplexQuarticCauchyName
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.ComplexQuarticRectangle

/-!
# From a finite center margin to the scheduled quartic samples

The finite rectangle estimate transports a chosen dyadic center sample
at stage `t` to the desired point at that same stage. The original tail
and refinement estimate then transports the point sample at stage `t`
to every later compiled observation. The final integer test charges both
errors against the supplied finite center margin.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ComplexQuarticNameMargin

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_radius_mono distance_radius_mono_same)
open GaussianRationalLowerBounds (lower)
open ComplexQuarticCauchyName (clock data errorConstant nameF precision sample_at source stageValue stage_later)
open ComplexQuarticOrdinate (ordinateGap coefficient_ordinate_gap lower_across_margin)
open ComplexQuarticRectangle (rectangleNumerator rectangleDenominator prefix_rectangle_error)

variable {k : Nat} {Γ : List (Fm PTm k)}

/-- The evaluator's literal cutoff at one dyadic stage. -/
def cutoff (t m : PTm k) : PTm k := qchP m*unit (two*t)

/-- Sum of the rectangle error and the original scheduled tail error, over `marginDenominator`. -/
def marginNumerator (t m b U A den R : PTm k) : PTm k :=
  let P := precision t
  rectangleNumerator (cutoff t m) P P P b U A den*unit t+errorConstant m R*rectangleDenominator P P P b den

/-- Joint denominator of the finite rectangle and the tail estimates. -/
def marginDenominator (t b den : PTm k) : PTm k :=
  let P := precision t
  rectangleDenominator P P P b den*unit t

/-- Numerical conditions for transfer from the aligned finite center at stage `t`.
They include the target source guards and one integer test charging both errors. -/
def guards (t m a b r U tpos tneg spos sneg den R A D : PTm k) : Fm PTm k :=
  source m (a+r) b spos sneg den R ⋏ (le one D ⋏ (le r U ⋏ (le (ordinateGap tpos tneg spos sneg) A ⋏
    (le (Foundations.GapDecision.zabs (⟨tpos,tneg⟩ : ZT k)) (R*den) ⋏ (le (cutoff t m*A) den ⋏
      (le R (cutoff t m) ⋏ (le (marginNumerator t m b U A den R*D) (marginDenominator t b den) ⋏
        lower (stageValue t m a b tpos tneg den) two D)))))))

private theorem stage_read (t s m a b tpos tneg den R : PTm k)
    (ht : Γ ⊢[PRAAx] le t (clock s m R)) :
    Γ ⊢[PRAAx] stageValue (t+monus (clock s m R) t) m a b tpos tneg den ≐
      ap2 nameF s (data m a b tpos tneg den R) := by
  have eq := (eq_add_of_le ht).eqSymm
  have point : Γ ⊢[PRAAx] stageValue (t+monus (clock s m R) t) m a b tpos tneg den ≐
      stageValue (clock s m R) m a b tpos tneg den := by
    ipra_congr (stageValue (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) : PTm 7)
      with [eq,.eqRefl _,.eqRefl _,.eqRefl _,.eqRefl _,.eqRefl _,.eqRefl _]
  exact point.eqTrans (sample_at s m a b tpos tneg den R).eqSymm

/-- The actual observation retains a margin `1/D` whenever its clock is at least the finite center stage. -/
theorem scheduled_rectangle_margin (t s m a b r U tpos tneg spos sneg den R A D : PTm k)
    (h : Γ ⊢[PRAAx] guards t m a b r U tpos tneg spos sneg den R A D)
    (ht : Γ ⊢[PRAAx] le t (clock s m R)) :
    Γ ⊢[PRAAx] lower (ap2 nameF s (data m (a+r) b spos sneg den R)) one D := by
  let P := precision t
  let N := cutoff t m
  let E := rectangleDenominator P P P b den
  have hs := h.andE₁
  have hb := hs.andE₂.andE₁
  have hd := hs.andE₂.andE₂.andE₂.andE₁
  have hD := h.andE₂.andE₁
  have hr := h.andE₂.andE₂.andE₁
  have hgap := h.andE₂.andE₂.andE₂.andE₁
  have hcR := h.andE₂.andE₂.andE₂.andE₂.andE₁
  have hcut := h.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
  have hR := h.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
  have hpay := h.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
  have hcenter := h.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂
  have rect := prefix_rectangle_error N P P P m a b r U tpos tneg den spos sneg den R A den
    hs.andE₁ hb hd hd hr hcut (ComplexPhaseVariation.coefficient_bound _ _ _ _ hd hcR)
    (distance_radius_mono_same hd hgap (coefficient_ordinate_gap _ _ _ _ _ hd))
  have tail := stage_later t (monus (clock s m R) t) m (a+r) b spos sneg den R hs.andE₁ hb hs.andE₂.andE₂.andE₁ hd
    (ComplexPhaseVariation.coefficient_bound _ _ _ _ hd hs.andE₂.andE₂.andE₂.andE₂) hR
  have late := distance_symmetric _ _ _ _ (unit_positive t)
    (distance_congr (stage_read t s m (a+r) b spos sneg den R ht) (.eqRefl _) (.eqRefl _) (.eqRefl _) tail)
  have pu := unit_positive (Γ := Γ) P
  have hE : Γ ⊢[PRAAx] le one E :=
    positive_product _ _ (positive_product _ _ (positive_product _ _ hd pu) pu) (positive_product _ _ hb pu)
  have hT : Γ ⊢[PRAAx] le one (marginDenominator t b den) := positive_product _ _ hE (unit_positive t)
  have joined := GaussianReconstructionRoots.distance_triangle _ _ _ _ _ _ _ hE (unit_positive t) rect late
  have close := distance_radius_mono _ _ (marginNumerator t m b U A den R) (marginDenominator t b den) one D hT hD
    (le_congr (.eqRefl _) (one_mul _).eqSymm hpay) joined
  exact lower_across_margin _ _ D hD hcenter close

/-- Every requested precision beyond the finite center stage has the same lower margin. -/
theorem later_rectangle_margin (t s m a b r U tpos tneg spos sneg den R A D : PTm k)
    (h : Γ ⊢[PRAAx] guards t m a b r U tpos tneg spos sneg den R A D)
    (ht : Γ ⊢[PRAAx] le t s) :
    Γ ⊢[PRAAx] lower (ap2 nameF s (data m (a+r) b spos sneg den R)) one D :=
  scheduled_rectangle_margin t s m a b r U tpos tneg spos sneg den R A D h
    (le_trans ht (le_add_right _ _))

/-- The original compiled observation receives the rectangle and tail margin in a closed iPRA theorem. -/
theorem later_rectangle_margin_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 15
    (guards (var 0) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8) (var 9) (var 10)
        (var 11) (var 12) (var 13) (var 14) ⟶ le (var 0) (var 1) ⟶
      lower (ap2 nameF (var 1) (data (var 2) (var 3+var 5) (var 4) (var 9) (var 10) (var 11) (var 12))) one (var 14)) :=
  closeUniv 15 (.impI (.impI (later_rectangle_margin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Prf.hyp1 Prf.hyp0)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ComplexQuarticNameMargin
