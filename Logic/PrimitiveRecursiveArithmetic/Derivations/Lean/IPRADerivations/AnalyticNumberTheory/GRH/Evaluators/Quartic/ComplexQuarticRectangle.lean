import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.ComplexQuarticExponent
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.ComplexQuarticOrdinate

/-!
# A finite margin across a right-grounded quartic rectangle

Both points are evaluated by the same compiled prefix. The real numerator
can increase from the center by at most `U`. The signed imaginary numerator
can change by at most `A`. The respective common denominators are `b` and
`den`. The proof adds the independent phase and root-weight errors, then
transfers the center's nonzero lower margin with an explicit integer budget.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ComplexQuarticRectangle

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexQuarticEvaluator (finiteValue)
open ComplexPhase (coefficient)
open ComplexQuarticOrdinate (phaseBudget ordinateGap prefix_ordinate_error coefficient_ordinate_gap lower_across_margin)
open ComplexQuarticExponent (exponentBudget prefix_exponent_error)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_radius_mono_same)
open GaussianRationalLowerBounds (lower)

variable {k : Nat} {Γ : List (Fm PTm k)}

/-- Common denominator of the two finite variation budgets. -/
def rectangleDenominator (K p q b B : PTm k) : PTm k := (B*unit p*unit q)*(b*unit K)

/-- Numerator for the upper-right and lower-right displacement bounds. -/
def rectangleNumerator (N K p q b U A B : PTm k) : PTm k :=
  N*(phaseBudget N p q A B*(b*unit K)+exponentBudget N K b U*(B*unit p*unit q))

private theorem rectangleDenominator_positive (K p q b B : PTm k)
    (hb : Γ ⊢[PRAAx] le one b) (hB : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] le one (rectangleDenominator K p q b B) :=
  positive_product _ _ (positive_product _ _ (positive_product _ _ hB (unit_positive p)) (unit_positive q))
    (positive_product _ _ hb (unit_positive K))

/-- Finite prefix comparison under an upper bound on the real numerator increment and rational ordinate gap. -/
theorem prefix_rectangle_error (N K p q m a b r U tpos tneg den spos sneg sden R A B : PTm k)
    (hm : Γ ⊢[PRAAx] Primes.prime (qchP m)) (hb : Γ ⊢[PRAAx] le one b)
    (hden : Γ ⊢[PRAAx] le one sden) (hB : Γ ⊢[PRAAx] le one B)
    (hr : Γ ⊢[PRAAx] le r U) (hcut : Γ ⊢[PRAAx] le (N*A) B)
    (hR : Γ ⊢[PRAAx] bounded (coefficient tpos tneg den) R one)
    (hgap : Γ ⊢[PRAAx] distanceBounded (coefficient tpos tneg den) (coefficient spos sneg sden) A B) :
    Γ ⊢[PRAAx] distanceBounded (finiteValue N K p m a b tpos tneg den)
      (finiteValue N K q m (a+r) b spos sneg sden) (rectangleNumerator N K p q b U A B)
      (rectangleDenominator K p q b B) := by
  have hv := prefix_ordinate_error N K p q m a b tpos tneg den spos sneg sden R A B hm hden hB hcut hR hgap
  have hh := prefix_exponent_error N K q m a b r spos sneg sden hm hb hden
  have spend : Γ ⊢[PRAAx] le (N*exponentBudget N K b r) (N*exponentBudget N K b U) :=
    mul_le_mul_left N (mul_le_mul_left (num 3) (mul_le_mul_right (unit K*N+b) hr))
  have hdv := positive_product _ _ (positive_product _ _ hB (unit_positive p)) (unit_positive q)
  have hdh := positive_product _ _ hb (unit_positive K)
  have both := GaussianReconstructionRoots.distance_triangle _ _ _ _ _ _ _ hdv hdh hv
    (distance_radius_mono_same hdh spend hh)
  exact distance_congr (.eqRefl _) (.eqRefl _) (by unfold rectangleNumerator; ipra_ring) (.eqRefl _) both

/-- Integer budgets on the whole rectangle transfer a center lower margin `2/D` to `1/D`
for each point in the right-grounded rectangle of real width `U/b` and vertical radius `A/den`. -/
theorem prefix_rectangle_margin (N K p q m a b r U tpos tneg spos sneg den R A D : PTm k)
    (hm : Γ ⊢[PRAAx] Primes.prime (qchP m)) (hb : Γ ⊢[PRAAx] le one b)
    (hden : Γ ⊢[PRAAx] le one den) (hD : Γ ⊢[PRAAx] le one D)
    (hr : Γ ⊢[PRAAx] le r U) (hgap : Γ ⊢[PRAAx] le (ordinateGap tpos tneg spos sneg) A)
    (hR : Γ ⊢[PRAAx] le (Foundations.GapDecision.zabs (⟨tpos,tneg⟩ : ZT k)) (R*den))
    (hcut : Γ ⊢[PRAAx] le (N*A) den)
    (hpay : Γ ⊢[PRAAx] le (rectangleNumerator N K p q b U A den*D) (rectangleDenominator K p q b den))
    (hcenter : Γ ⊢[PRAAx] lower (finiteValue N K p m a b tpos tneg den) two D) :
    Γ ⊢[PRAAx] lower (finiteValue N K q m (a+r) b spos sneg den) one D := by
  have raw := prefix_rectangle_error N K p q m a b r U tpos tneg den spos sneg den R A den hm hb hden hden hr hcut
    (ComplexPhaseVariation.coefficient_bound _ _ _ _ hden hR)
    (distance_radius_mono_same hden hgap (coefficient_ordinate_gap _ _ _ _ _ hden))
  have hP := rectangleDenominator_positive K p q b den hb hden
  exact lower_across_margin _ _ D hD hcenter (distance_radius_mono _ _ _ _ one D hP hD
    (le_congr (.eqRefl _) (one_mul _).eqSymm hpay) raw)

/-- The checked finite rectangle margin is a closed iPRA sentence. -/
theorem prefix_rectangle_margin_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 17
    (let center := finiteValue (var 0) (var 1) (var 2) (var 4) (var 5) (var 6) (var 9) (var 10) (var 13)
    let point := finiteValue (var 0) (var 1) (var 3) (var 4) (var 5+var 7) (var 6) (var 11) (var 12) (var 13)
    (Primes.prime (qchP (var 4)) ⋏ (le one (var 6) ⋏ (le one (var 13) ⋏ (le one (var 16) ⋏
      (le (var 7) (var 8) ⋏ (le (ordinateGap (var 9) (var 10) (var 11) (var 12)) (var 15) ⋏
        (le (Foundations.GapDecision.zabs (⟨var 9,var 10⟩ : ZT 17)) (var 14*var 13) ⋏
          (le (var 0*var 15) (var 13) ⋏
            (le (rectangleNumerator (var 0) (var 1) (var 2) (var 3) (var 6) (var 8) (var 15) (var 13)*var 16)
                (rectangleDenominator (var 1) (var 2) (var 3) (var 6) (var 13)) ⋏
              lower center two (var 16)))))))))) ⟶ lower point one (var 16)) := by
  refine closeUniv 17 (.impI ?_)
  exact prefix_rectangle_margin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Prf.hyp0.andE₁ Prf.hyp0.andE₂.andE₁
    Prf.hyp0.andE₂.andE₂.andE₁ Prf.hyp0.andE₂.andE₂.andE₂.andE₁ Prf.hyp0.andE₂.andE₂.andE₂.andE₂.andE₁
    Prf.hyp0.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁ Prf.hyp0.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
    Prf.hyp0.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁ Prf.hyp0.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
    Prf.hyp0.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ComplexQuarticRectangle
