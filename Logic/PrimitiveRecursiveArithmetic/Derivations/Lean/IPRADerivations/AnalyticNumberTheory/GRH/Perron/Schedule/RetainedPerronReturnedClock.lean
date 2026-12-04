import IPRADerivations.AnalyticNumberTheory.GRH.Perron.Schedule.RetainedPerronMixedGeometry
import IPRADerivations.AnalyticNumberTheory.GRH.Perron.Schedule.RetainedPerronMixedPayments
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Right.RetainedRightContourValueTransfer

/-! Choose an original Euler stage that also pays the returned-root window. -/

set_option autoImplicit false
set_option maxHeartbeats 420000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPerronReturnedClock

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexQuarticDyadicTail (dyadic)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRootSchedule (binaryLength binary_length_correct binary_length_minimal)
open QuarticTaylorBudgets (strictBinaryLength)
open RationalClosure (succ_le_two_pow)
open RetainedPerronMixedPayments (closingHeight heightScale coefficientCap observationFloor)
open RetainedPerronMixedGeometry (closing_geometry_guards)
open RetainedPrimePowerEulerName (shell)
open RetainedRightContourValueTransfer (valueClock weightNumerator)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem length_of_bound {a i : PTm n} (bound : Γ ⊢[PRAAx] le a (unit i)) :
    Γ ⊢[PRAAx] le (binaryLength a) i :=
  (lt_or_le i (binaryLength a)).orE
    (.botE _ (.impE (binary_length_minimal a i Prf.hyp0) bound.wk)) Prf.hyp0

private theorem coefficient_at_double (u : PTm n) :
    Γ ⊢[PRAAx] le (coefficientCap (two*u)) (unit (u+num 11)) := by
  let s := two*u
  let X := dyadic (shell s)
  have length : Γ ⊢[PRAAx] le (binaryLength X) (two*shell s) := length_of_bound (le_refl X)
  have linear : Γ ⊢[PRAAx] le (num 65*(two*shell s)) (num 2048*succ u) :=
    le_of_eq_add (d := num 1788*u+num 1398) (by dsimp only [s,shell]; ipra_ring)
  have pow : Γ ⊢[PRAAx] unit (u+num 11) ≐ num 2048*unit u :=
    (pw_add_numeral 2 11 u).eqTrans (mul_comm _ _)
  exact le_trans (mul_le_mul_left (num 65) length)
    (le_trans linear (le_congr (.eqRefl _) pow.eqSymm
      (mul_le_mul_left (num 2048) (succ_le_two_pow u))))

private def windowScale (b y h v : PTm n) : PTm n :=
  two*heightScale b v*weightNumerator y h

private theorem value_clock_at_double (b y h v u H K : PTm n)
    (hH : Γ ⊢[PRAAx] le H (K*closingHeight b (two*u) v))
    (hu : Γ ⊢[PRAAx] le (v+binaryLength (K*windowScale b y h v+two)+num 13) u) :
    Γ ⊢[PRAAx] le (succ (succ (valueClock v y h H))) (two*u) := by
  let F := K*windowScale b y h v
  let B := binaryLength (F+two)
  let T := two*H*weightNumerator y h
  let C := unit (u+num 11)
  have t₀ : Γ ⊢[PRAAx] le T (F*coefficientCap (two*u)) :=
    le_congr (by dsimp only [T]; ipra_ring)
      (by dsimp only [F,windowScale,closingHeight]; ipra_ring)
      (mul_le_mul_right (two*weightNumerator y h) hH)
  have t : Γ ⊢[PRAAx] le T (F*C) :=
    le_trans t₀ (mul_le_mul_left F (coefficient_at_double u))
  have mon : Γ ⊢[PRAAx] le (monus T one) T :=
    Order.monus_le_of_le_add (le_add_left T one)
  have c : Γ ⊢[PRAAx] le two (two*C) :=
    le_congr (Common.mul_one_right two) (.eqRefl _) (mul_le_mul_left two (unit_positive _))
  have wider : Γ ⊢[PRAAx] le (two+monus T one) ((F+two)*C) :=
    le_congr (.eqRefl _) (by ipra_ring) (Common.add_le_add c (le_trans mon t))
  have value : Γ ⊢[PRAAx] le ((F+two)*C) (unit (B+(u+num 11))) :=
    le_congr (.eqRefl _) (pw_add two B (u+num 11)).eqSymm
      (mul_le_mul_right C (binary_length_correct (F+two)).andE₁)
  have len : Γ ⊢[PRAAx] le (strictBinaryLength T) (B+(u+num 11)) :=
    length_of_bound (le_trans wider value)
  have up : Γ ⊢[PRAAx] le (succ (succ (valueClock v y h H))) (v+B+num 13+u) :=
    le_congr (.eqRefl _) (by ipra_ring)
      (Order.succ_le_succ (Order.succ_le_succ (add_le_add_left v len)))
  exact le_trans up (le_congr (.eqRefl _) (by ipra_ring) (add_le_add_right u hu))

/-- A doubled index leaves enough logarithmic reserve for the weighted
returned-root window while the physical height grows with the cutoff. -/
def returnedObservation (b y h v : PTm n) : PTm n :=
  two*(observationFloor b y h v+(v+binaryLength (windowScale b y h v+two)+num 13))

theorem returned_observation_paid (b y h v : PTm n) :
    let s := returnedObservation b y h v
    let H := closingHeight b s v
    Γ ⊢[PRAAx] le (observationFloor b y h v) s ⋏ le (succ (succ (valueClock v y h H))) s := by
  let A := observationFloor b y h v
  let F := windowScale b y h v
  let u := A+(v+binaryLength (F+two)+num 13)
  let H := closingHeight b (two*u) v
  have a : Γ ⊢[PRAAx] le A (two*u) := le_trans (le_add_right A _)
    (le_congr (one_mul u) (.eqRefl _) (mul_le_mul_right u Common.one_le_two))
  have length : Γ ⊢[PRAAx] binaryLength (F+two) ≐ binaryLength (one*F+two) := by
    ipra_congr (binaryLength (var 0) : PTm 1) with [congrAdd (one_mul F).eqSymm (.eqRefl two)]
      using [GaussianRootSchedule.subst_binaryLength]
  have bound : Γ ⊢[PRAAx] le (v+binaryLength (one*F+two)+num 13) u :=
    le_congr (congrAdd (congrAdd (.eqRefl v) length) (.eqRefl (num 13))) (.eqRefl _)
      (le_add_left (v+binaryLength (F+two)+num 13) A)
  have clock : Γ ⊢[PRAAx] le (succ (succ (valueClock v y h H))) (two*u) :=
    value_clock_at_double b y h v u H one (le_congr (.eqRefl _) (one_mul H).eqSymm (le_refl H))
      bound
  exact .andI a clock

/-- Pay the returned-root clock on the full unit band above the selected
closing width, on the same original Euler stage used by the marked cutoffs. -/
def returnedMarkedObservation (b y h v : PTm n) : PTm n :=
  two*(observationFloor b y h v+(v+binaryLength (two*windowScale b y h v+two)+num 13))

theorem returned_marked_observation_paid (b y h v : PTm n) :
    let s := returnedMarkedObservation b y h v
    let H := succ (closingHeight b s v)
    Γ ⊢[PRAAx] le (observationFloor b y h v) s ⋏ le (succ (succ (valueClock v y h H))) s := by
  let A := observationFloor b y h v
  let R := v+binaryLength (two*windowScale b y h v+two)+num 13
  let u := A+R
  let M := closingHeight b (two*u) v
  have a : Γ ⊢[PRAAx] le A (two*u) := le_trans (le_add_right A R)
    (le_congr (one_mul u) (.eqRefl _) (mul_le_mul_right u Common.one_le_two))
  have m := le_trans Common.one_le_two (closing_geometry_guards (Γ := Γ) b (two*u) v).andE₁
  have hH : Γ ⊢[PRAAx] le (succ M) (two*M) :=
    le_congr (by ipra_ring) (by ipra_ring) (add_le_add_right M m)
  exact .andI a (value_clock_at_double b y h v u (succ M) two hH (le_add_left R A))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPerronReturnedClock
