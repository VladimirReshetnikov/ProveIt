import IPRADerivations.AnalyticNumberTheory.GRH.RetainedHorizontalMarkSearch
import IPRADerivations.Core.SumOrder

/-!
# Finite average implies a passing original contour mark

The sums run over the two endpoints and every intervening mark of the
original mesh. If the exact search failed, each clearance-accepted mark
would have score at least the original budget threshold plus one. A
strict upper bound on the score mass rules this out inside iPRA.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 2400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalFiniteAverage

open_ipra
open RetainedSelectedMeshSchedule (reportHeightDivisions)
open RetainedHorizontalCostSample (subst_reportHeightDivisions)
open RetainedHorizontalCostBudget (costLimit subst_costLimit)
open RetainedHorizontalCostFold (signedCostScore subst_signedCostScore)
open RetainedHorizontalPassingMark (quadratureCount valueRounding)
open RetainedHorizontalReportCharge (denominator lowerNumerator upperNumerator subst_denominator
  subst_lowerNumerator subst_upperNumerator)
open RetainedHorizontalMarkSearch (eligible findMark find_mark_accepted find_mark_of_witness subst_findMark
  clearanceBit subst_clearanceBit clearance_bit_cases clearance_bit_reflect subst_quadratureCount subst_valueRounding)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The integer on the left of the actual report budget check. -/
def reportScore (q J R a c b : PTm n) : PTm n :=
  signedCostScore J R a c b (quadratureCount R) (valueRounding R)
    (denominator q J (num 16)) (upperNumerator q J (num 16))

/-- The integer on the right of the same budget check, independent of the mark. -/
def reportLimit (q J R : PTm n) : PTm n :=
  costLimit (quadratureCount R) (valueRounding R) (lowerNumerator q J (num 16))

ipra_subst reportScore [subst_signedCostScore, subst_quadratureCount, subst_valueRounding,
  subst_denominator, subst_upperNumerator, PTm.subst_num]
ipra_subst reportLimit [subst_costLimit, subst_quadratureCount, subst_valueRounding,
  subst_lowerNumerator, PTm.subst_num]

private def scoreData (q J R a c : PTm n) : PTm n := pairT (pairT q J) (pairT R (pairT a c))

private def scoreBody : PTm 2 :=
  let x := fstT (var 1)
  let y := sndT (var 1)
  reportScore (fstT x) (sndT x) (fstT y) (fstT (sndT y)) (sndT (sndT y)) (var 0)

ipra_subst scoreData

private theorem score_body_at (q J R a c i : PTm n) :
    Γ ⊢[PRAAx] inst2 scoreBody i (scoreData q J R a c) ≐ reportScore q J R a c i := by
  simp only [scoreBody, inst2, subst_reportScore, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have x := fst_pair (Γ := Γ) (pairT q J) (pairT R (pairT a c))
  have y := snd_pair (Γ := Γ) (pairT q J) (pairT R (pairT a c))
  ipra_congr (reportScore (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
    with [x.fstE, x.sndE, y.fstE, y.sndE.fstE, y.sndE.sndE, .eqRefl i]
    using [scoreData, subst_reportScore]

def clearBody : PTm 2 := clearanceBit (fstT (var 1)) (sndT (var 1)) (var 0)

theorem clear_body_at (J R i : PTm n) :
    Γ ⊢[PRAAx] inst2 clearBody i (pairT J R) ≐ clearanceBit J R i := by
  simp only [clearBody, inst2, subst_clearanceBit, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_congr (clearanceBit (var 0) (var 1) (var 2) : PTm 3)
    with [fst_pair J R, snd_pair J R, .eqRefl i] using [subst_clearanceBit]

private def weightBody : PTm 2 :=
  fstT (var 1)*clearanceBit (fstT (sndT (var 1))) (sndT (sndT (var 1))) (var 0)

private theorem weight_body_at (J R i K : PTm n) :
    Γ ⊢[PRAAx] inst2 weightBody i (pairT K (pairT J R)) ≐ K*clearanceBit J R i := by
  simp only [weightBody, inst2, PTm.subst_mul, subst_clearanceBit, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have tail := snd_pair (Γ := Γ) K (pairT J R)
  apply congrMul (fst_pair _ _)
  ipra_congr (clearanceBit (var 0) (var 1) (var 2) : PTm 3)
    with [tail.fstE, tail.sndE, .eqRefl i] using [subst_clearanceBit]

/-- Sum the actual paired cost scores over every mark of the prescribed mesh. -/
def scoreMass (q J R a c : PTm n) : PTm n :=
  ap2 (sumF scoreBody) (succ (reportHeightDivisions R)) (scoreData q J R a c)

/-- Count all marks with both original signed height clearances. -/
def clearanceCount (J R : PTm n) : PTm n :=
  ap2 (sumF clearBody) (succ (reportHeightDivisions R)) (pairT J R)

private theorem weight_mass (J R K : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF weightBody) (succ (reportHeightDivisions R)) (pairT K (pairT J R)) ≐
      K*clearanceCount J R := by
  apply sum_scale_bounded weightBody clearBody
  refine .allI (.impI ?_)
  let sh (t : PTm n) := Syn.shift t
  let Δ := lt (var 0) (Syn.shift (succ (reportHeightDivisions R))) :: Γ.map Fm.shift
  have h := (weight_body_at (Γ := Δ) (sh J) (sh R) (var 0) (sh K)).eqTrans
    (congrMul (.eqRefl (sh K)) (clear_body_at (sh J) (sh R) (var 0)).eqSymm)
  simpa only [Δ, sh, Syn.shift, subst_pairT] using h

private theorem score_at_failure (q J R a c i : PTm n)
    (hi : Γ ⊢[PRAAx] le i (reportHeightDivisions R))
    (fail : Γ ⊢[PRAAx] lt (reportHeightDivisions R) (findMark q J R a c)) :
    Γ ⊢[PRAAx] le (succ (reportLimit q J R)*clearanceBit J R i) (reportScore q J R a c i) := by
  let K := succ (reportLimit q J R)
  let A := clearanceBit J R i
  let C := reportScore q J R a c i
  refine .orE (clearance_bit_cases J R i) ?_ ?_
  · exact le_congr ((congrMul (.eqRefl K) Prf.hyp0).eqTrans (mul_zero _)).eqSymm (.eqRefl C) (zero_le C)
  · let Δ := (A ≐ one) :: Γ
    have ok := (clearance_bit_reflect (Γ := Γ) J R i).wk.iffMp (Prf.hyp0 : Δ ⊢[PRAAx] A ≐ one)
    have expensive : Δ ⊢[PRAAx] lt (reportLimit q J R) C := by
      refine .orE (lt_or_le (reportLimit q J R) C) Prf.hyp0 ?_
      have all : le C (reportLimit q J R) :: Δ ⊢[PRAAx] eligible q J R a c i :=
        .andI ok.wk.andE₁ (.andI ok.wk.andE₂ Prf.hyp0)
      have found := (find_mark_of_witness q J R a c i hi.wk.wk all).andE₂.andE₁
      exact le_lt_absurd _ found fail.wk.wk
    exact le_congr ((congrMul (.eqRefl K) (Prf.hyp0 : Δ ⊢[PRAAx] A ≐ one)).eqTrans (Common.mul_one_right _)).eqSymm
      (.eqRefl C) expensive

/-- If the total score is below the strict rejection threshold times the
number of clearance-accepted marks, the original search succeeds. -/
theorem find_mark_of_finite_average (q J R a c : PTm n)
    (mean : Γ ⊢[PRAAx] lt (scoreMass q J R a c) (succ (reportLimit q J R)*clearanceCount J R)) :
    let b := findMark q J R a c
    Γ ⊢[PRAAx] le b (reportHeightDivisions R) ⋏ eligible q J R a c b := by
  intro b
  let M := reportHeightDivisions R
  let K := succ (reportLimit q J R)
  have bound : Γ ⊢[PRAAx] le b M := by
    refine .orE (lt_or_le M b) ?_ Prf.hyp0
    let Δ := lt M b :: Γ
    have pointwise := sum_le_params (Γ := Δ) weightBody scoreBody (pairT K (pairT J R)) (scoreData q J R a c)
      (succ M) (.allI (.impI ?_))
    · have mass := le_congr (weight_mass (Γ := Δ) J R K) (.eqRefl _) pointwise
      exact le_lt_absurd _ mass mean.wk
    · let sh (t : PTm n) := Syn.shift t
      let i : PTm (n+1) := var 0
      let Θ := lt i (Syn.shift (succ M)) :: Δ.map Fm.shift
      have shiftBound : Θ ⊢[PRAAx] lt i (succ (reportHeightDivisions (sh R))) := by
        have clock : Syn.shift (succ M) = succ (reportHeightDivisions (sh R)) := by
          simp only [M, sh, Syn.shift, subst_reportHeightDivisions, ConciseIPRA.PTm.subst_succ]
        rw [← clock]
        exact Prf.hyp0
      have fail : Θ ⊢[PRAAx] lt (reportHeightDivisions (sh R)) (findMark (sh q) (sh J) (sh R) (sh a) (sh c)) := by
        simpa only [Θ, M, b, sh, Fm.shift, Syn.shift, subst_lt, subst_findMark, subst_reportHeightDivisions] using
          (Prf.hyp0 : Δ ⊢[PRAAx] lt M b).shift.wk
      have cost := score_at_failure (sh q) (sh J) (sh R) (sh a) (sh c) i (Order.le_of_lt_succ shiftBound) fail
      have lower := le_congr
        (weight_body_at (sh J) (sh R) i (succ (reportLimit (sh q) (sh J) (sh R)))).eqSymm
        (score_body_at (sh q) (sh J) (sh R) (sh a) (sh c) i).eqSymm cost
      simpa only [Θ, sh, i, K, Syn.shift, subst_pairT, subst_reportLimit, ConciseIPRA.PTm.subst_succ,
        subst_scoreData] using lower
  exact .andI bound (find_mark_accepted q J R a c bound)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalFiniteAverage
