import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalMarkSearch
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
open RetainedSelectedMeshSchedule (reportHeightDivisions safetyDenominator)
open RetainedHorizontalCostBudget (subst_costScore)
open RetainedHorizontalCostSample (subst_reportHeightDivisions subst_safetyDenominator)
open RetainedHorizontalCostBudget (costScore costLimit subst_costLimit)
open RetainedHorizontalCostFold (signedCostScore subst_signedCostScore diskCount sideTotal subst_sideTotal)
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

/-- Sum of the two literal disk-masked pole totals at one height. -/
def markedPoleTotal (J R a c b : PTm n) : PTm n :=
  let Q := quadratureCount R
  let W := valueRounding R
  sideTotal J R a b Q W true + sideTotal J R c b Q W false

ipra_subst markedPoleTotal [subst_sideTotal, subst_quadratureCount, subst_valueRounding]

private def poleData (J R a c : PTm n) : PTm n := pairT (pairT J R) (pairT a c)

ipra_subst poleData

private def poleBody : PTm 2 :=
  let x := fstT (var 1)
  let y := sndT (var 1)
  markedPoleTotal (fstT x) (sndT x) (fstT y) (sndT y) (var 0)

theorem pole_body_at (J R a c i : PTm n) :
    Γ ⊢[PRAAx] inst2 poleBody i (poleData J R a c) ≐ markedPoleTotal J R a c i := by
  simp only [poleBody, inst2, subst_markedPoleTotal, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have x := fst_pair (Γ := Γ) (pairT J R) (pairT a c)
  have y := snd_pair (Γ := Γ) (pairT J R) (pairT a c)
  ipra_congr (markedPoleTotal (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [x.fstE, x.sndE, y.fstE, y.sndE, .eqRefl i] using [poleData, subst_markedPoleTotal]

/-- Total of the original rounded disk-masked samples over all heights. -/
def poleMass (J R a c : PTm n) : PTm n :=
  ap2 (sumF poleBody) (succ (reportHeightDivisions R)) (poleData J R a c)

/-- The part of the report score independent of the height mark. -/
def fixedScore (q J R a c : PTm n) : PTm n :=
  costScore (quadratureCount R) (valueRounding R) (safetyDenominator R)
    (denominator q J (num 16)) (upperNumerator q J (num 16))
    (diskCount J R a true+diskCount J R c false) zero

ipra_subst fixedScore [subst_costScore, subst_safetyDenominator, subst_denominator, subst_upperNumerator,
  RetainedHorizontalCostFold.subst_diskCount, subst_quadratureCount, subst_valueRounding, PTm.subst_num]

def poleWeight (q J : PTm n) : PTm n := num 28*denominator q J (num 16)

ipra_subst poleWeight [subst_denominator, PTm.subst_num]

private theorem report_score_split (q J R a c i : PTm n) :
    Γ ⊢[PRAAx] reportScore q J R a c i ≐ fixedScore q J R a c+poleWeight q J*markedPoleTotal J R a c i := by
  unfold reportScore signedCostScore fixedScore costScore poleWeight markedPoleTotal
  ipra_ring

private def weightedPoleBody : PTm 2 := fstT (var 1)*PairedSum.sndB poleBody

private theorem weighted_pole_at (J R a c i K : PTm n) :
    Γ ⊢[PRAAx] inst2 weightedPoleBody i (pairT K (poleData J R a c)) ≐
      K*inst2 poleBody i (poleData J R a c) := by
  have expose : inst2 weightedPoleBody i (pairT K (poleData J R a c)) =
      fstT (pairT K (poleData J R a c))*inst2 (PairedSum.sndB poleBody) i (pairT K (poleData J R a c)) := by
    simp only [weightedPoleBody, inst2, PTm.subst_mul, subst_fstT, Syn.subst_var, Matrix.cons_val_one, Matrix.cons_val_zero]
  rw [expose, PairedSum.inst2_sndB]
  exact congrMul (fst_pair _ _) (congrInst2 poleBody (.eqRefl _) (snd_pair _ _))

/-- Split the literal score mass into the constant charge and the
single variable term whose bound comes from the two-dimensional grid. -/
theorem score_mass_split (q J R a c : PTm n) :
    Γ ⊢[PRAAx] scoreMass q J R a c ≐ succ (reportHeightDivisions R)*fixedScore q J R a c +
      poleWeight q J*poleMass J R a c := by
  let N := succ (reportHeightDivisions R)
  let F := fixedScore q J R a c
  let K := poleWeight q J
  let L := poleData J R a c
  let Y := pairT K L
  let sh (t : PTm n) := Syn.shift t
  let i : PTm (n+1) := var 0
  let Δ := lt i (sh N) :: Γ.map Fm.shift
  have scale : Γ ⊢[PRAAx] ap2 (sumF weightedPoleBody) N Y ≐ K*poleMass J R a c := by
    refine sum_scale_bounded weightedPoleBody poleBody N K L Y (.allI (.impI ?_))
    have body := weighted_pole_at (Γ := Δ) (sh J) (sh R) (sh a) (sh c) i (sh K)
    simpa only [Δ, i, L, Y, sh, Syn.shift, subst_poleData, subst_pairT] using body
  have split : Γ ⊢[PRAAx] scoreMass q J R a c ≐
      ap2 (sumF (PairedSum.mixB (var 1) weightedPoleBody)) N (pairT F Y) := by
    refine sum_congr_bounded scoreBody _ (scoreData q J R a c) (pairT F Y) N (.allI (.impI ?_))
    have score := score_body_at (Γ := Δ) (sh q) (sh J) (sh R) (sh a) (sh c) i
    have fixed : sh F = fixedScore (sh q) (sh J) (sh R) (sh a) (sh c) := by
      simp only [F, sh, Syn.shift, subst_fixedScore]
    have packed : sh Y = pairT (sh K) (poleData (sh J) (sh R) (sh a) (sh c)) := by
      simp only [Y, L, sh, Syn.shift, subst_pairT, subst_poleData]
    have weight := (weighted_pole_at (Γ := Δ) (sh J) (sh R) (sh a) (sh c) i (sh K)).eqTrans
      (congrMul (.eqRefl (sh K)) (pole_body_at (sh J) (sh R) (sh a) (sh c) i))
    have pair := (PairedSum.mix_at (Γ := Δ) (var 1) weightedPoleBody i (sh F) (sh Y)).eqTrans
      (congrAdd (.eqRefl (sh F)) (by rw [packed]; exact weight))
    have paid := report_score_split (Γ := Δ) (sh q) (sh J) (sh R) (sh a) (sh c) i
    have unit : sh K = poleWeight (sh q) (sh J) := by simp only [K, sh, Syn.shift, subst_poleWeight]
    rw [← fixed, ← unit] at paid
    have result := score.eqTrans (paid.eqTrans pair.eqSymm)
    simpa only [Δ, i, sh, Syn.shift, subst_scoreData, subst_pairT] using result
  exact split.eqTrans ((PairedSum.sum_mix (var 1) weightedPoleBody N F Y).eqTrans
    (congrAdd (sum_const_param N F) scale))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalFiniteAverage
