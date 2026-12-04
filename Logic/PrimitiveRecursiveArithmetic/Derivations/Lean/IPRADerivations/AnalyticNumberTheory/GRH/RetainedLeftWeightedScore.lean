import IPRADerivations.AnalyticNumberTheory.GRH.RetainedLeftMaskedBinArea
import IPRADerivations.AnalyticNumberTheory.GRH.RetainedLeftBinWeights
import IPRADerivations.AnalyticNumberTheory.GRH.RetainedLeftMarkAggregate

/-!
# Weighted signed-bin score on the original left mesh

The common natural weight denominator is shared by both signs. A bin
charge and its disk mask are supplied for each occurrence of the
absolute bin index. The cleared score includes the background term, the
quadrature allowance, and the actual rounded pole samples.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1400000
set_option maxRecDepth 2400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLeftWeightedScore

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open RetainedSelectedMeshSchedule (reportHeightDivisions reportLeftDivisions safetyDenominator)
open RetainedHorizontalForbiddenHeight (subst_reportHeightDivisions)
open RetainedLeftClearanceCount (subst_reportLeftDivisions)
open RetainedHorizontalPassingMark (valueRounding)
open RetainedHorizontalCostBoxCount (subst_valueRounding)
open RetainedLeftBinWeights (weightNumerator subst_weightNumerator)
open RetainedLeftMaskedBinArea
  (markedPoleBody markedData subst_markedData maskedPoleMass masked_report_pole_mass_le)
open RetainedLeftMarkAggregate (scoreMass findMark find_mark_of_score_mass)
open RetainedVerticalContourClearance (realGuard)
open RetainedRectangleRootSelection (leftNumerator meshDenominator)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- For a positive common charge denominator, every live bin has an
adequate charge numerator and at most forty-five charges of selected roots. -/
def binCaps (mask charge : PTm 2) (J R C u p : PTm n) : Fm PTm n :=
  let q := inst2 charge (var 0) (Syn.shift u)
  .all (lt (var 0) (succ (Syn.shift J)) ⟶
    (le (Syn.shift C) q ⋏ le
      (Syn.shift C*ap2 (sumF mask) (length (Syn.shift R)) (entry (Syn.shift p) (var 0)))
      (num 45*q)))

private def binScore (mask charge : PTm 2) (J H R N C u p a j : PTm n) (top : Bool) : PTm n :=
  let Q := reportHeightDivisions R
  let W := valueRounding R
  let E := inst2 charge j u
  weightNumerator J H j*
    ((num 850*E+num 3*C)*Q*W+C*inst2 (markedPoleBody mask top) a (markedData J j R N (entry p j)))

ipra_subst binScore [subst_reportHeightDivisions, subst_valueRounding, subst_weightNumerator,
  subst_markedData, subst_entry, subst_inst2, PTm.subst_num]

private def matrixData (J H R N C u p : PTm n) : PTm n :=
  pairT (pairT (pairT J H) (pairT R N)) (pairT (pairT C u) p)

ipra_subst matrixData

private def scoreMatrix (mask charge : PTm 2) (top : Bool) : PTm 3 :=
  let x := fstT (var 2)
  let y := sndT (var 2)
  let jh := fstT x
  let rn := sndT x
  let cu := fstT y
  binScore mask charge (fstT jh) (sndT jh) (fstT rn) (sndT rn) (fstT cu) (sndT cu) (sndT y)
    (var 0) (var 1) top

private theorem score_cell_at (mask charge : PTm 2) (J H R N C u p a j : PTm n) (top : Bool) :
    Γ ⊢[PRAAx] inst3 (scoreMatrix mask charge top) a j (matrixData J H R N C u p) ≐
      binScore mask charge J H R N C u p a j top := by
  simp only [scoreMatrix, inst3, subst_binScore, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  have x := fst_pair (Γ := Γ) (pairT (pairT J H) (pairT R N)) (pairT (pairT C u) p)
  have y := snd_pair (Γ := Γ) (pairT (pairT J H) (pairT R N)) (pairT (pairT C u) p)
  ipra_congr (binScore mask charge (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8) top : PTm 9)
    with [x.fstE.fstE, x.fstE.sndE, x.sndE.fstE, x.sndE.sndE, y.fstE.fstE, y.fstE.sndE, y.sndE, .eqRefl a, .eqRefl j]
    using [matrixData, subst_binScore]

private def signedData (J H R N C u p : PTm n) : PTm n :=
  pairT (succ J) (matrixData J H R N C u p)

ipra_subst signedData [subst_matrixData, PTm.subst_succ]

private def weightedChargeBody (charge : PTm 2) : PTm 2 :=
  let v := fstT (var 1)
  weightNumerator (fstT v) (sndT v) (var 0)*inst2 charge (var 0) (sndT (var 1))

/-- The exact weighted charges summed over one copy of the bin indices. -/
def weightedChargeMass (charge : PTm 2) (J H u : PTm n) : PTm n :=
  ap2 (sumF (weightedChargeBody charge)) (succ J) (pairT (pairT J H) u)

private theorem weighted_charge_at (charge : PTm 2) (J H u j : PTm n) :
    Γ ⊢[PRAAx] inst2 (weightedChargeBody charge) j (pairT (pairT J H) u) ≐
      weightNumerator J H j*inst2 charge j u := by
  have x := fst_pair (Γ := Γ) (pairT J H) u
  have ex : inst2 (weightedChargeBody charge) j (pairT (pairT J H) u) =
      weightNumerator (fstT (fstT (pairT (pairT J H) u))) (sndT (fstT (pairT (pairT J H) u))) j *
      inst2 charge j (sndT (pairT (pairT J H) u)) := by
    change Syn.subst ![j, pairT (pairT J H) u] _ = _
    simp only [weightedChargeBody, PTm.subst_mul, subst_weightNumerator, subst_inst2, subst_fstT,
      subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [ex]
  refine congrMul ?_ (congrInst2 charge (.eqRefl _) (snd_pair (pairT J H) u))
  ipra_congr (weightNumerator (var 0) (var 1) (var 2) : PTm 3)
    with [x.fstE, x.sndE, .eqRefl j] using [subst_weightNumerator]

private def scaleBody (A : PTm 2) : PTm 2 :=
  fstT (var 1)*inst2 A (var 0) (sndT (var 1))

private theorem scale_at (A : PTm 2) (j K x : PTm n) :
    Γ ⊢[PRAAx] inst2 (scaleBody A) j (pairT K x) ≐ K*inst2 A j x := by
  have e : inst2 (scaleBody A) j (pairT K x) =
      fstT (pairT K x)*inst2 A j (sndT (pairT K x)) := by
    change Syn.subst ![j, pairT K x] _ = _
    simp only [scaleBody, PTm.subst_mul, subst_inst2, subst_fstT, subst_sndT,
      Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [e]
  exact congrMul (fst_pair K x) (congrInst2 A (.eqRefl _) (snd_pair K x))

private theorem one_column_le (mask charge : PTm 2) (J H j R y h C u p : PTm n) (top : Bool)
    (den : Γ ⊢[PRAAx] le C (inst2 charge j u))
    (picked : Γ ⊢[PRAAx] le (C*ap2 (sumF mask) (length R) (entry p j)) (num 45*inst2 charge j u)) :
    let N := reportLeftDivisions R J y h
    let S := succ N*reportHeightDivisions R*valueRounding R
    Γ ⊢[PRAAx] le (inst2 (pB (scoreMatrix mask charge top)) j (pairT (succ N) (matrixData J H R N C u p)))
      ((num 1798*S)*(weightNumerator J H j*inst2 charge j u)) := by
  intro N S
  let A := scoreMatrix mask charge top
  let P := markedPoleBody mask top
  let x := matrixData J H R N C u p
  let d := markedData J j R N (entry p j)
  let w := weightNumerator J H j
  let V := inst2 charge j u
  let Q := reportHeightDivisions R
  let W := valueRounding R
  let B := (num 850*V+num 3*C)*Q*W
  let Vp := maskedPoleMass mask J j R N (entry p j) top
  have row : Γ ⊢[PRAAx] le (ap2 (sumF (colB A)) (succ N) (pairT j x))
      (w*(succ N*B+C*Vp)) := by
    refine le_congr (one_mul _) ?_
      (sum_scaled_le_weighted_pair (colB A) (var 1) P one w (w*C) (pairT j x) B d (succ N) (.allI (.impI ?_)))
    · exact (congrAdd (congrMul (.eqRefl w) (sum_const_param _ _)) (.eqRefl _)).eqTrans (by
        change Γ ⊢[PRAAx] w*(succ N*B)+w*C*Vp ≐ w*(succ N*B+C*Vp)
        ipra_ring)
    let s (t : PTm n) := Syn.shift t
    let Δ := lt (var 0) (s (succ N)) :: Γ.map Fm.shift
    let N' := reportLeftDivisions (s R) (s J) (s y) (s h)
    let x' := matrixData (s J) (s H) (s R) N' (s C) (s u) (s p)
    let d' := markedData (s J) (s j) (s R) N' (entry (s p) (s j))
    let w' := weightNumerator (s J) (s H) (s j)
    let B' := (num 850*inst2 charge (s j) (s u)+num 3*s C)*reportHeightDivisions (s R)*valueRounding (s R)
    have eq : Δ ⊢[PRAAx] inst2 (colB A) (var 0) (pairT (s j) x') ≐
        w'*(B'+s C*inst2 P (var 0) d') := by
      rw [inst2_colB]
      exact (congrInst3 A (.eqRefl _) (fst_pair _ _) (snd_pair _ _)).eqTrans
        (score_cell_at mask charge (s J) (s H) (s R) N' (s C) (s u) (s p) (var 0) (s j) top)
    have form : Δ ⊢[PRAAx] w'*(B'+s C*inst2 P (var 0) d') ≐
        w'*B'+(w'*s C)*inst2 P (var 0) d' := by ipra_ring
    have leq := le_congr (one_mul _).eqSymm (eq.eqTrans form) (le_refl _)
    simpa only [Δ, s, A, P, x, x', d, d', B, B', w, w', N, N', Q, W, V, Syn.shift,
      subst_pairT, subst_matrixData, subst_markedData, subst_reportLeftDivisions, subst_entry, subst_inst2,
      subst_reportHeightDivisions, subst_valueRounding, subst_weightNumerator, inst2, Syn.subst_var,
      Matrix.cons_val_zero, Matrix.cons_val_one, PTm.subst_num, PTm.subst_mul, PTm.subst_add,
      Syn.subst_subst, subst_vecCons, subst_vecEmpty, Matrix.head_cons, Matrix.tail_cons,
      one, PTm.subst_succ, PTm.subst_zero] using leq
  have poles : Γ ⊢[PRAAx] le (C*Vp) (num 945*S*V) := by
    refine le_trans (mul_le_mul_left C (masked_report_pole_mass_le mask J j R y h (entry p j) top)) ?_
    exact le_congr (by dsimp only [S, N]; ipra_ring) (by ipra_ring) (mul_le_mul_left (num 21*S) picked)
  have fixed : Γ ⊢[PRAAx] le (succ N*B) (num 853*S*V) :=
    le_congr (by dsimp only [B, V, S, Q, W]; ipra_ring)
      (by dsimp only [S, Q, W, V]; ipra_ring)
      (mul_le_mul_left S (add_le_add_left (num 850*V) (mul_le_mul_left (num 3) den)))
  refine le_trans (le_congr (pB_at A j (succ N) x).eqSymm (.eqRefl _) row) ?_
  exact le_congr (.eqRefl _) (by ipra_ring) (mul_le_mul_left w (add_le_add₂ fixed poles))

/-- Each signed score mass is paid by its weighted charge mass, using the
same count and rounding at the actual mark grid. -/
theorem signed_score_mass_le (mask charge : PTm 2) (J H R y h C u p : PTm n) (top : Bool)
    (caps : Γ ⊢[PRAAx] binCaps mask charge J R C u p) :
    let N := reportLeftDivisions R J y h
    let S := succ N*reportHeightDivisions R*valueRounding R
    Γ ⊢[PRAAx] le (scoreMass (oB (scoreMatrix mask charge top)) (signedData J H R N C u p) N)
      ((num 1798*S)*weightedChargeMass charge J H u) := by
  intro N S
  let F := scoreMatrix mask charge top
  let A := weightedChargeBody charge
  let x := matrixData J H R N C u p
  let z := pairT (pairT J H) u
  let K := num 1798*S
  have factor : Γ ⊢[PRAAx] ap2 (sumF (scaleBody A)) (succ J) (pairT K z) ≐
      K*weightedChargeMass charge J H u := by
    refine sum_scale_bounded (scaleBody A) A (succ J) K z (pairT K z) (.allI (.impI ?_))
    simpa only [Syn.shift, subst_pairT] using scale_at A (var 0) (Syn.shift K) (Syn.shift z)
  refine le_congr (fubini F (succ N) (succ J) x).eqSymm factor
    (sum_le_params (pB F) (scaleBody A) (pairT (succ N) x) (pairT K z) (succ J) (.allI (.impI ?_)))
  let s (t : PTm n) := Syn.shift t
  let Δ := lt (var 0) (s (succ J)) :: Γ.map Fm.shift
  let N' := reportLeftDivisions (s R) (s J) (s y) (s h)
  let S' := succ N'*reportHeightDivisions (s R)*valueRounding (s R)
  let z' := pairT (pairT (s J) (s H)) (s u)
  have guards := caps.allOpen.wk.impE (Prf.hyp0 : Δ ⊢[PRAAx] lt (var 0) (s (succ J)))
  have bound := one_column_le mask charge (s J) (s H) (var 0) (s R) (s y) (s h) (s C) (s u) (s p)
    top guards.andE₁ guards.andE₂
  have read := (scale_at (Γ := Δ) A (var 0) (num 1798*S') z').eqTrans
    (congrMul (.eqRefl _) (weighted_charge_at charge (s J) (s H) (s u) (var 0)))
  simpa only [F, A, x, z, z', K, S, S', N, N', Δ, s, Syn.shift, subst_pairT, subst_matrixData,
    subst_reportLeftDivisions, subst_reportHeightDivisions, subst_valueRounding, PTm.subst_mul,
    PTm.subst_succ, PTm.subst_num] using le_congr (.eqRefl _) read.eqSymm bound

/-- The two signed scores share the same selected abscissa. -/
def reportScoreBody (mask charge : PTm 2) : PTm 2 :=
  PairedSum.mixB (oB (scoreMatrix mask charge true)) (oB (scoreMatrix mask charge false))

def reportScoreData (J H R N C u pTop pBot : PTm n) : PTm n :=
  pairT (signedData J H R N C u pTop) (signedData J H R N C u pBot)

def reportBudget (charge : PTm 2) (J H R u : PTm n) : PTm n :=
  let w := weightedChargeMass charge J H u
  num 2000*(reportHeightDivisions R*valueRounding R)*(w+w)

/-- Explicit object budget on the same mark as the original real guard. -/
theorem find_weighted_mark_of_bin_caps (mask charge : PTm 2) (J H R y h C u pTop pBot : PTm n)
    (topCaps : Γ ⊢[PRAAx] binCaps mask charge J R C u pTop)
    (botCaps : Γ ⊢[PRAAx] binCaps mask charge J R C u pBot) :
    let N := reportLeftDivisions R J y h
    let A := reportScoreBody mask charge
    let x := reportScoreData J H R N C u pTop pBot
    let B := reportBudget charge J H R u
    let a := findMark A x J R N B
    Γ ⊢[PRAAx] le a N ⋏ (realGuard R J (leftNumerator N (reportHeightDivisions R) a)
      (meshDenominator N (reportHeightDivisions R)) one (safetyDenominator R) ⋏ le (inst2 A a x) B) := by
  intro N A x B a
  let S := succ N*reportHeightDivisions R*valueRounding R
  let w := weightedChargeMass charge J H u
  have split : Γ ⊢[PRAAx] scoreMass A x N ≐
      scoreMass (oB (scoreMatrix mask charge true)) (signedData J H R N C u pTop) N+
      scoreMass (oB (scoreMatrix mask charge false)) (signedData J H R N C u pBot) N :=
    PairedSum.sum_mix _ _ _ _ _
  have bound : Γ ⊢[PRAAx] le (scoreMass A x N) (num 1798*S*(w+w)) :=
    le_congr split.eqSymm (by dsimp only [S, N, w]; ipra_ring)
      (add_le_add₂ (signed_score_mass_le mask charge J H R y h C u pTop true topCaps)
        (signed_score_mass_le mask charge J H R y h C u pBot false botCaps))
  have constant : Γ ⊢[PRAAx] le (num 64*num 1798) (num 63*num 2000) :=
    le_of_eq_add (d := num 10928) (by ipra_ring)
  have hScore : Γ ⊢[PRAAx] le (num 64*scoreMass A x N) (num 63*succ N*B) :=
    le_trans (mul_le_mul_left (num 64) bound)
      (le_congr (by ipra_ring) (by dsimp only [B, reportBudget, S, w]; ipra_ring)
        (mul_le_mul_right (S*(w+w)) constant))
  exact find_mark_of_score_mass A x J R y h B hScore

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLeftWeightedScore
