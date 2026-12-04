import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Bounds.PrincipalRegularizedBandSchedule
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.ComplexQuarticDyadicTail

/-! Successive principal cutoff bands share one computed phase and
root precision. Their errors form an exact finite dyadic telescope. -/

set_option autoImplicit false
set_option maxHeartbeats 200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRegularizedCofinalTail

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BoundedFormulas (at1 at1_subst)
open LeanProofs.IPRA.Foundations.BoundedSyntax (pack projections projections_pack subst_pack)
open LeanProofs.IPRA.Foundations.FiniteQueryDemand (finiteMaximum finiteMaximum_at subst_finiteMaximum)
open GaussianCoefficientNameBounds (unit subst_unit unit_positive)
open GaussianRationalMetric (bounded distanceBounded subst_bounded)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open ComplexQuarticDyadicTail (geometricPathRows geometric_path_bound)
open PrincipalRegularizedBandSchedule
  (phaseClock subst_windowBudget subst_defectCost subst_coordinate subst_rawClock subst_regularizingFactor band_at_later)
open PrincipalRawWeightDefect (defectCost)
open PrincipalMeanFreePrefix (regularizingFactor)
open PrincipalTaylorSharedObservation (rawCorrected)
open RawCharacterWeightedPhaseAgreement (coordinate displacement)
open RawCharacterRealWeightAgreement (rawClock)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def cutoff (q d t : PTm n) : PTm n := q*unit (d*t)
def bandLength (d t : PTm n) : PTm n := pred (unit d)*unit (d*t)
def widthFactor (q d : PTm n) : PTm n := pred (unit d)*q

def cost (q R C B d : PTm n) : PTm n :=
  C*(two*(q*two)*(num 3+widthFactor q d*(num 9*R+two)))+widthFactor q d*defectCost B

ipra_subst cutoff [subst_unit]
ipra_subst bandLength [subst_unit]
ipra_subst widthFactor [subst_unit]
ipra_subst cost [subst_defectCost]
ipra_subst phaseClock [subst_windowBudget, GaussianRootSchedule.subst_binaryLength]
ipra_subst displacement [GaussianRationalNaturalScale.subst_naturalPoint, subst_coordinate]
ipra_subst rawCorrected [PrincipalTaylorCommonRowError.subst_rawHead, PrincipalTaylorPoleCorrection.subst_boundaryValue,
  ComplexQuarticVariation.subst_weightedPhase, GaussianDominantPairAlgebra.subst_radiusPoint]

theorem cutoff_monotone (q d : PTm n) {s t : PTm n} (h : Γ ⊢[PRAAx] le s t) :
    Γ ⊢[PRAAx] le (cutoff q d s) (cutoff q d t) :=
  mul_le_mul_left q (GaussianExponentialReference.unit_monotone (mul_le_mul_left d h))

private theorem next_cutoff (q d t : PTm n) :
    Γ ⊢[PRAAx] cutoff q d t+q*bandLength d t ≐ cutoff q d (succ t) := by
  let J := unit (d*t)
  let L := pred (unit d)
  have eq : Γ ⊢[PRAAx] unit d ≐ L+one :=
    (Common.pos_of_one_le (unit_positive d)).eqTrans (succ_eq_add_one L)
  have grow : Γ ⊢[PRAAx] unit (d*succ t) ≐ unit d*J :=
    (congrAp2 powF (by ipra_ring) (.eqRefl two)).eqTrans (pw_add two d (d*t))
  exact (by dsimp only [cutoff,bandLength,L,J]; ipra_ring : Γ ⊢[PRAAx]
    cutoff q d t+q*bandLength d t ≐ q*((L+one)*J)).eqTrans
      (congrMul (.eqRefl q) ((congrMul eq.eqSymm (.eqRefl J)).eqTrans grow.eqSymm))

private def bandClock (q t a b tpos tneg den B d : PTm n) : PTm n :=
  phaseClock (cutoff q d t) (q*bandLength d t) a b tpos tneg den B d t

ipra_subst bandClock [subst_phaseClock, subst_bandLength]

private def clockData (q t a b tpos tneg den B d : PTm n) : PTm n := pack ![q,t,a,b,tpos,tneg,den,B,d]

ipra_subst clockData [subst_pack]

private def clockBody : PTm 2 :=
  let f (j : Fin 9) := at1 (projections 9 j) (var 1 : PTm 2)
  bandClock (f 0) (f 1+var 0) (f 2) (f 3) (f 4) (f 5) (f 6) (f 7) (f 8)

private theorem clock_at (q t a b tpos tneg den B d j : PTm n) :
    Γ ⊢[PRAAx] inst2 clockBody j (clockData q t a b tpos tneg den B d) ≐
      bandClock q (t+j) a b tpos tneg den B d := by
  let xs : Fin 9 → PTm n := ![q,t,a,b,tpos,tneg,den,B,d]
  have f (i : Fin 9) : Γ ⊢[PRAAx] at1 (projections 9 i) (pack xs) ≐ xs i := projections_pack xs i
  simp only [clockBody, inst2, subst_bandClock, PTm.subst_add, at1_subst, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_congr (bandClock (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8) : PTm 9)
    with [f 0,congrAdd (f 1) (.eqRefl j),f 2,f 3,f 4,f 5,f 6,f 7,f 8] using [clockData,xs]

/-- The common phase clock is the largest of the actual band demands. -/
def commonPhaseClock (q t steps a b tpos tneg den B d : PTm n) : PTm n :=
  finiteMaximum clockBody steps (clockData q t a b tpos tneg den B d)

ipra_subst commonPhaseClock [subst_finiteMaximum]

private theorem band_paid (q t steps a b tpos tneg den B d j : PTm n)
    (hj : Γ ⊢[PRAAx] lt j steps) :
    Γ ⊢[PRAAx] le (bandClock q (t+j) a b tpos tneg den B d) (commonPhaseClock q t steps a b tpos tneg den B d) :=
  le_congr (clock_at q t a b tpos tneg den B d j) (.eqRefl _) (finiteMaximum_at clockBody hj)

private def sampleData (q K p a b tpos tneg den A z d : PTm n) : PTm n :=
  pack ![q,K,p,a,b,tpos,tneg,den,A,z,d]

ipra_subst sampleData [subst_pack]

private def sampleBody : PTm 2 :=
  let f (j : Fin 11) := at1 (projections 11 j) (var 1 : PTm 2)
  rawCorrected (cutoff (f 0) (f 10) (var 0)) (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (f 7) (f 8) (f 9)

private theorem sample_at (q K p a b tpos tneg den A z d t : PTm n) :
    Γ ⊢[PRAAx] inst2 sampleBody t (sampleData q K p a b tpos tneg den A z d) ≐
      rawCorrected (cutoff q d t) q K p a b tpos tneg den A z := by
  let xs : Fin 11 → PTm n := ![q,K,p,a,b,tpos,tneg,den,A,z,d]
  have f (i : Fin 11) : Γ ⊢[PRAAx] at1 (projections 11 i) (pack xs) ≐ xs i := projections_pack xs i
  simp only [sampleBody, inst2, subst_rawCorrected, subst_cutoff, at1_subst, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_congr (rawCorrected (cutoff (var 0) (var 10) (var 11)) (var 0) (var 1) (var 2) (var 3) (var 4)
    (var 5) (var 6) (var 7) (var 8) (var 9) : PTm 12)
    with [f 0,f 1,f 2,f 3,f 4,f 5,f 6,f 7,f 8,f 9,f 10,.eqRefl t] using [sampleData,xs]

private theorem shell (q t K p a b tpos tneg den R d A z C B : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hb : Γ ⊢[PRAAx] le one b) (hab : Γ ⊢[PRAAx] le b (d*a))
    (hd : Γ ⊢[PRAAx] le one den) (hR : Γ ⊢[PRAAx] bounded (ComplexPhase.coefficient tpos tneg den) R one)
    (hRs : Γ ⊢[PRAAx] le R (cutoff q d t)) (hB : Γ ⊢[PRAAx] le (num 10*B) (cutoff q d t))
    (hC : Γ ⊢[PRAAx] bounded (regularizingFactor A z) C one)
    (hs : Γ ⊢[PRAAx] bounded (coordinate a b tpos tneg den) B one)
    (hA : Γ ⊢[PRAAx] le one A) (hz : Γ ⊢[PRAAx] z ≐ displacement A a b tpos tneg den)
    (hp : Γ ⊢[PRAAx] le (bandClock q t a b tpos tneg den B d) p)
    (hK : Γ ⊢[PRAAx] le (rawClock p b) K) :
    Γ ⊢[PRAAx] distanceBounded (rawCorrected (cutoff q d (succ t)) q K p a b tpos tneg den A z)
      (rawCorrected (cutoff q d t) q K p a b tpos tneg den A z) (cost q R C B d) (unit t) := by
  let J := unit (d*t)
  let H := cutoff q d t
  let L := bandLength d t
  let S := widthFactor q d
  have ht : Γ ⊢[PRAAx] le J H := le_congr (one_mul J) (.eqRefl _) (mul_le_mul_right J hq)
  have hL : Γ ⊢[PRAAx] le (q*L) (S*J) :=
    le_congr (.eqRefl _) (by dsimp only [S,J,L,bandLength,widthFactor]; ipra_ring) (le_refl _)
  have h := band_at_later q H L K p a b tpos tneg den R d t S A z C B hq hb hab hd hR hRs ht hL hC hB hs hA hz hp hK
  have cut : Γ ⊢[PRAAx] rawCorrected (H+q*L) q K p a b tpos tneg den A z ≐
      rawCorrected (cutoff q d (succ t)) q K p a b tpos tneg den A z := by
    ipra_congr (rawCorrected (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7)
      (var 8) (var 9) (var 10) : PTm 11) with [next_cutoff q d t, .eqRefl _, .eqRefl _, .eqRefl _,
        .eqRefl _, .eqRefl _, .eqRefl _, .eqRefl _, .eqRefl _, .eqRefl _, .eqRefl _]
  exact distance_congr cut (.eqRefl _) (.eqRefl _) (.eqRefl _) h

/-- The geometric endpoints of the original corrected principal fold
have a finite geometric error at any later common phase and root clock. -/
theorem cofinal_at_later (q t steps K p a b tpos tneg den R d A z C B : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hb : Γ ⊢[PRAAx] le one b) (hab : Γ ⊢[PRAAx] le b (d*a))
    (hd : Γ ⊢[PRAAx] le one den) (hR : Γ ⊢[PRAAx] bounded (ComplexPhase.coefficient tpos tneg den) R one)
    (hRs : Γ ⊢[PRAAx] le R (cutoff q d t)) (hB : Γ ⊢[PRAAx] le (num 10*B) (cutoff q d t))
    (hC : Γ ⊢[PRAAx] bounded (regularizingFactor A z) C one)
    (hs : Γ ⊢[PRAAx] bounded (coordinate a b tpos tneg den) B one)
    (hA : Γ ⊢[PRAAx] le one A) (hz : Γ ⊢[PRAAx] z ≐ displacement A a b tpos tneg den)
    (hp : Γ ⊢[PRAAx] le (commonPhaseClock q t steps a b tpos tneg den B d) p)
    (hK : Γ ⊢[PRAAx] le (rawClock p b) K) :
    Γ ⊢[PRAAx] distanceBounded (rawCorrected (cutoff q d (t+steps)) q K p a b tpos tneg den A z)
      (rawCorrected (cutoff q d t) q K p a b tpos tneg den A z)
      (two*cost q R C B d*pred (unit steps)) (unit (t+steps)) := by
  let x := sampleData q K p a b tpos tneg den A z d
  have rows : Γ ⊢[PRAAx] geometricPathRows sampleBody x t steps (cost q R C B d) := by
    refine .allI (.impI ?_)
    let sh (v : PTm n) := Syn.shift v
    let j : PTm (n+1) := var 0
    let Δ := lt j (sh steps) :: Γ.map Fm.shift
    have hab' : Δ ⊢[PRAAx] le (sh b) (sh d*sh a) := by
      simpa only [Δ, sh, Fm.shift, Syn.shift, subst_le, PTm.subst_mul] using hab.shift.wk
    have hR' : Δ ⊢[PRAAx] bounded (ComplexPhase.coefficient (sh tpos) (sh tneg) (sh den)) (sh R) one := by
      simpa only [Δ, sh, Fm.shift, Syn.shift, subst_bounded, ComplexPhase.subst_coefficient, one,
        ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] using hR.shift.wk
    have hr' : Δ ⊢[PRAAx] le (sh R) (cutoff (sh q) (sh d) (sh t)) := by
      simpa only [Δ, sh, Fm.shift, Syn.shift, subst_le, subst_cutoff] using hRs.shift.wk
    have hB' : Δ ⊢[PRAAx] le (num 10*sh B) (cutoff (sh q) (sh d) (sh t)) := by
      simpa only [Δ, sh, Fm.shift, Syn.shift, subst_le, subst_cutoff, PTm.subst_mul, PTm.subst_num] using hB.shift.wk
    have hC' : Δ ⊢[PRAAx] bounded (regularizingFactor (sh A) (sh z)) (sh C) one := by
      simpa only [Δ, sh, Fm.shift, Syn.shift, subst_bounded, subst_regularizingFactor, one,
        ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] using hC.shift.wk
    have hs' : Δ ⊢[PRAAx] bounded (coordinate (sh a) (sh b) (sh tpos) (sh tneg) (sh den)) (sh B) one := by
      simpa only [Δ, sh, Fm.shift, Syn.shift, subst_bounded, subst_coordinate, one,
        ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] using hs.shift.wk
    have hz' : Δ ⊢[PRAAx] sh z ≐ displacement (sh A) (sh a) (sh b) (sh tpos) (sh tneg) (sh den) := by
      simpa only [Δ, sh, Fm.shift, Syn.shift, Fm.subst_eq, subst_displacement] using hz.shift.wk
    have hp' : Δ ⊢[PRAAx] le (commonPhaseClock (sh q) (sh t) (sh steps) (sh a) (sh b) (sh tpos) (sh tneg)
        (sh den) (sh B) (sh d)) (sh p) := by
      simpa only [Δ, sh, Fm.shift, Syn.shift, subst_le, subst_commonPhaseClock] using hp.shift.wk
    have hk' : Δ ⊢[PRAAx] le (rawClock (sh p) (sh b)) (sh K) := by
      simpa only [Δ, sh, Fm.shift, Syn.shift, subst_le, subst_rawClock] using hK.shift.wk
    have longer : Δ ⊢[PRAAx] le (cutoff (sh q) (sh d) (sh t)) (cutoff (sh q) (sh d) (sh t+j)) :=
      cutoff_monotone (sh q) (sh d) (le_add_right (sh t) j)
    have h := shell (sh q) (sh t+j) (sh K) (sh p) (sh a) (sh b) (sh tpos) (sh tneg) (sh den) (sh R) (sh d)
      (sh A) (sh z) (sh C) (sh B) (Order.shift_one_le hq).wk (Order.shift_one_le hb).wk hab'
      (Order.shift_one_le hd).wk hR' (le_trans hr' longer) (le_trans hB' longer) hC' hs' (Order.shift_one_le hA).wk hz'
      (le_trans (band_paid (sh q) (sh t) (sh steps) (sh a) (sh b) (sh tpos) (sh tneg) (sh den)
        (sh B) (sh d) j Prf.hyp0) hp') hk'
    have right := sample_at (Γ := Δ) (sh q) (sh K) (sh p) (sh a) (sh b) (sh tpos) (sh tneg) (sh den)
      (sh A) (sh z) (sh d) (sh t+j)
    have left := (congrInst2 sampleBody (add_succ (sh t) j) (.eqRefl _)).eqTrans
      (sample_at (Γ := Δ) (sh q) (sh K) (sh p) (sh a) (sh b) (sh tpos) (sh tneg) (sh den)
        (sh A) (sh z) (sh d) (succ (sh t+j)))
    simpa only [x, Δ, sh, j, Syn.shift, subst_sampleData, subst_cost] using
      distance_congr left.eqSymm right.eqSymm (.eqRefl _) (.eqRefl _) h
  exact distance_congr (sample_at q K p a b tpos tneg den A z d (t+steps))
    (sample_at q K p a b tpos tneg den A z d t) (.eqRefl _) (.eqRefl _)
    (geometric_path_bound sampleBody x t steps (cost q R C B d) rows)

/-- The same comparison at the explicit least scheduled common clock. -/
theorem cofinal (q t steps a b tpos tneg den R d A z C B : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hb : Γ ⊢[PRAAx] le one b) (hab : Γ ⊢[PRAAx] le b (d*a))
    (hd : Γ ⊢[PRAAx] le one den) (hR : Γ ⊢[PRAAx] bounded (ComplexPhase.coefficient tpos tneg den) R one)
    (hRs : Γ ⊢[PRAAx] le R (cutoff q d t)) (hB : Γ ⊢[PRAAx] le (num 10*B) (cutoff q d t))
    (hC : Γ ⊢[PRAAx] bounded (regularizingFactor A z) C one)
    (hs : Γ ⊢[PRAAx] bounded (coordinate a b tpos tneg den) B one)
    (hA : Γ ⊢[PRAAx] le one A) (hz : Γ ⊢[PRAAx] z ≐ displacement A a b tpos tneg den) :
    let p := commonPhaseClock q t steps a b tpos tneg den B d
    let K := rawClock p b
    Γ ⊢[PRAAx] distanceBounded (rawCorrected (cutoff q d (t+steps)) q K p a b tpos tneg den A z)
      (rawCorrected (cutoff q d t) q K p a b tpos tneg den A z)
      (two*cost q R C B d*pred (unit steps)) (unit (t+steps)) :=
  cofinal_at_later q t steps _ _ a b tpos tneg den R d A z C B hq hb hab hd hR hRs hB hC hs hA hz
    (le_refl _) (le_refl _)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRegularizedCofinalTail
