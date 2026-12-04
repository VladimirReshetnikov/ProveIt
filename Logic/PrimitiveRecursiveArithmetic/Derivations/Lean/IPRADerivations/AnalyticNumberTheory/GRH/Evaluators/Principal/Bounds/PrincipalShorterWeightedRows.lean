import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Bounds.PrincipalWeightedRawRow
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Taylor.PrincipalTaylorOriginalCutoff
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Bounds.PrincipalRegularizedCofinalTail

/-! A single raw clock pays the two adjacent degrees needed to compare
the corrected principal sum with the original Taylor observation. -/

set_option autoImplicit false
set_option maxHeartbeats 170000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalShorterWeightedRows

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit)
open GaussianRationalHorner (canonical)
open GaussianRationalMetric (bounded distanceBounded)
open RawCharacterCommonTaylorRow (meshPrecisionAtRadius observationClockAtRadius)
open RawCharacterWeightedPhaseAgreement (displacement)
open PrincipalRegularizedCofinalTail (subst_displacement)
open PrincipalRegularizedBandSchedule (subst_rawClock)
open RetainedExponentialFoldComparison (weightRows finiteWeight)
open PrincipalWeightedRowBudget (outer subst_outer)
open PrincipalWeightedRawRow (weighted_phase_against_finite_weight)
open PrincipalTaylorSharedObservation (rawCorrected rowCost)
open PrincipalTaylorCommonPoleTable (commonClock)
open PrincipalTaylorOriginalCutoff (requiredCutoff raw_against_original_at_shorter)
open PrincipalTaylorCommonClock (retimingCost)
open PrincipalTaylorCoefficientProgram (cutoff)
open QuarticTaylorCoefficientProgram (anchor)
open QuarticTaylorBudgets (termCountFor coefficientPrecisionFor)
open RetainedTaylorWideCutoffTail (reducedAnchor)
open GeneratedVertexNormSamples (principalValue)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem window (H K p a b tpos tneg den A j d t B V : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hden : Γ ⊢[PRAAx] le one den)
    (hK : Γ ⊢[PRAAx] le (RawCharacterRealWeightAgreement.rawClock t b) K)
    (hz : Γ ⊢[PRAAx] bounded (displacement A a b tpos tneg den) V one)
    (hnew : Γ ⊢[PRAAx] le (meshPrecisionAtRadius p B V) j)
    (ht : Γ ⊢[PRAAx] le (observationClockAtRadius p B V (succ d)) t)
    (hHB : Γ ⊢[PRAAx] le H (unit B)) (hAR : Γ ⊢[PRAAx] le A (outer V))
    (h : Γ ⊢[PRAAx] le (p+B*monus (outer V) A) (two*quo (succ d) (num 5))) :
    Γ ⊢[PRAAx] weightRows H K p a b tpos tneg den A j d (displacement A a b tpos tneg den) (num 15) (unit p) := by
  refine .allI (.impI ?_)
  let s (x : PTm n) : PTm (n+1) := Syn.shift x
  let i : PTm (n+1) := var 0
  let Δ := lt i (s H) :: Γ.map Fm.shift
  have hi : Δ ⊢[PRAAx] lt i (s H) := Prf.hyp0
  have hH : Δ ⊢[PRAAx] le (s H) (unit (s B)) := by
    simpa only [Δ,s,Fm.shift,Syn.shift,subst_le,GaussianCoefficientNameBounds.subst_unit] using hHB.shift.wk
  have hK' : Δ ⊢[PRAAx] le (RawCharacterRealWeightAgreement.rawClock (s t) (s b)) (s K) := by
    simpa only [Δ,s,Fm.shift,Syn.shift,subst_le,subst_rawClock] using hK.shift.wk
  have hz' : Δ ⊢[PRAAx] bounded (displacement (s A) (s a) (s b) (s tpos) (s tneg) (s den)) (s V) one := by
    simpa only [Δ,s,Fm.shift,Syn.shift,GaussianRationalMetric.subst_bounded,
      subst_displacement,one,
      ConciseIPRA.PTm.subst_zero,ConciseIPRA.PTm.subst_succ] using hz.shift.wk
  have hj' : Δ ⊢[PRAAx] le (meshPrecisionAtRadius (s p) (s B) (s V)) (s j) := by
    simpa only [Δ,s,Fm.shift,Syn.shift,subst_le,RawCharacterCommonTaylorRow.subst_meshPrecisionAtRadius] using hnew.shift.wk
  have ht' : Δ ⊢[PRAAx] le (observationClockAtRadius (s p) (s B) (s V) (succ (s d))) (s t) := by
    simpa only [Δ,s,Fm.shift,Syn.shift,subst_le,RawCharacterCommonTaylorRow.subst_observationClockAtRadius,
      ConciseIPRA.PTm.subst_succ] using ht.shift.wk
  have ha' : Δ ⊢[PRAAx] le (s A) (outer (s V)) := by
    simpa only [Δ,s,Fm.shift,Syn.shift,subst_le,subst_outer] using hAR.shift.wk
  have h' : Δ ⊢[PRAAx] le (s p+s B*monus (outer (s V)) (s A)) (two*quo (succ (s d)) (num 5)) := by
    simpa only [Δ,s,Fm.shift,Syn.shift,subst_le,PTm.subst_add,PTm.subst_mul,subst_outer,
      PTm.subst_monus,subst_ap2,ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero,PTm.subst_num,two] using h.shift.wk
  have hpos : Δ ⊢[PRAAx] le (succ i) (s H) := hi
  have result := weighted_phase_against_finite_weight (s p) (s j) (s d) (s t) (s K) (succ i) (s A)
    (s a) (s b) (s tpos) (s tneg) (s den) (s B) (s V) (Common.one_le_succ i)
    (Order.shift_one_le hb).wk (Order.shift_one_le hden).wk hK' hz' hj' ht'
    (le_trans hpos hH) ha' h'
  simpa only [Δ,s,i,Syn.shift,subst_displacement,PTm.subst_num,
    GaussianCoefficientNameBounds.subst_unit] using result

/-- This precision pays all rows in the corrected sum at once. -/
def rowPrecision (H A k : PTm n) : PTm n :=
  GaussianFastValueCut.exponent (rowCost H A (succ A) (num 15)) (succ k)

theorem raw_against_original (q J k V H K t a b tpos tneg den B : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ha : Γ ⊢[PRAAx] le one (reducedAnchor J))
    (hAV : Γ ⊢[PRAAx] le (reducedAnchor J) V)
    (hc : Γ ⊢[PRAAx] canonical (displacement (anchor J) a b tpos tneg den))
    (hz : Γ ⊢[PRAAx] bounded (displacement (anchor J) a b tpos tneg den) V one)
    (hV : Γ ⊢[PRAAx] le V (succ (anchor J)))
    (hH : Γ ⊢[PRAAx] le (requiredCutoff q J k V) H)
    (hShort : Γ ⊢[PRAAx] le H (cutoff J (coefficientPrecisionFor q J k)))
    (hdegree : Γ ⊢[PRAAx] le one (pred (termCountFor q J k)))
    (hb : Γ ⊢[PRAAx] le one b) (hden : Γ ⊢[PRAAx] le one den)
    (hK : Γ ⊢[PRAAx] le (RawCharacterRealWeightAgreement.rawClock t b) K)
    (hnew : Γ ⊢[PRAAx] le (meshPrecisionAtRadius (rowPrecision H (anchor J) k) B V) (commonClock q J k))
    (ht : Γ ⊢[PRAAx] le
      (observationClockAtRadius (rowPrecision H (anchor J) k) B V (succ (pred (termCountFor q J k)))) t)
    (hHB : Γ ⊢[PRAAx] le H (unit B)) (hAR : Γ ⊢[PRAAx] le (anchor J) (outer V))
    (h : Γ ⊢[PRAAx] le (rowPrecision H (anchor J) k+B*monus (outer V) (anchor J))
      (two*quo (succ (pred (pred (termCountFor q J k)))) (num 5))) :
    let A := anchor J
    let z := displacement A a b tpos tneg den
    Γ ⊢[PRAAx] distanceBounded (rawCorrected H q K (rowPrecision H A k) a b tpos tneg den A z)
      (principalValue q J k z) (retimingCost A+num 3) (unit (succ k)) := by
  let A := anchor J
  let p := rowPrecision H A k
  let j := commonClock q J k
  let d := pred (termCountFor q J k)
  let z := displacement A a b tpos tneg den
  have done : Γ ⊢[PRAAx] d ≐ succ (pred d) := Common.pos_of_one_le hdegree
  have hd : Γ ⊢[PRAAx] le (succ (pred d)) (succ d) :=
    le_congr done (.eqRefl _) (le_succ_self d)
  have early : Γ ⊢[PRAAx] le (observationClockAtRadius p B V (succ (pred d))) t :=
    le_trans (add_le_add_left (meshPrecisionAtRadius p B V) hd) ht
  have grow : Γ ⊢[PRAAx] le (quo (succ (pred d)) (num 5)) (quo (succ d) (num 5)) :=
    Division.quo_mono (.eqRefl (num 5 : PTm n)) hd
  have pay := GaussianFastValueCut.query_budget (Γ := Γ) (rowCost H A (succ A) (num 15)) (succ k)
  exact raw_against_original_at_shorter q J k V H K p a b tpos tneg den z (num 15) (unit p)
    hq ha hAV hc hz hV hH hShort hdegree (GaussianCoefficientNameBounds.unit_positive p)
    (window H K p a b tpos tneg den A j d t B V hb hden hK hz hnew ht hHB hAR
      (le_trans h (mul_le_mul_left two grow)))
    (window H K p a b tpos tneg den A j (pred d) t B V hb hden hK hz hnew early hHB hAR h)
    pay

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalShorterWeightedRows
