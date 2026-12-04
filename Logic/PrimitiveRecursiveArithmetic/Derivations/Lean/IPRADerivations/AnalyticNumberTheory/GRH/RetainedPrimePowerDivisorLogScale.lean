import IPRADerivations.AnalyticNumberTheory.GRH.RetainedHarmonicCommonScale
import IPRADerivations.AnalyticNumberTheory.GRH.RetainedPrimePowerConvolutionClock

/-! The actual sampled divisor logarithm is the weighted valuation sum at one common scale. -/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPrimePowerDivisorLogScale

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (lpf_congr)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (lpf_dvd)
open LeanProofs.IPRA.AnalyticNumberTheory.WeightedMangoldt (Lw)
open Products (fact)
open GammaEulerConstantName (mesh)
open GammaEulerMesh (factorial_positive)
open GaussianDominantPairAlgebra (radiusPoint radius_congr radius_multiply subst_radiusPoint)
open GaussianRationalHorner (qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalFiniteSum (sum sum_congr_bounded)
open StandardGaussianFiniteFolds (naturalPoint)
open ComplexPhase (logSample)
open GaussianCoefficientNameBounds (unit)
open GaussianRootSchedule (binaryLength)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open ChangedLevelPrimeFactor (primeSample sampleCost)
open GeneratedExponentTables (count)
open RetainedPrimePowerCoefficients (base base_prime base_divides indicator)
open RetainedEulerWeightedProduct (logWeight)
open RetainedPrimePowerConvolution
  (divisorBit divisorLog logData subst_logData divisorLogSum convolution)
open RetainedPrimePowerConvolutionClock (computedClock convolution_at_computed_clock)
open RetainedWeightedMangoldtAgreement (weightedBody weighted_body_at weighted_divisor_sum)
open RetainedHarmonicCommonScale (commonLogNumerator subst_commonLogNumerator log_at_common_scale
  radiusBody radius_body_at sum_at_common_scale)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def weightData (Q J : PTm n) : PTm n := pairT Q J

def weightBody : PTm 2 := commonLogNumerator (fstT (var 1)) (sndT (var 1)) (var 0)

ipra_subst weightData [subst_pairT]

private theorem weight_body_at (Q J d : PTm n) :
    Γ ⊢[PRAAx] inst2 weightBody d (weightData Q J) ≐ commonLogNumerator Q J d := by
  simp only [weightBody,weightData,inst2,subst_commonLogNumerator,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_congr (commonLogNumerator (var 0) (var 1) (var 2) : PTm 3)
    with [fst_pair Q J,snd_pair Q J,.eqRefl _]

private theorem padded_base_bound (d J : PTm n) (hJ : Γ ⊢[PRAAx] le two J)
    (hd : Γ ⊢[PRAAx] le d J) : Γ ⊢[PRAAx] le (base d) J := by
  refine .orE (le_total d two) ?_ ?_
  · let Δ := le d two :: Γ
    have small : Δ ⊢[PRAAx] le d two := Prf.hyp0
    have e : Δ ⊢[PRAAx] base d ≐ LeanProofs.IPRA.AnalyticNumberTheory.Primes.lpf two :=
      lpf_congr (congrSucc (congrSucc small))
    exact le_congr e.eqSymm (.eqRefl _) (le_trans (lpf_dvd zero).andE₂ hJ.wk)
  · exact le_trans (base_divides d Prf.hyp0).andE₂ hd.wk

private theorem scale_left (a b D : PTm n) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] qmul (naturalPoint a) (radiusPoint b D) ≐ radiusPoint (a*b) D :=
  (radius_multiply a one b D (le_refl _) hD).eqTrans
    (radius_congr (.eqRefl _) (one_mul _))

/-- Every actual divisor-log row is the natural weighted Mangoldt row
at one common denominator. The extra index in this denominator covers
the padded prime base at the two zero-coefficient indices. -/
theorem divisor_log_row_at_scale (l m d : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (hd : Γ ⊢[PRAAx] le d m) :
    let Q := mesh l
    let J := succ m
    let F := fact (Q*J)
    let x := pairT m (weightData Q J)
    Γ ⊢[PRAAx] divisorLog l m d ≐ radiusPoint (inst2 (weightedBody weightBody) d x) F := by
  let Q := mesh l
  let J := succ m
  let F := fact (Q*J)
  let b := base d
  let w := commonLogNumerator Q J b
  let a := divisorBit m d
  let σ := indicator d
  have hF := factorial_positive (Γ := Γ) (Q*J)
  have hb : Γ ⊢[PRAAx] le one b := le_trans Common.one_le_two (base_prime d).andE₁
  have hbJ := padded_base_bound d J (Order.succ_le_succ hm) (le_trans hd (le_succ_self m))
  have log := log_at_common_scale l b J hb hbJ
  have row := (weighted_body_at (Γ := Γ) weightBody m (weightData Q J) d).eqTrans
    (congrMul (.eqRefl a) (congrMul (.eqRefl σ) (weight_body_at Q J b)))
  change Γ ⊢[PRAAx] qmul (naturalPoint a) (qmul (naturalPoint σ) (logSample l b)) ≐ _
  exact (qmul_congr (.eqRefl _) ((qmul_congr (.eqRefl _) log).eqTrans (scale_left σ w F hF))).eqTrans
    ((scale_left a (σ*w) F hF).eqTrans (radius_congr row.eqSymm (.eqRefl _)))

/-- The exact natural valuation numerator with the original harmonic
log weights read at the common factorial denominator. -/
def valuationNumerator (l m : PTm n) : PTm n :=
  Lw weightBody m (weightData (mesh l) (succ m))

/-- The literal Gaussian divisor logarithm is the exact weighted
valuation expression at a common positive denominator. -/
theorem divisor_log_as_valuation (l m : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] divisorLogSum l m ≐ radiusPoint (valuationNumerator l m) (fact (mesh l*succ m)) := by
  let F := fact (mesh l*succ m)
  let x := pairT m (weightData (mesh l) (succ m))
  let w := weightedBody weightBody
  have rows : Γ ⊢[PRAAx] GaussianRationalFiniteSum.termsEqual RetainedPrimePowerConvolution.logBody (radiusBody w)
      (succ m) (logData l m) (pairT F x) := by
    refine .allI (.impI ?_)
    simp only [F,x,Syn.shift,subst_logData,subst_pairT,subst_weightData,fact,subst_ap2,
      GammaEulerConstantName.subst_mesh,LeanProofs.IPRA.PTm.subst_mul,ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero]
    let l' := Syn.shift l
    let m' := Syn.shift m
    let j : PTm (n+1) := var 0
    let Δ := lt j (succ m') :: Γ.map Fm.shift
    have live : Δ ⊢[PRAAx] le j m' := Order.le_of_lt_succ Prf.hyp0
    have hM : Δ ⊢[PRAAx] le one m' := (Order.shift_one_le hm).wk
    have first : Δ ⊢[PRAAx] inst2 RetainedPrimePowerConvolution.logBody j (logData l' m') ≐ divisorLog l' m' j := by
      simp only [RetainedPrimePowerConvolution.logBody,logData,inst2,RetainedPrimePowerConvolution.subst_divisorLog,subst_fstT,subst_sndT,
        Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
      ipra_congr (divisorLog (var 0) (var 1) (var 2) : PTm 3)
        with [fst_pair l' m',snd_pair l' m',.eqRefl _]
        using [RetainedPrimePowerConvolution.subst_divisorLog]
    exact first.eqTrans ((divisor_log_row_at_scale l' m' j hM live).eqTrans
      (radius_body_at w (fact (mesh l'*succ m')) (pairT m' (weightData (mesh l') (succ m'))) j).eqSymm)
  exact (GaussianRationalFiniteSum.sum_congr_bounded RetainedPrimePowerConvolution.logBody (radiusBody w) (succ m) (logData l m) (pairT F x) rows).eqTrans
    ((sum_at_common_scale w (succ m) F x (factorial_positive _)).eqTrans
      (radius_congr (weighted_divisor_sum weightBody m (weightData (mesh l) (succ m)) hm) (.eqRefl _)))

/-- The sampled convolution now compares to the actual Dirichlet
observation times the weighted valuation numerator at one denominator. -/
theorem convolution_at_valuation (q ordinal c l p tpos tneg den m : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hi : Γ ⊢[PRAAx] lt ordinal (count q))
    (hm : Γ ⊢[PRAAx] le one m) (hD : Γ ⊢[PRAAx] le one den)
    (hc : Γ ⊢[PRAAx] le (phasePrecisionFloor p) c) :
    let K := computedClock p m tpos tneg den
    Γ ⊢[PRAAx] distanceBounded (convolution q ordinal c l K p tpos tneg den m)
      (qmul (primeSample q ordinal c K p m two one tpos tneg den)
        (radiusPoint (valuationNumerator l m) (fact (mesh l*succ m))))
      (succ m*(binaryLength m*sampleCost)) (unit p) :=
  distance_congr (.eqRefl _) (qmul_congr (.eqRefl _) (divisor_log_as_valuation l m hm))
    (.eqRefl _) (.eqRefl _) (convolution_at_computed_clock q ordinal c l p tpos tneg den m hq hi hm hD hc)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPrimePowerDivisorLogScale
