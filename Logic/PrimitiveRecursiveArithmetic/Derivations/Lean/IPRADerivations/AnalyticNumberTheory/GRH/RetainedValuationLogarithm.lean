import IPRADerivations.AnalyticNumberTheory.GRH.RetainedPrimePowerDivisorLogScale
import IPRADerivations.AnalyticNumberTheory.GRH.RetainedSampledIntegerLogarithm

/-! The retained weighted divisor logarithm approximates the sampled logarithm
of the dividend, by the original finite prime factorization. -/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedValuationLogarithm

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.FactorVector (R fB subst_R R_pos R_succ f_zero f_one f_pos reconstruct val_le subst_val subst_isP)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val isP isP_01 prime_of_isP)
open LeanProofs.IPRA.AnalyticNumberTheory.WeightedMangoldt (ellB inst2_ell)
open Products (fact)
open ComplexPhase (logSample subst_logSample)
open GammaEulerConstantName (mesh)
open GammaEulerMesh (factorial_positive)
open GaussianRationalHorner (qadd qzero canonical_unique ofGaussian_canonical zero_represents)
open GaussianRationalNaturalScale (natScale subst_natScale natScale_congr natScale_zero)
open GaussianRationalSyntheticDivision (qadd_congr qzero_canonical)
open GaussianRationalMetric (distanceBounded subst_distanceBounded)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono_same distance_triangle_same)
open GaussianRationalPowerDifference (distance_refl_zero)
open GaussianRationalFiniteSum (sum subst_sum sum_zero sum_succ sum_congr_bounded)
open GaussianDominantPairAlgebra (radiusPoint radius_congr radius_represents)
open GaussianCoefficientNameBounds (unit unit_positive)
open RetainedHarmonicCommonScale (commonLogNumerator subst_commonLogNumerator log_at_common_scale
  radiusBody radius_body_at sum_at_common_scale)
open RetainedPrimePowerDivisorLogScale (weightBody weightData subst_weightData valuationNumerator divisor_log_as_valuation)
open RetainedPrimePowerConvolution (divisorLogSum)
open RetainedSampledIntegerLogarithm (log_one log_product log_power)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def valuationRow (l m d : PTm n) : PTm n := natScale (isP d*val d m) (logSample l d)

def valuationBody : PTm 2 := valuationRow (fstT (var 1)) (sndT (var 1)) (var 0)

def valuationSum (l N m : PTm n) : PTm n := sum valuationBody N (pairT l m)

ipra_subst valuationRow [subst_natScale,subst_logSample,subst_val,subst_isP]
ipra_subst valuationSum [subst_sum,subst_pairT]

private theorem valuation_body_at (l m d : PTm n) :
    Γ ⊢[PRAAx] inst2 valuationBody d (pairT l m) ≐ valuationRow l m d := by
  simp only [valuationBody,inst2,subst_valuationRow,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_congr (valuationRow (var 0) (var 1) (var 2) : PTm 3)
    with [fst_pair l m,snd_pair l m,.eqRefl _] using [subst_valuationRow]

private theorem log_congr (l : PTm n) {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] logSample l a ≐ logSample l b := by
  ipra_congr (logSample (var 0) (var 1) : PTm 2) with [.eqRefl _,h] using [subst_logSample]

private theorem factor_log (l m d : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] distanceBounded (logSample l (pw d (isP d*val d m))) (valuationRow l m d)
      (two*m) (unit l) := by
  refine .orE (isP_01 d) ?_ ?_
  · let Δ := (isP d ≐ zero) :: Γ
    have h : Δ ⊢[PRAAx] isP d ≐ zero := Prf.hyp0
    have first := (log_congr l (f_zero (e := val d m) h)).eqTrans (log_one l)
    have second : Δ ⊢[PRAAx] valuationRow l m d ≐ qzero :=
      (natScale_congr (mul_eq_zero_of_left h) (.eqRefl _)).eqTrans (natScale_zero _)
    exact distance_radius_mono_same (unit_positive l) (zero_le _)
      (distance_congr first.eqSymm second.eqSymm (.eqRefl _) (.eqRefl _)
        (distance_refl_zero qzero (unit l) (unit_positive l)))
  · let Δ := (isP d ≐ one) :: Γ
    have h : Δ ⊢[PRAAx] isP d ≐ one := Prf.hyp0
    have dp := (prime_of_isP h).andE₁
    have ex := (congrMul h (.eqRefl (val d m))).eqTrans (one_mul _)
    exact distance_radius_mono_same (unit_positive l)
      (mul_le_mul_left two (val_le dp (Common.pos_of_one_le hm.wk)))
      (distance_congr (log_congr l (f_one (e := val d m) h)).eqSymm
        (natScale_congr ex.eqSymm (.eqRefl _)) (.eqRefl _) (.eqRefl _)
        (log_power l d (val d m) (le_trans Common.one_le_two dp)))

def valuationError (N m : PTm n) : PTm n := N*(two+two*m)

def valuationEnvelope (l N m : PTm n) : Fm PTm n :=
  distanceBounded (logSample l (R N m)) (valuationSum l N m) (valuationError N m) (unit l)

ipra_subst valuationEnvelope [subst_distanceBounded,subst_logSample,subst_R,subst_valuationSum,
  valuationError,GaussianCoefficientNameBounds.subst_unit,two]

private theorem valuation_zero (l m : PTm n) : Γ ⊢[PRAAx] valuationEnvelope l zero m := by
  have first : Γ ⊢[PRAAx] logSample l (R zero m) ≐ qzero :=
    (log_congr l (LeanProofs.IPRA.prod_zero fB m)).eqTrans (log_one l)
  exact distance_congr first.eqSymm (GaussianRationalFiniteSum.sum_zero valuationBody (pairT l m)).eqSymm
    (zero_mul _).eqSymm (.eqRefl _) (distance_refl_zero qzero (unit l) (unit_positive l))

private theorem valuation_succ (l N m : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (h : Γ ⊢[PRAAx] valuationEnvelope l N m) : Γ ⊢[PRAAx] valuationEnvelope l (succ N) m := by
  let w := pw N (isP N*val N m)
  let L := logSample l (R N m)
  let W := logSample l w
  let A := valuationSum l N m
  let B := valuationRow l m N
  have lu := unit_positive (Γ := Γ) l
  have first := distance_congr (log_congr l (R_succ (Γ := Γ) N m)).eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (log_product l (R N m) w (Common.one_le_of_pos (R_pos N m)) (Common.one_le_of_pos (f_pos N (val N m))))
  have sumEq := (GaussianRationalFiniteSum.sum_succ (Γ := Γ) valuationBody N (pairT l m)).eqTrans
    (qadd_congr (.eqRefl (valuationSum l N m)) (valuation_body_at l m N))
  have next := distance_congr (.eqRefl _) sumEq.eqSymm (.eqRefl _) (.eqRefl _)
    (GaussianNameArithmetic.sum_distance L A W B (valuationError N m) (two*m) (unit l) lu h (factor_log l m N hm))
  exact distance_congr (.eqRefl _) (.eqRefl _) (by unfold valuationError; ipra_ring) (.eqRefl _)
    (distance_triangle_same _ _ _ _ _ _ lu first next)

/-- The finite logarithm of a reconstructed prime product is within
one product-rule and one power-rule error per original row. -/
theorem valuation_envelope (l N m : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] valuationEnvelope l N m := by
  have all : Γ ⊢[PRAAx] .all (valuationEnvelope (Syn.shift l) (var 0) (Syn.shift m)) := by
    refine PRA.qfInd _ (le_QF _ _) ?_ ?_
    · simpa only [subst_valuationEnvelope,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] using
        valuation_zero (Γ := Γ) l m
    · simpa only [subst_valuationEnvelope,Syn.subst_var,Syn.repl_zero,subst_repl_shift] using
        valuation_succ (Γ := valuationEnvelope (Syn.shift l) (var 0) (Syn.shift m) :: Γ.map Fm.shift)
          (Syn.shift l) (var 0) (Syn.shift m) (Order.shift_one_le hm).wk Prf.hyp0
  simpa only [subst_valuationEnvelope,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] using all.allE N

theorem dividend_log_at_valuation_rows (l m : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] distanceBounded (logSample l m) (valuationSum l (succ m) m)
      (valuationError (succ m) m) (unit l) := by
  have eq := reconstruct (Common.pos_of_one_le hm) (le_refl (succ m))
  exact distance_congr (log_congr l eq) (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (valuation_envelope l (succ m) m hm)

private theorem weighted_row (Q J m d : PTm n) :
    Γ ⊢[PRAAx] inst2 (ellB weightBody) d (pairT m (weightData Q J)) ≐
      (isP d*val d m)*commonLogNumerator Q J d := by
  rw [inst2_ell]
  have h : Γ ⊢[PRAAx] inst2 weightBody d (sndT (pairT m (weightData Q J))) ≐ commonLogNumerator Q J d := by
    have sndEq := snd_pair (Γ := Γ) m (pairT Q J)
    simp only [weightBody,weightData,inst2,subst_commonLogNumerator,subst_fstT,subst_sndT,
      Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
    ipra_congr (commonLogNumerator (var 0) (var 1) (var 2) : PTm 3)
      with [(congrFst sndEq).eqTrans (fst_pair Q J),(congrSnd sndEq).eqTrans (snd_pair Q J),.eqRefl _]
      using [subst_commonLogNumerator]
  exact congrMul (congrMul (.eqRefl _) (Mobius.congrVal (.eqRefl _) (fst_pair _ _))) h

private theorem row_at_common_scale (l m d : PTm n) (hd : Γ ⊢[PRAAx] le d m) :
    Γ ⊢[PRAAx] valuationRow l m d ≐
      radiusPoint (inst2 (ellB weightBody) d (pairT m (weightData (mesh l) (succ m))))
        (fact (mesh l*succ m)) := by
  let Q := mesh l
  let J := succ m
  let F := fact (Q*J)
  let w := commonLogNumerator Q J d
  let a := isP d*val d m
  have hF := factorial_positive (Γ := Γ) (Q*J)
  have scaled := weighted_row (Γ := Γ) Q J m d
  refine .orE (isP_01 d) ?_ ?_
  · let Δ := (isP d ≐ zero) :: Γ
    have hz : Δ ⊢[PRAAx] a ≐ zero := mul_eq_zero_of_left (Prf.hyp0 : Δ ⊢[PRAAx] isP d ≐ zero)
    have rowZero : Δ ⊢[PRAAx] valuationRow l m d ≐ qzero :=
      (natScale_congr hz (.eqRefl _)).eqTrans (natScale_zero _)
    have zeroAtF : Δ ⊢[PRAAx] radiusPoint zero F ≐ qzero :=
      canonical_unique _ _ _ F (ofGaussian_canonical _ _ hF.wk) qzero_canonical hF.wk
        (radius_represents zero F hF.wk) (zero_represents F)
    exact rowZero.eqTrans ((radius_congr (scaled.wk.eqTrans (mul_eq_zero_of_left hz)) (.eqRefl _)).eqTrans zeroAtF).eqSymm
  · let Δ := (isP d ≐ one) :: Γ
    have hp := (prime_of_isP (Prf.hyp0 : Δ ⊢[PRAAx] isP d ≐ one)).andE₁
    have hlog := log_at_common_scale l d J (le_trans Common.one_le_two hp) (le_trans hd.wk (le_succ_self _))
    exact (natScale_congr (.eqRefl a) hlog).eqTrans
      ((GaussianEulerIncompleteFactorialDenominator.scaled_radius a w F hF.wk).eqTrans
        (radius_congr scaled.wk.eqSymm (.eqRefl _)))

/-- The Gaussian weighted valuation sum reads the same exact original
divisor-log sum, using the common-scale natural numerator. -/
theorem divisor_log_at_valuation_rows (l m : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] divisorLogSum l m ≐ valuationSum l (succ m) m := by
  let Q := mesh l
  let J := succ m
  let F := fact (Q*J)
  let x := pairT m (weightData Q J)
  let w := ellB weightBody
  have hF := factorial_positive (Γ := Γ) (Q*J)
  have rows : Γ ⊢[PRAAx] GaussianRationalFiniteSum.termsEqual valuationBody (radiusBody w)
      J (pairT l m) (pairT F x) := by
    refine .allI (.impI ?_)
    simp only [J,F,x,Q,Syn.shift,subst_pairT,subst_weightData,fact,subst_ap2,
      GammaEulerConstantName.subst_mesh,LeanProofs.IPRA.PTm.subst_mul,ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero]
    let l' := Syn.shift l
    let m' := Syn.shift m
    let j : PTm (n+1) := var 0
    let Δ := lt j (succ m') :: Γ.map Fm.shift
    have live : Δ ⊢[PRAAx] le j m' := Order.le_of_lt_succ Prf.hyp0
    exact (valuation_body_at l' m' j).eqTrans ((row_at_common_scale l' m' j live).eqTrans
      (radius_body_at w (fact (mesh l'*succ m')) (pairT m' (weightData (mesh l') (succ m'))) j).eqSymm)
  have value : Γ ⊢[PRAAx] valuationSum l J m ≐ radiusPoint (valuationNumerator l m) F :=
    (GaussianRationalFiniteSum.sum_congr_bounded valuationBody (radiusBody w) J (pairT l m) (pairT F x) rows).eqTrans
      (sum_at_common_scale w J F x hF)
  exact (divisor_log_as_valuation l m hm).eqTrans value.eqSymm

/-- The literal sum of sampled logarithms of the prime-power divisors
is close to the retained logarithm observation of the dividend. -/
theorem divisor_log_at_dividend (l m : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] distanceBounded (logSample l m) (divisorLogSum l m)
      (valuationError (succ m) m) (unit l) :=
  distance_congr (.eqRefl _) (divisor_log_at_valuation_rows l m hm).eqSymm (.eqRefl _) (.eqRefl _)
    (dividend_log_at_valuation_rows l m hm)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedValuationLogarithm
