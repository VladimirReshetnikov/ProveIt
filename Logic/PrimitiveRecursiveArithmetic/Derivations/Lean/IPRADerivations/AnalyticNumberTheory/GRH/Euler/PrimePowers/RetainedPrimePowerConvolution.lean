import IPRADerivations.AnalyticNumberTheory.GRH.Euler.PrimePowers.RetainedEulerWeightedProduct
import IPRADerivations.AnalyticNumberTheory.PrimeNumberTheorem.Contraction.BlockCross

/-!
# Finite convolution on the retained prime-power coefficients

The object convolution uses the same positive-divisor indicator as
the natural weighted Mangoldt identity. Each live row uses the actual
retained character, harmonic logarithm, and weighted phase observations.
-/

set_option autoImplicit false
set_option maxHeartbeats 450000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPrimePowerConvolution

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BoundedFormulas (at1 at1_subst)
open LeanProofs.IPRA.Foundations.BoundedSyntax (pack projections projections_pack subst_pack bit_cases)
open LeanProofs.IPRA.AnalyticNumberTheory.DivisorCases (divisor_orE)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (eq_of_dvd' dvd_le')
open LeanProofs.IPRA.Signum (sg)
open GaussianRationalHorner (qmul qzero)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_left)
open GaussianReciprocalHorner (qmul_associative)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalReciprocal (bound_congr bounded_product_one_left)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit bounded_radius_mono_one)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono_same)
open GaussianRationalPowerDifference (distance_refl_zero)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalFiniteSum (sum multiplyBody multiply_body_at sum_multiply)
open GaussianRationalRiemannRefinement (termsDistance sum_distance)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open ChangedLevelPrimeFactor
  (primeSample subst_primeSample sampleCost subst_sampleCost rowClock subst_rowClock)
open GeneratedExponentTables (count subst_count)
open RetainedPrimePowerCoefficients (base indicator indicator_support)
open RetainedPrimePowerEulerLine (term)
open RetainedEulerWeightedProduct (dirichlet_product logWeight subst_logWeight term_as_weighted_dirichlet)
open StandardGaussianFiniteFolds (naturalPoint)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def divisorBit (m d : PTm n) : PTm n := sg d*eqb (rem m d) zero

ipra_subst divisorBit [sg,subst_eqb,subst_ap2,ConciseIPRA.PTm.subst_zero]

def divisorLog (l m d : PTm n) : PTm n := qmul (naturalPoint (divisorBit m d)) (logWeight l d)

ipra_subst divisorLog [NonprincipalExponentCoefficient.subst_naturalPoint,subst_divisorBit,subst_logWeight]

/-- The original finite coefficient of the convolution at divisor `d`. -/
def convRow (q ordinal c l K p tpos tneg den m d : PTm n) : PTm n :=
  qmul (divisorLog l m d)
    (qmul (primeSample q ordinal c K p d two one tpos tneg den)
      (primeSample q ordinal c K p (quo m d) two one tpos tneg den))

ipra_subst convRow [subst_divisorLog,subst_primeSample,subst_ap2,two,one,
  ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero]

/-- On the original divisor index, the row is exactly the literal
Euler coefficient paired with the complementary Dirichlet observation. -/
theorem conv_row_original (q ordinal c l K p tpos tneg den m d : PTm n) :
    Γ ⊢[PRAAx] convRow q ordinal c l K p tpos tneg den m d ≐
      qmul (naturalPoint (divisorBit m d))
        (qmul (term q ordinal c l K p tpos tneg den d)
          (primeSample q ordinal c K p (quo m d) two one tpos tneg den)) := by
  let D := naturalPoint (divisorBit m d)
  let L := logWeight l d
  let A := primeSample q ordinal c K p d two one tpos tneg den
  let B := primeSample q ordinal c K p (quo m d) two one tpos tneg den
  change Γ ⊢[PRAAx] qmul (qmul D L) (qmul A B) ≐ _
  exact (qmul_associative D L (qmul A B)).eqTrans
    (qmul_congr (.eqRefl _) ((qmul_associative L A B).eqSymm.eqTrans
      (qmul_congr (term_as_weighted_dirichlet q ordinal c l K p tpos tneg den d).eqSymm (.eqRefl _))))

private theorem natural_point_congr {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] naturalPoint a ≐ naturalPoint b := by
  ipra_congr (naturalPoint (var 0) : PTm 1) with [h]
    using [NonprincipalExponentCoefficient.subst_naturalPoint]

theorem divisor_log_zero (l m d : PTm n) (h : Γ ⊢[PRAAx] divisorBit m d ≐ zero) :
    Γ ⊢[PRAAx] divisorLog l m d ≐ qzero :=
  (qmul_congr (natural_point_congr h) (.eqRefl _)).eqTrans (qmul_zero_left _)

theorem log_weight_bound (l d B : PTm n) (hd : Γ ⊢[PRAAx] le d (unit B)) :
    Γ ⊢[PRAAx] bounded (logWeight l d) B one := by
  have supportCases : Γ ⊢[PRAAx] (indicator d ≐ zero) ⋎ (indicator d ≐ one) := by
    unfold indicator
    apply bit_cases
  refine .orE supportCases ?_ ?_
  · let Δ := (indicator d ≐ zero) :: Γ
    have h : Δ ⊢[PRAAx] indicator d ≐ zero := Prf.hyp0
    have zeroValue : Δ ⊢[PRAAx] logWeight l d ≐ qzero :=
      (qmul_congr (natural_point_congr h) (.eqRefl _)).eqTrans (qmul_zero_left _)
    exact bound_congr zeroValue.eqSymm (.eqRefl _) (.eqRefl _)
      (GaussianMonicResidualRadius.zero_bounded B one (le_refl _))
  · let Δ := (indicator d ≐ one) :: Γ
    have on : Δ ⊢[PRAAx] indicator d ≐ one := Prf.hyp0
    let a := base d
    have support := indicator_support d on
    have prime := support.andE₁
    have ha : Δ ⊢[PRAAx] le a d := le_congr (pw_one a) support.andE₂.andE₂
      (AnalyticNumberTheory.PowerCleared.pw_le_exp
        (AnalyticNumberTheory.ValuationMul.p_pos prime.andE₁) support.andE₂.andE₁)
    have log := NonprincipalHarmonicLogDyadicBound.log_sample_bounded l a B
      (le_trans Common.one_le_two prime.andE₁) (le_trans ha hd.wk)
    have mask := bounded_radius_mono_one (le_congr on.eqSymm (.eqRefl one) (le_refl one))
      (CharacterPiRadius.natural_point_bounded (indicator d))
    exact bound_congr (.eqRefl _) (one_mul B) (.eqRefl _)
      (bounded_product_one_left (le_refl one) mask log)

theorem divisor_log_bound (l m d B : PTm n) (hd : Γ ⊢[PRAAx] le d (unit B)) :
    Γ ⊢[PRAAx] bounded (divisorLog l m d) B one := by
  have bit : Γ ⊢[PRAAx] le (divisorBit m d) one :=
    le_congr (.eqRefl _) (one_mul one)
      (AnalyticNumberTheory.PhiLower.le_mul_mono (Common.sg_le_one d) (Common.eqb_le_one (rem m d) zero))
  have mask := bounded_radius_mono_one bit (CharacterPiRadius.natural_point_bounded (divisorBit m d))
  exact bound_congr (.eqRefl _) (one_mul B) (.eqRefl _)
    (bounded_product_one_left (le_refl one) mask (log_weight_bound l d B hd))

/-- Retain the exact divisor clocks before sharing the product at `m`. -/
def clocks (m K p tpos tneg den : PTm n) : Fm PTm n :=
  .all (lt (var 0) (succ (Syn.shift m)) ⟶
    le (rowClock (Syn.shift p) (var 0) (quo (Syn.shift m) (var 0)) two one
      (Syn.shift tpos) (Syn.shift tneg) (Syn.shift den)) (Syn.shift K))

ipra_subst clocks [Syn.subst_shift,Syn.shift_subst,subst_rowClock,subst_ap2,two,one,
  ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero]

theorem clock_at (m K p tpos tneg den d : PTm n)
    (hs : Γ ⊢[PRAAx] clocks m K p tpos tneg den) (hd : Γ ⊢[PRAAx] lt d (succ m)) :
    Γ ⊢[PRAAx] le (rowClock p d (quo m d) two one tpos tneg den) K := by
  have atD : Γ ⊢[PRAAx] lt d (succ m) ⟶ le (rowClock p d (quo m d) two one tpos tneg den) K := by
    simpa only [clocks,Fm.subst_imp,subst_lt,subst_le,subst_rowClock,subst_ap2,two,one,
      ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero,Syn.subst_var,
      Syn.inst_zero,Syn.subst_inst_shift] using hs.allE d
  exact .impE atD hd

private theorem conv_row_estimate (q ordinal c l K p tpos tneg den m d B : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hi : Γ ⊢[PRAAx] lt ordinal (count q))
    (hm : Γ ⊢[PRAAx] le one m) (hD : Γ ⊢[PRAAx] le one den)
    (hc : Γ ⊢[PRAAx] le (phasePrecisionFloor p) c)
    (hK : Γ ⊢[PRAAx] clocks m K p tpos tneg den)
    (hd : Γ ⊢[PRAAx] lt d (succ m)) (hB : Γ ⊢[PRAAx] le m (unit B)) :
    Γ ⊢[PRAAx] distanceBounded (convRow q ordinal c l K p tpos tneg den m d)
      (qmul (primeSample q ordinal c K p m two one tpos tneg den) (divisorLog l m d))
      (B*sampleCost) (unit p) := by
  let A (N : PTm n) := primeSample q ordinal c K p N two one tpos tneg den
  let w := divisorLog l m d
  have hu := unit_positive (Γ := Γ) p
  refine divisor_orE (d := d) (N := m) ?_ ?_
  · let Δ := (divisorBit m d ≐ zero) :: Γ
    have wZero := divisor_log_zero (Γ := Δ) l m d Prf.hyp0
    have left := (qmul_congr wZero (.eqRefl (qmul (A d) (A (quo m d))))).eqTrans (qmul_zero_left _)
    have right := (qmul_commutative (A m) w).eqTrans
      ((qmul_congr wZero (.eqRefl (A m))).eqTrans (qmul_zero_left _))
    exact distance_congr left.eqSymm right.eqSymm (.eqRefl _) (.eqRefl _)
      (distance_radius_mono_same hu.wk (zero_le _) (distance_refl_zero qzero (unit p) hu.wk))
  · let Δ := (rem m d ≐ zero) :: (d ≐ succ (pred d)) :: Γ
    have hd1 : Δ ⊢[PRAAx] le one d := Common.one_le_of_pos Prf.hyp1
    have hdle : Δ ⊢[PRAAx] le d m := dvd_le' Prf.hyp1 Prf.hyp0 (Common.pos_of_one_le hm.wk.wk)
    have hquo : Δ ⊢[PRAAx] le one (quo m d) := AnalyticNumberTheory.BlockCross.one_le_quo hd1 hdle
    have exactProduct : Δ ⊢[PRAAx] m ≐ d*quo m d := eq_of_dvd' Prf.hyp1 Prf.hyp0
    have comp := dirichlet_product q ordinal c K p d (quo m d) two one tpos tneg den
      (Common.pos_of_one_le hq.wk.wk) hi.wk.wk hd1 hquo (le_refl _) hD.wk.wk hc.wk.wk
      (clock_at m K p tpos tneg den d hK.wk.wk hd.wk.wk)
    have right : Δ ⊢[PRAAx] A (d*quo m d) ≐ A m := by
      ipra_congr (primeSample (var 0) (var 1) (var 2) (var 3) (var 4)
          (var 5) (var 6) (var 7) (var 8) (var 9) (var 10) : PTm 11)
        with [.eqRefl _,.eqRefl _,.eqRefl _,.eqRefl _,.eqRefl _,exactProduct.eqSymm,
          .eqRefl _,.eqRefl _,.eqRefl _,.eqRefl _,.eqRefl _]
    have wCap := divisor_log_bound l m d B (le_trans hdle hB.wk.wk)
    exact distance_congr (.eqRefl _) ((qmul_congr (.eqRefl w) right).eqTrans (qmul_commutative w (A m)))
      (.eqRefl _) (.eqRefl _) (distance_mul_left_one hu.wk.wk wCap comp)

def logData (l m : PTm n) : PTm n := pairT l m

def logBody : PTm 2 := divisorLog (fstT (var 1)) (sndT (var 1)) (var 0)

ipra_subst logData [subst_pairT]

/-- The exact Gaussian weighted divisor logarithm of the dividend. -/
def divisorLogSum (l m : PTm n) : PTm n := sum logBody (succ m) (logData l m)

theorem log_body_at (l m d : PTm n) :
    Γ ⊢[PRAAx] inst2 logBody d (logData l m) ≐ divisorLog l m d := by
  simp only [logBody,logData,inst2,subst_divisorLog,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_congr (divisorLog (var 0) (var 1) (var 2) : PTm 3)
    with [fst_pair l m,snd_pair l m,.eqRefl _]

def data (q ordinal c l K p tpos tneg den m : PTm n) : PTm n :=
  pack ![q,ordinal,c,l,K,p,tpos,tneg,den,m]

private def field (j : Fin 10) (x : PTm n) : PTm n := at1 (projections 10 j) x

private theorem subst_field {r : ℕ} (j : Fin 10) (σ : Fin n → PTm r) (x : PTm n) :
    Syn.subst σ (field j x) = field j (Syn.subst σ x) := at1_subst _ _ _

def body : PTm 2 :=
  let x := var 1
  convRow (field 0 x) (field 1 x) (field 2 x) (field 3 x) (field 4 x) (field 5 x)
    (field 6 x) (field 7 x) (field 8 x) (field 9 x) (var 0)

ipra_subst data [subst_pack]

theorem body_at (q ordinal c l K p tpos tneg den m d : PTm n) :
    Γ ⊢[PRAAx] inst2 body d (data q ordinal c l K p tpos tneg den m) ≐
      convRow q ordinal c l K p tpos tneg den m d := by
  let xs : Fin 10 → PTm n := ![q,ordinal,c,l,K,p,tpos,tneg,den,m]
  let x := data q ordinal c l K p tpos tneg den m
  have get (j : Fin 10) : Γ ⊢[PRAAx] field j x ≐ xs j := projections_pack xs j
  simp only [body,inst2,subst_convRow,subst_field,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  have exactRow : Γ ⊢[PRAAx] convRow (field 0 x) (field 1 x) (field 2 x) (field 3 x) (field 4 x)
      (field 5 x) (field 6 x) (field 7 x) (field 8 x) (field 9 x) d ≐
      convRow (xs 0) (xs 1) (xs 2) (xs 3) (xs 4) (xs 5) (xs 6) (xs 7) (xs 8) (xs 9) d := by
    ipra_congr (convRow (var 0) (var 1) (var 2) (var 3) (var 4) (var 5)
        (var 6) (var 7) (var 8) (var 9) (var 10) : PTm 11)
      with [get 0,get 1,get 2,get 3,get 4,get 5,get 6,get 7,get 8,get 9,.eqRefl _]
  simpa [xs] using exactRow

def convolution (q ordinal c l K p tpos tneg den m : PTm n) : PTm n :=
  sum body (succ m) (data q ordinal c l K p tpos tneg den m)

/-- The literal sampled convolution collapses to the weighted divisor
logarithm times the actual retained Dirichlet observation at the dividend. -/
theorem convolution_estimate (q ordinal c l K p tpos tneg den m B : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hi : Γ ⊢[PRAAx] lt ordinal (count q))
    (hm : Γ ⊢[PRAAx] le one m) (hD : Γ ⊢[PRAAx] le one den)
    (hc : Γ ⊢[PRAAx] le (phasePrecisionFloor p) c)
    (hK : Γ ⊢[PRAAx] clocks m K p tpos tneg den)
    (hB : Γ ⊢[PRAAx] le m (unit B)) :
    Γ ⊢[PRAAx] distanceBounded (convolution q ordinal c l K p tpos tneg den m)
      (qmul (primeSample q ordinal c K p m two one tpos tneg den) (divisorLogSum l m))
      (succ m*(B*sampleCost)) (unit p) := by
  let x := data q ordinal c l K p tpos tneg den m
  let a := primeSample q ordinal c K p m two one tpos tneg den
  let y := pairT a (logData l m)
  have rows : Γ ⊢[PRAAx] termsDistance body (multiplyBody logBody) (succ m) x y (B*sampleCost) (unit p) := by
    refine .allI (.impI ?_)
    simp only [x,y,a,Syn.shift,subst_data,subst_pairT,subst_logData,subst_primeSample,
      subst_unit,subst_sampleCost,LeanProofs.IPRA.PTm.subst_mul,two,one,
      ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero]
    let sh (X : PTm n) := Syn.shift X
    let Δ := Γ.map Fm.shift
    let j : PTm (n+1) := var 0
    let Δ' := lt j (succ (sh m)) :: Δ
    have hq' : Δ ⊢[PRAAx] le one (sh q) := Order.shift_one_le hq
    have hm' : Δ ⊢[PRAAx] le one (sh m) := Order.shift_one_le hm
    have hD' : Δ ⊢[PRAAx] le one (sh den) := Order.shift_one_le hD
    have hi' : Δ ⊢[PRAAx] lt (sh ordinal) (count (sh q)) := by
      simpa only [Δ,sh,Fm.shift,Syn.shift,subst_lt,subst_count] using hi.shift
    have hc' : Δ ⊢[PRAAx] le (phasePrecisionFloor (sh p)) (sh c) := by
      simpa only [Δ,sh,Fm.shift,Syn.shift,subst_le,CharacterRootPhaseCutoffs.subst_phasePrecisionFloor]
        using hc.shift
    have hK' : Δ ⊢[PRAAx] clocks (sh m) (sh K) (sh p) (sh tpos) (sh tneg) (sh den) := by
      simpa only [Δ,sh,Fm.shift,Syn.shift,subst_clocks] using hK.shift
    have hB' : Δ ⊢[PRAAx] le (sh m) (unit (sh B)) := by
      simpa only [Δ,sh,Fm.shift,Syn.shift,subst_le,subst_unit] using hB.shift
    have live : Δ' ⊢[PRAAx] lt j (succ (sh m)) := Prf.hyp0
    have near := conv_row_estimate (sh q) (sh ordinal) (sh c) (sh l) (sh K) (sh p)
      (sh tpos) (sh tneg) (sh den) (sh m) j (sh B) hq'.wk hi'.wk hm'.wk hD'.wk hc'.wk hK'.wk live hB'.wk
    have left := body_at (Γ := Δ') (sh q) (sh ordinal) (sh c) (sh l) (sh K) (sh p)
      (sh tpos) (sh tneg) (sh den) (sh m) j
    have right := (multiply_body_at (Γ := Δ') logBody
      (primeSample (sh q) (sh ordinal) (sh c) (sh K) (sh p) (sh m) two one (sh tpos) (sh tneg) (sh den))
      j (logData (sh l) (sh m))).eqTrans (qmul_congr (.eqRefl _) (log_body_at (sh l) (sh m) j))
    exact distance_congr left.eqSymm right.eqSymm (.eqRefl _) (.eqRefl _) near
  exact distance_congr (.eqRefl _) (sum_multiply logBody a (succ m) (logData l m)) (.eqRefl _) (.eqRefl _)
    (sum_distance body (multiplyBody logBody) (succ m) x y (B*sampleCost) (unit p) (unit_positive p) rows)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPrimePowerConvolution
