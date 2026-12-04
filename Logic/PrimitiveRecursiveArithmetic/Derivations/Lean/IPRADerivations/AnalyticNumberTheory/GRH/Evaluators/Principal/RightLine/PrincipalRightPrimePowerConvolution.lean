import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.RightLine.PrincipalRightUnitArithmetic
import IPRADerivations.AnalyticNumberTheory.GRH.Euler.PrimePowers.RetainedPrimePowerConvolutionClock

/-! # The principal prime-power convolution on the original divisor clock -/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRightPrimePowerConvolution

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.DivisorCases (divisor_orE)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (eq_of_dvd' dvd_le')
open LeanProofs.IPRA.Foundations.BoundedFormulas (at1 at1_subst)
open LeanProofs.IPRA.Foundations.BoundedSyntax (pack projections projections_pack subst_pack)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono_same)
open GaussianRationalFiniteSum (sum multiplyBody multiply_body_at sum_multiply)
open GaussianRationalHorner (qmul qzero)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalPowerDifference (distance_refl_zero)
open GaussianRationalRiemannRefinement (termsDistance sum_distance)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_left)
open GaussianRootSchedule (binaryLength binary_length_correct)
open PrincipalRightUnitArithmetic (unitDirichletRow subst_unitDirichletRow unit_dirichlet_row_product)
open RetainedPrimePowerConvolution (clock_at clocks divisorBit divisorLog divisor_log_bound divisor_log_zero
  divisorLogSum logData log_body_at subst_clocks subst_divisorLog subst_logData)
open RetainedPrimePowerConvolutionClock (computedClock computed_clock_valid)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The exact principal raw row at the right contour's real part two. -/
def dirichletRow (q K p tpos tneg den m : PTm n) : PTm n :=
  unitDirichletRow q K p m two one tpos tneg den

ipra_subst dirichletRow [subst_unitDirichletRow,two,one,PTm.subst_succ,PTm.subst_zero]

def convolutionRow (q l K p tpos tneg den m d : PTm n) : PTm n :=
  qmul (divisorLog l m d)
    (qmul (dirichletRow q K p tpos tneg den d) (dirichletRow q K p tpos tneg den (quo m d)))

ipra_subst convolutionRow [subst_divisorLog,subst_dirichletRow,subst_ap2]

private theorem convolution_row_estimate (q l K p tpos tneg den m d B : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hm : Γ ⊢[PRAAx] le one m) (hden : Γ ⊢[PRAAx] le one den)
    (hK : Γ ⊢[PRAAx] clocks m K p tpos tneg den)
    (hd : Γ ⊢[PRAAx] lt d (succ m)) (hB : Γ ⊢[PRAAx] le m (unit B)) :
    Γ ⊢[PRAAx] distanceBounded (convolutionRow q l K p tpos tneg den m d)
      (qmul (dirichletRow q K p tpos tneg den m) (divisorLog l m d)) (B*num 316) (unit p) := by
  let R (u : PTm n) := dirichletRow q K p tpos tneg den u
  let L := divisorLog l m d
  have hp := unit_positive (Γ := Γ) p
  refine divisor_orE (d := d) (N := m) ?_ ?_
  · let Δ := (divisorBit m d ≐ zero) :: Γ
    have hL := divisor_log_zero (Γ := Δ) l m d Prf.hyp0
    have first := (qmul_congr hL (.eqRefl (qmul (R d) (R (quo m d))))).eqTrans (qmul_zero_left _)
    have second := (qmul_commutative (R m) L).eqTrans
      ((qmul_congr hL (.eqRefl (R m))).eqTrans (qmul_zero_left _))
    exact distance_congr first.eqSymm second.eqSymm (.eqRefl _) (.eqRefl _)
      (distance_radius_mono_same hp.wk (zero_le _) (distance_refl_zero qzero (unit p) hp.wk))
  · let Δ := (rem m d ≐ zero) :: (d ≐ succ (pred d)) :: Γ
    have dPos : Δ ⊢[PRAAx] d ≐ succ (pred d) := Prf.hyp1
    have dDiv : Δ ⊢[PRAAx] rem m d ≐ zero := Prf.hyp0
    have dLive : Δ ⊢[PRAAx] le one d := Common.one_le_of_pos dPos
    have dm := dvd_le' dPos dDiv (Common.pos_of_one_le hm.wk.wk)
    have quoLive := LeanProofs.IPRA.AnalyticNumberTheory.BlockCross.one_le_quo dLive dm
    have eq := (eq_of_dvd' dPos dDiv).eqSymm
    have read : Δ ⊢[PRAAx] R (d*quo m d) ≐ R m := by
      ipra_congr (dirichletRow (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) : PTm 7)
        with [.eqRefl q,.eqRefl K,.eqRefl p,.eqRefl tpos,.eqRefl tneg,.eqRefl den,eq]
    have product := unit_dirichlet_row_product q K p d (quo m d) two one tpos tneg den
      hq.wk.wk dLive quoLive (le_refl one) hden.wk.wk (clock_at m K p tpos tneg den d hK.wk.wk hd.wk.wk)
    have hL := divisor_log_bound l m d B (le_trans dm hB.wk.wk)
    exact distance_congr (.eqRefl _) ((qmul_congr (.eqRefl L) read).eqTrans (qmul_commutative L (R m)))
      (.eqRefl _) (.eqRefl _) (distance_mul_left_one hp.wk.wk hL product)

def data (q l K p tpos tneg den m : PTm n) : PTm n := pack ![q,l,K,p,tpos,tneg,den,m]

private def field (j : Fin 8) (x : PTm n) : PTm n := at1 (projections 8 j) x

private theorem subst_field {r : ℕ} (j : Fin 8) (σ : Fin n → PTm r) (x : PTm n) :
    Syn.subst σ (field j x) = field j (Syn.subst σ x) := at1_subst _ _ _

def body : PTm 2 :=
  let x := var 1
  convolutionRow (field 0 x) (field 1 x) (field 2 x) (field 3 x) (field 4 x)
    (field 5 x) (field 6 x) (field 7 x) (var 0)

ipra_subst data [subst_pack]

theorem body_at (q l K p tpos tneg den m d : PTm n) :
    Γ ⊢[PRAAx] inst2 body d (data q l K p tpos tneg den m) ≐ convolutionRow q l K p tpos tneg den m d := by
  let xs : Fin 8 → PTm n := ![q,l,K,p,tpos,tneg,den,m]
  let x := data q l K p tpos tneg den m
  have get (j : Fin 8) : Γ ⊢[PRAAx] field j x ≐ xs j := projections_pack xs j
  simp only [body,inst2,subst_convolutionRow,subst_field,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  have exactRow : Γ ⊢[PRAAx] convolutionRow (field 0 x) (field 1 x) (field 2 x) (field 3 x)
      (field 4 x) (field 5 x) (field 6 x) (field 7 x) d ≐
      convolutionRow (xs 0) (xs 1) (xs 2) (xs 3) (xs 4) (xs 5) (xs 6) (xs 7) d := by
    ipra_congr (convolutionRow (var 0) (var 1) (var 2) (var 3) (var 4)
        (var 5) (var 6) (var 7) (var 8) : PTm 9)
      with [get 0,get 1,get 2,get 3,get 4,get 5,get 6,get 7,.eqRefl _]
  simpa [xs] using exactRow

def convolution (q l K p tpos tneg den m : PTm n) : PTm n :=
  sum body (succ m) (data q l K p tpos tneg den m)

ipra_subst convolution [GaussianRationalFiniteSum.subst_sum,PTm.subst_succ]

/-- The sum over literal divisor indices has the same bulk Dirichlet row as the original principal prefix. -/
theorem convolution_estimate (q l K p tpos tneg den m B : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hm : Γ ⊢[PRAAx] le one m) (hden : Γ ⊢[PRAAx] le one den)
    (hK : Γ ⊢[PRAAx] clocks m K p tpos tneg den) (hB : Γ ⊢[PRAAx] le m (unit B)) :
    Γ ⊢[PRAAx] distanceBounded (convolution q l K p tpos tneg den m)
      (qmul (dirichletRow q K p tpos tneg den m) (divisorLogSum l m))
      (succ m*(B*num 316)) (unit p) := by
  let x := data q l K p tpos tneg den m
  let R := dirichletRow q K p tpos tneg den m
  let y := pairT R (logData l m)
  have rows : Γ ⊢[PRAAx] termsDistance body (multiplyBody RetainedPrimePowerConvolution.logBody) (succ m) x y (B*num 316) (unit p) := by
    refine .allI (.impI ?_)
    simp only [x,y,R,Syn.shift,subst_data,subst_pairT,subst_logData,subst_dirichletRow,
      subst_unit,PTm.subst_mul,PTm.subst_num,PTm.subst_succ]
    let s (X : PTm n) := Syn.shift X
    let Δ := Γ.map Fm.shift
    let d : PTm (n+1) := var 0
    let Δ' := lt d (succ (s m)) :: Δ
    have hq' : Δ ⊢[PRAAx] le one (s q) := Order.shift_one_le hq
    have hm' : Δ ⊢[PRAAx] le one (s m) := Order.shift_one_le hm
    have hden' : Δ ⊢[PRAAx] le one (s den) := Order.shift_one_le hden
    have hK' : Δ ⊢[PRAAx] clocks (s m) (s K) (s p) (s tpos) (s tneg) (s den) := by
      simpa only [Δ,s,Fm.shift,Syn.shift,subst_clocks] using hK.shift
    have hB' : Δ ⊢[PRAAx] le (s m) (unit (s B)) := by
      simpa only [Δ,s,Fm.shift,Syn.shift,subst_le,subst_unit] using hB.shift
    have near := convolution_row_estimate (s q) (s l) (s K) (s p) (s tpos) (s tneg) (s den) (s m) d (s B)
      hq'.wk hm'.wk hden'.wk hK'.wk Prf.hyp0 hB'.wk
    have left := body_at (Γ := Δ') (s q) (s l) (s K) (s p) (s tpos) (s tneg) (s den) (s m) d
    have right := (multiply_body_at (Γ := Δ') RetainedPrimePowerConvolution.logBody (dirichletRow (s q) (s K) (s p) (s tpos) (s tneg) (s den) (s m))
      d (logData (s l) (s m))).eqTrans (qmul_congr (.eqRefl _) (log_body_at (s l) (s m) d))
    exact distance_congr left.eqSymm right.eqSymm (.eqRefl _) (.eqRefl _) near
  exact distance_congr (.eqRefl _) (sum_multiply RetainedPrimePowerConvolution.logBody R (succ m) (logData l m)) (.eqRefl _) (.eqRefl _)
    (sum_distance body (multiplyBody RetainedPrimePowerConvolution.logBody) (succ m) x y (B*num 316) (unit p) (unit_positive p) rows)

theorem convolution_at_computed_clock (q l p tpos tneg den m : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hm : Γ ⊢[PRAAx] le one m) (hden : Γ ⊢[PRAAx] le one den) :
    let K := computedClock p m tpos tneg den
    Γ ⊢[PRAAx] distanceBounded (convolution q l K p tpos tneg den m)
      (qmul (dirichletRow q K p tpos tneg den m) (divisorLogSum l m))
      (succ m*(binaryLength m*num 316)) (unit p) :=
  convolution_estimate q l _ p tpos tneg den m _ hq hm hden
    (computed_clock_valid p m tpos tneg den) (binary_length_correct m).andE₁

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRightPrimePowerConvolution
