import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalLogDerivativeCoefficients
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.GaussianRationalSingleSlotSum

/-! Exact evaluation of the one surviving orbit frequency. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalLogDerivativeDiagonal

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qmul qzero qmul_canonical subst_qmul subst_qzero)
open GaussianRationalReciprocal (power subst_power)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_right)
open GaussianRationalSingleSlotSum (slot slotBody slotSum slot_at slot_hit slot_miss sum_slot subst_slot)
open GaussianRationalLowCoefficientConvolution (exponentCoefficient subst_exponentCoefficient)
open GaussianRationalNaturalScale (naturalPoint subst_naturalPoint natScale_as_product)
open GaussianRationalRiemannRefinement (constantBody constant_entry constant_sum)
open RetainedHorizontalLogDerivativeCoefficients (squareTable square_low_coefficient subst_squareTable)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def data (d z c j N : PTm n) : PTm n := pairT d (pairT z (pairT c (pairT j N)))
ipra_subst data

def rowTerm (d z c j N e : PTm n) : PTm n :=
  qmul (qmul c (qmul (exponentCoefficient (squareTable d) (d+d) e) (power z e)))
    (slot (succ e) j (naturalPoint N))
ipra_subst rowTerm

def body : PTm 2 :=
  rowTerm (fstT (var 1)) (fstT (sndT (var 1))) (fstT (sndT (sndT (var 1))))
    (fstT (sndT (sndT (sndT (var 1))))) (sndT (sndT (sndT (sndT (var 1))))) (var 0)

theorem body_at (d z c j N e : PTm n) :
    Γ ⊢[PRAAx] inst2 body e (data d z c j N) ≐ rowTerm d z c j N e := by
  simp only [body, data, inst2, subst_rowTerm, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  let right := snd_pair (Γ := Γ) d (pairT z (pairT c (pairT j N)))
  ipra_congr (rowTerm (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
    with [fst_pair _ _, right.fstE, right.sndE.fstE, right.sndE.sndE.fstE, right.sndE.sndE.sndE, .eqRefl e]

def target (z c j N : PTm n) : PTm n :=
  qmul (qmul c (qmul (naturalPoint j) (power z (pred j)))) (naturalPoint N)
ipra_subst target

private theorem term_by_slot (d z c j N e : PTm n)
    (hj : Γ ⊢[PRAAx] le one j) (hd : Γ ⊢[PRAAx] le j (succ d)) :
    Γ ⊢[PRAAx] rowTerm d z c j N e ≐ slot e (pred j) (target z c j N) := by
  let k := pred j
  let Y := naturalPoint N
  let U := target z c j N
  have pos : Γ ⊢[PRAAx] j ≐ succ k := Common.pos_of_one_le hj
  have hk : Γ ⊢[PRAAx] lt k (succ d) := le_congr pos (.eqRefl _) hd
  refine .orE (eq_or_ne e k) ?_ ?_
  · let Δ := (e ≐ k) :: Γ
    have he : Δ ⊢[PRAAx] e ≐ k := Prf.hyp0
    have eq : Δ ⊢[PRAAx] succ e ≐ j := (congrSucc he).eqTrans pos.wk.eqSymm
    have bound := Order.le_of_lt_succ (lt_congr he.eqSymm (.eqRefl _) hk.wk)
    have coefficient := square_low_coefficient d e bound
    have readN : Δ ⊢[PRAAx] naturalPoint (succ e) ≐ naturalPoint j := by
      ipra_congr (naturalPoint (var 0) : PTm 1) with [eq]
    have readP : Δ ⊢[PRAAx] power z e ≐ power z k := by
      ipra_congr (power (var 0) (var 1) : PTm 2) with [.eqRefl z, he]
    exact (qmul_congr (qmul_congr (.eqRefl _) (qmul_congr (coefficient.eqTrans readN) readP))
      (slot_hit (succ e) j Y eq)).eqTrans (slot_hit e k U he).eqSymm
  · let Δ := neg (e ≐ k) :: Γ
    have neq : Δ ⊢[PRAAx] neg (succ e ≐ j) :=
      .impI (.impE Prf.hyp1 (succ_inj (Prf.hyp0.eqTrans pos.wk.wk)))
    exact (qmul_congr (.eqRefl _) (slot_miss (succ e) j Y neq)).eqTrans
      ((qmul_zero_right _).eqTrans (slot_miss e k U Prf.hyp0).eqSymm)

/-- The matching kernel degree is (j-1), with exactly (j) copies
of the surviving (z^{j-1}) monomial. -/
theorem diagonal_sum (d z c j N : PTm n)
    (hj : Γ ⊢[PRAAx] le one j) (hd : Γ ⊢[PRAAx] le j (succ d)) :
    Γ ⊢[PRAAx] GaussianRationalFiniteSum.sum body (succ (d+d)) (data d z c j N) ≐ target z c j N := by
  let k := pred j
  let U := target z c j N
  let M := succ (d+d)
  have pos : Γ ⊢[PRAAx] j ≐ succ k := Common.pos_of_one_le hj
  have hkd : Γ ⊢[PRAAx] lt k (succ d) := le_congr pos (.eqRefl _) hd
  have hk : Γ ⊢[PRAAx] lt k M :=
    lt_of_lt_of_le hkd (Order.succ_le_succ (le_add_right d d))
  have read : Γ ⊢[PRAAx] GaussianRationalFiniteSum.sum body M (data d z c j N) ≐ slotSum k M U := by
    refine GaussianRationalFiniteSum.sum_congr_bounded body slotBody M _ _ (.allI (.impI ?_))
    let Δ := lt (var 0) (Syn.shift M) :: Γ.map Fm.shift
    let D := Syn.shift d
    let Z := Syn.shift z
    let C := Syn.shift c
    let J := Syn.shift j
    let Q := Syn.shift N
    let i : PTm (n+1) := var 0
    have hJ : Δ ⊢[PRAAx] le one J := by
      simpa only [J, Fm.shift, Syn.shift, subst_le, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
        using hj.shift.wk
    have hD : Δ ⊢[PRAAx] le J (succ D) := by
      simpa only [D, J, Fm.shift, Syn.shift, subst_le, ConciseIPRA.PTm.subst_succ] using hd.shift.wk
    simpa only [Δ, D, Z, C, J, Q, i, k, U, Syn.shift, PTm.subst_pred, subst_pairT,
      subst_data, subst_target] using
      ((body_at (Γ := Δ) D Z C J Q i).eqTrans
        ((term_by_slot D Z C J Q i hJ hD).eqTrans
          (slot_at (pred J) i (target Z C J Q)).eqSymm))
  exact read.eqTrans (sum_slot k M U (qmul_canonical _ _) hk)

/-- A constant boundary coefficient has no matching derivative frequency. -/
theorem constant_diagonal_zero (d z c N : PTm n) :
    Γ ⊢[PRAAx] GaussianRationalFiniteSum.sum body (succ (d+d)) (data d z c zero N) ≐ qzero := by
  let M := succ (d+d)
  have read : Γ ⊢[PRAAx] GaussianRationalFiniteSum.sum body M (data d z c zero N) ≐
      GaussianRationalFiniteSum.sum constantBody M qzero := by
    refine GaussianRationalFiniteSum.sum_congr_bounded body constantBody M _ _ (.allI (.impI ?_))
    let Δ := lt (var 0) (Syn.shift M) :: Γ.map Fm.shift
    let i : PTm (n+1) := var 0
    let Q := Syn.shift N
    have unequal : Δ ⊢[PRAAx] neg (succ i ≐ zero) := .impI (succ_ne_zero Prf.hyp0)
    have term : Δ ⊢[PRAAx] rowTerm (Syn.shift d) (Syn.shift z) (Syn.shift c) zero Q i ≐ qzero :=
      (qmul_congr (.eqRefl _) (slot_miss (succ i) zero (naturalPoint Q) unequal)).eqTrans
        (qmul_zero_right _)
    simpa only [Δ, i, Q, Syn.shift, subst_data, subst_qzero, constant_entry, ConciseIPRA.PTm.subst_zero] using
      (body_at (Γ := Δ) (Syn.shift d) (Syn.shift z) (Syn.shift c) zero Q i).eqTrans term
  exact read.eqTrans ((constant_sum qzero M).eqTrans
    ((natScale_as_product M qzero).eqTrans (qmul_zero_right _)))

/-- Normalizing the orbit count leaves the usual derivative monomial. -/
theorem normalized_target (z c j N : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    let u := qmul c (qmul (naturalPoint j) (power z (pred j)))
    Γ ⊢[PRAAx] qmul (GaussianRationalCoefficientRecursion.inversePoint N) (target z c j N) ≐ u := by
  let u := qmul c (qmul (naturalPoint j) (power z (pred j)))
  let inv := GaussianRationalCoefficientRecursion.inversePoint N
  exact (qmul_congr (.eqRefl inv)
    ((GaussianRationalPowerAlgebra.qmul_commutative u (naturalPoint N)).eqTrans
      (natScale_as_product N u).eqSymm)).eqTrans
    (GaussianRationalCoefficientRecursion.scale_recovery N u hN (qmul_canonical _ _))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalLogDerivativeDiagonal
