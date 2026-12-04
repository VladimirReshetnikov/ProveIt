import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Mercator.CountedDiskMercatorSum
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalLogDerivativePolynomial
import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianPowers.GaussianRationalParityPower

/-! # Exact derivative of the stored finite Mercator polynomial -/

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskMercatorDerivative

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianRationalHorner (qzero qadd qmul qmul_canonical)
open GaussianRationalPolynomialBuffers (added zeros subst_added subst_zeros added_lookup zeros_lookup pad_leading)
open GaussianRationalMonicReconstruction (monus_le_left)
open GaussianRationalMonicReduction (constant subst_constant)
open GaussianRationalCoefficientScaling (scaled scaled_lookup subst_scaled)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_left qmul_zero_right qzero_add)
open GaussianRationalReciprocal (power powerF power_succ)
open GaussianRationalMetric (qnegative subst_qnegative)
open GaussianRationalPowerAlgebra (power_product qmul_commutative qmul_shuffle)
open GaussianReciprocalHorner (qmul_associative)
open GaussianRationalNaturalScale (naturalPoint natScale_as_product natural_point_zero)
open GaussianRationalEulerCoefficients (parityPoint logarithm_weight_cancel)
open GaussianRationalOrbitMoments (powerBody powerSum)
open GaussianRationalFiniteSum (sum multiplyBody subst_sum termsEqual)
open GaussianInverseBinomialRows (pairAddBody pair_add_at pair_sum_add)
open RetainedHorizontalLogDerivativePolynomial (subst_derivativeTerm)
open GaussianBalancedRadiusSyntax (coefficient)
open CountedDiskMercatorSum (polynomial polynomial_zero polynomial_succ seriesData subst_polynomial subst_seriesData)
open RetainedHorizontalLogDerivativePolynomial
  (derivative derivativeTerm derivativeBody derivativeData derivative_at subst_derivativeData)
open CountedDiskMercatorPolynomial (table)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- A positive exponent cancels the denominator of its original stored
coefficient, leaving a power of the negative affine argument. -/
theorem positive_term (slope d ξ j : PTm n) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] derivativeTerm (table slope d) d ξ (succ j) ≐
      qmul slope (power (qnegative (qmul slope ξ)) j) := by
  let C := GaussianFiniteLogarithmPolynomial.polynomial d
  let c := GaussianFiniteLogarithmPolynomial.coefficient j
  let u := power slope j
  let v := power ξ j
  let m := naturalPoint (succ j)
  let s := parityPoint j
  have h : Γ ⊢[PRAAx] le (succ j) d := hj
  have lookup : Γ ⊢[PRAAx] GaussianBalancedRadiusSyntax.coefficient (table slope d) d (succ j) ≐
      qmul c (power slope (succ j)) :=
    (GaussianRationalPolynomialDilation.dilated_lookup C d slope (monus d (succ j))
      (GaussianRationalMonicReconstruction.monus_le_left _ _)).eqTrans
      (qmul_congr (GaussianFiniteLogarithmPolynomial.polynomial_positive_coefficient d j hj)
        (congrAp2 powerF (GaussianRationalMonicReconstruction.complement d (succ j) h) (.eqRefl _)))
  have cancel : Γ ⊢[PRAAx] qmul c m ≐ s :=
    (qmul_commutative _ _).eqTrans ((natScale_as_product _ _).eqSymm.eqTrans (logarithm_weight_cancel j))
  have rearrange : Γ ⊢[PRAAx] qmul (qmul u slope) v ≐ qmul slope (qmul u v) :=
    (qmul_congr (qmul_commutative _ _) (.eqRefl _)).eqTrans (qmul_associative _ _ _)
  have read : Γ ⊢[PRAAx] derivativeTerm (table slope d) d ξ (succ j) ≐
      qmul (qmul c (qmul u slope)) (qmul m v) :=
    qmul_congr (lookup.eqTrans (qmul_congr (.eqRefl _) (power_succ _ _)))
      (qmul_congr (.eqRefl _) (congrAp2 powerF (pred_succ j) (.eqRefl _)))
  have swap : Γ ⊢[PRAAx] qmul s (qmul slope (qmul u v)) ≐ qmul slope (qmul s (qmul u v)) :=
    (qmul_associative _ _ _).eqSymm.eqTrans
      ((qmul_congr (qmul_commutative _ _) (.eqRefl _)).eqTrans (qmul_associative _ _ _))
  have powerRead : Γ ⊢[PRAAx] qmul s (qmul u v) ≐ power (qnegative (qmul slope ξ)) j :=
    (qmul_congr (.eqRefl _) (power_product slope ξ j).eqSymm).eqTrans
      (GaussianRationalParityPower.negative_power (qmul slope ξ) j).eqSymm
  exact read.eqTrans ((qmul_shuffle _ _ _ _).eqTrans
    ((qmul_congr cancel rearrange).eqTrans (swap.eqTrans (qmul_congr (.eqRefl _) powerRead))))

private theorem constant_term (C d ξ : PTm n) :
    Γ ⊢[PRAAx] derivativeTerm C d ξ zero ≐ qzero :=
  (qmul_congr (.eqRefl _)
    ((qmul_congr natural_point_zero (.eqRefl _)).eqTrans (qmul_zero_left _))).eqTrans (qmul_zero_right _)

/-- The derivative evaluator used by the contour bound reads exactly the
truncated geometric sum of each stored dilated Mercator polynomial. -/
theorem derivative_table (slope d ξ : PTm n) :
    Γ ⊢[PRAAx] derivative (table slope d) d ξ ≐
      qmul slope (powerSum (qnegative (qmul slope ξ)) d) := by
  let C := table slope d
  let a := qnegative (qmul slope ξ)
  let t := shiftBody derivativeBody
  let u := multiplyBody powerBody
  have terms : Γ ⊢[PRAAx] GaussianRationalFiniteSum.termsEqual t u d (derivativeData C d ξ) (pairT slope a) := by
    refine .allI (.impI ?_)
    let Δ := lt (var 0) (Syn.shift d) :: Γ.map Fm.shift
    let S := Syn.shift slope
    let D := Syn.shift d
    let Z := Syn.shift ξ
    let j : PTm (n+1) := var 0
    have left := (derivative_at (Γ := Δ) (table S D) D Z (succ j)).eqTrans
      (positive_term S D Z j Prf.hyp0)
    have atPower : inst2 powerBody j (qnegative (qmul S Z)) = power (qnegative (qmul S Z)) j := by
      simp [powerBody, inst2]
    have right := GaussianRationalFiniteSum.multiply_body_at (Γ := Δ) powerBody S j (qnegative (qmul S Z))
    rw [atPower] at right
    simpa only [C, a, t, u, Δ, S, D, Z, j, Syn.shift, subst_derivativeData,
      GaussianRationalPolynomialDilation.subst_dilated, GaussianFiniteLogarithmPolynomial.subst_polynomial, table,
      subst_pairT, subst_qnegative, GaussianRationalHorner.subst_qmul, inst2_shiftBody] using left.eqTrans right.eqSymm
  have value := (GaussianRationalFiniteSum.sum_congr_bounded t u d (derivativeData C d ξ) _ terms).eqTrans
    (GaussianRationalFiniteSum.sum_multiply powerBody slope d a)
  exact (GaussianRationalFiniteSum.sum_shift_first derivativeBody d (derivativeData C d ξ)).eqTrans
    ((GaussianRationalSyntheticDivision.qadd_congr
      ((derivative_at C d ξ zero).eqTrans (constant_term C d ξ)) value).eqTrans
      (qzero_add _ (qmul_canonical _ _)))

private theorem derivative_congr {P Q : PTm n} (d ξ : PTm n) (h : Γ ⊢[PRAAx] P ≐ Q) :
    Γ ⊢[PRAAx] derivative P d ξ ≐ derivative Q d ξ := by
  apply GaussianRationalFiniteSum.sum_index_congr derivativeBody (.eqRefl _)
  ipra_congr (derivativeData (var 0) (var 1) (var 2) : PTm 3) with [h, .eqRefl d, .eqRefl ξ]

private theorem derivative_zero_table (d ξ : PTm n) :
    Γ ⊢[PRAAx] derivative (zeros (succ d)) d ξ ≐ qzero := by
  let C := zeros (succ d)
  have hz : Γ ⊢[PRAAx] termsEqual derivativeBody qzero (succ d) (derivativeData C d ξ) zero := by
    refine .allI (.impI ?_)
    let j : PTm (n+1) := var 0
    let D := Syn.shift d
    let Δ := lt j (succ D) :: Γ.map Fm.shift
    have lookup : Δ ⊢[PRAAx] coefficient (zeros (succ D)) D j ≐ qzero :=
      zeros_lookup _ _ ((succ_monus_succ _ _).eqTrans (monus_le_left _ _))
    have term := (derivative_at (Γ := Δ) (zeros (succ D)) D (Syn.shift ξ) j).eqTrans
      ((qmul_congr lookup (.eqRefl _)).eqTrans (qmul_zero_left _))
    simpa only [j, D, Δ, C, Syn.shift, inst2, subst_derivativeData, subst_zeros,
      PTm.subst_succ, GaussianRationalHorner.subst_qzero] using term
  exact (GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ hz).eqTrans (GaussianRationalPolynomialProduct.constant_zero_sum _ _)

theorem derivative_add (P Q d ξ : PTm n) :
    Γ ⊢[PRAAx] derivative (added P Q (succ d)) d ξ ≐ qadd (derivative P d ξ) (derivative Q d ξ) := by
  let C := added P Q (succ d)
  let t := pairAddBody derivativeBody derivativeBody
  let X := derivativeData P d ξ
  let Y := derivativeData Q d ξ
  have row : Γ ⊢[PRAAx] termsEqual derivativeBody t (succ d) (derivativeData C d ξ) (pairT X Y) := by
    refine .allI (.impI ?_)
    let j : PTm (n+1) := var 0
    let A := Syn.shift P
    let B := Syn.shift Q
    let D := Syn.shift d
    let z := Syn.shift ξ
    let Δ := lt j (succ D) :: Γ.map Fm.shift
    let M := derivativeData A D z
    let N := derivativeData B D z
    have lookup : Δ ⊢[PRAAx] coefficient (added A B (succ D)) D j ≐
        qadd (coefficient A D j) (coefficient B D j) :=
      added_lookup _ _ _ _ ((succ_monus_succ _ _).eqTrans (monus_le_left _ _))
    let a := coefficient A D j
    let b := coefficient B D j
    let x := qmul (naturalPoint j) (power z (pred j))
    have distribute : Δ ⊢[PRAAx] qmul (qadd a b) x ≐ qadd (qmul a x) (qmul b x) :=
      (qmul_commutative _ _).eqTrans ((GaussianRationalCoefficientScaling.qmul_add _ _ _).eqTrans
        (GaussianRationalSyntheticDivision.qadd_congr (qmul_commutative _ _) (qmul_commutative _ _)))
    have left := (derivative_at (Γ := Δ) (added A B (succ D)) D z j).eqTrans
      ((qmul_congr lookup (.eqRefl x)).eqTrans distribute)
    have right := (pair_add_at (Γ := Δ) derivativeBody derivativeBody j M N).eqTrans
      (GaussianRationalSyntheticDivision.qadd_congr (derivative_at A D z j) (derivative_at B D z j))
    simpa only [C, t, X, Y, j, A, B, D, z, Δ, M, N, Syn.shift, subst_derivativeData, subst_pairT,
      subst_added, PTm.subst_succ] using left.eqTrans right.eqSymm
  exact (GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ row).eqTrans
    (pair_sum_add derivativeBody derivativeBody (succ d) X Y)

/-- The descending table of a scalar constant has zero derivative. -/
theorem derivative_constant (c d ξ : PTm n) :
    Γ ⊢[PRAAx] derivative (constant c (succ d)) d ξ ≐ qzero := by
  let C := constant c (succ d)
  let t := shiftBody derivativeBody
  have hz : Γ ⊢[PRAAx] termsEqual t qzero d (derivativeData C d ξ) zero := by
    refine .allI (.impI ?_)
    let i : PTm (n+1) := var 0
    let D := Syn.shift d
    let A := Syn.shift c
    let Z := Syn.shift ξ
    let Δ := lt i (Syn.shift d) :: Γ.map Fm.shift
    have hi : Δ ⊢[PRAAx] lt (monus D (succ i)) (pred (succ D)) :=
      lt_congr (.eqRefl _) (pred_succ D).eqSymm (Common.monus_succ_lt D i Prf.hyp0)
    have ck : Δ ⊢[PRAAx] coefficient (constant A (succ D)) D (succ i) ≐ qzero :=
      pad_leading _ _ _ hi
    have term := (derivative_at (Γ := Δ) (constant A (succ D)) D Z (succ i)).eqTrans
      ((qmul_congr ck (.eqRefl _)).eqTrans (qmul_zero_left _))
    rw [← inst2_shiftBody] at term
    simpa only [i, D, A, Z, Δ, C, t, Syn.shift, subst_derivativeData, subst_constant, PTm.subst_succ,
      inst2, GaussianRationalHorner.subst_qzero] using term
  have positive := (GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ hz).eqTrans
    (GaussianRationalPolynomialProduct.constant_zero_sum _ _)
  exact (GaussianRationalFiniteSum.sum_shift_first derivativeBody d (derivativeData C d ξ)).eqTrans
    ((GaussianRationalSyntheticDivision.qadd_congr
      ((derivative_at C d ξ zero).eqTrans (constant_term C d ξ)) positive).eqTrans
      (qzero_add qzero GaussianRationalSyntheticDivision.qzero_canonical))

/-- Multiplying every stored coefficient by a scalar multiplies the
same derivative sum by that scalar. -/
theorem derivative_scaled (P s d ξ : PTm n) (hP : Γ ⊢[PRAAx] length P ≐ succ d) :
    Γ ⊢[PRAAx] derivative (scaled P s) d ξ ≐ qmul s (derivative P d ξ) := by
  let C := scaled P s
  let t := multiplyBody derivativeBody
  let X := derivativeData P d ξ
  have rows : Γ ⊢[PRAAx] termsEqual derivativeBody t (succ d) (derivativeData C d ξ) (pairT s X) := by
    refine .allI (.impI ?_)
    let j : PTm (n+1) := var 0
    let A := Syn.shift P
    let a := Syn.shift s
    let D := Syn.shift d
    let z := Syn.shift ξ
    let Δ := lt j (succ D) :: Γ.map Fm.shift
    have len : Δ ⊢[PRAAx] length A ≐ succ D := by
      simpa only [A, D, Fm.shift, Syn.shift, Fm.subst_eq, subst_length, PTm.subst_succ] using hP.shift.wk
    have valid : Δ ⊢[PRAAx] lt (monus D j) (length A) :=
      lt_congr (.eqRefl _) len.eqSymm ((succ_monus_succ _ _).eqTrans (monus_le_left _ _))
    have lookup : Δ ⊢[PRAAx] coefficient (scaled A a) D j ≐ qmul a (coefficient A D j) :=
      scaled_lookup _ _ _ valid
    have left := (derivative_at (Γ := Δ) (scaled A a) D z j).eqTrans
      ((qmul_congr lookup (.eqRefl _)).eqTrans (qmul_associative _ _ _))
    have right := (GaussianRationalFiniteSum.multiply_body_at (Γ := Δ) derivativeBody a j (derivativeData A D z)).eqTrans
      (qmul_congr (.eqRefl _) (derivative_at A D z j))
    simpa only [C, t, X, j, A, a, D, z, Δ, Syn.shift, subst_derivativeData, subst_pairT, subst_scaled, PTm.subst_succ]
      using left.eqTrans right.eqSymm
  exact (GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ rows).eqTrans
    (GaussianRationalFiniteSum.sum_multiply derivativeBody s (succ d) X)

def factorTerm (slope d ξ : PTm n) : PTm n := qmul slope (powerSum (qnegative (qmul slope ξ)) d)
ipra_subst factorTerm [GaussianRationalOrbitMoments.subst_powerSum]

def factorBody : PTm 2 := factorTerm (entry (fstT (var 1)) (var 0))
  (fstT (sndT (var 1))) (sndT (sndT (var 1)))

theorem factor_at (S d ξ i : PTm n) :
    Γ ⊢[PRAAx] inst2 factorBody i (seriesData S d ξ) ≐ factorTerm (entry S i) d ξ := by
  simp only [factorBody, inst2, subst_factorTerm, subst_entry, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  unfold seriesData
  let t := snd_pair (Γ := Γ) S (pairT d ξ)
  ipra_congr (factorTerm (entry (var 0) (var 1)) (var 2) (var 3) : PTm 4)
    with [fst_pair _ _, .eqRefl i, t.fstE, t.sndE]

def factorSum (S N d ξ : PTm n) : PTm n := sum factorBody N (seriesData S d ξ)
ipra_subst factorSum

ipra_subst derivative
private def derivativeLaw (S N d ξ : PTm n) : Fm PTm n :=
  derivative (polynomial S N d) d ξ ≐ factorSum S N d ξ
ipra_subst derivativeLaw

private theorem derivative_law_zero (S d ξ : PTm n) : Γ ⊢[PRAAx] derivativeLaw S zero d ξ :=
  (derivative_congr _ _ (polynomial_zero S d)).eqTrans
    ((derivative_zero_table d ξ).eqTrans (GaussianRationalFiniteSum.sum_zero _ _).eqSymm)

private theorem derivative_law_succ (S N d ξ : PTm n) (ih : Γ ⊢[PRAAx] derivativeLaw S N d ξ) :
    Γ ⊢[PRAAx] derivativeLaw S (succ N) d ξ :=
  (derivative_congr _ _ (polynomial_succ S N d)).eqTrans
    ((derivative_add _ _ _ _).eqTrans
      ((GaussianRationalSyntheticDivision.qadd_congr ih
        ((derivative_table _ _ _).eqTrans (factor_at S d ξ N).eqSymm)).eqTrans
        (GaussianRationalFiniteSum.sum_succ _ _ _).eqSymm))

/-- The same contour derivative evaluator sums the finite geometric
derivatives of all computed factors at the common degree. -/
theorem derivative_polynomial (S N d ξ : PTm n) :
    Γ ⊢[PRAAx] derivative (polynomial S N d) d ξ ≐ factorSum S N d ξ := by
  have all : Γ ⊢[PRAAx] .all (derivativeLaw (Syn.shift S) (var 0) (Syn.shift d) (Syn.shift ξ)) := by
    ipra_qfind [subst_derivativeLaw]
    · exact derivative_law_zero S d ξ
    · exact derivative_law_succ _ _ _ _ Prf.hyp0
  change Γ ⊢[PRAAx] derivativeLaw S N d ξ
  simpa only [subst_derivativeLaw, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using all.allE N

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskMercatorDerivative
