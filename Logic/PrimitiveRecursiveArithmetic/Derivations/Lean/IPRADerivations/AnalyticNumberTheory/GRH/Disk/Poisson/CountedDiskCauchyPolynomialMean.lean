import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Poisson.CountedDiskCauchyKernel
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.GaussianRationalFubini
import IPRADerivations.Analysis.Polynomials.Elimination.Bivariate.Gaussian.GaussianBivariatePowerExpansion

/-! # The exact polynomial fold of the finite Cauchy kernel -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskCauchyPolynomialMean

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr length subst_length)
open GaussianRationalHorner (qmul subst_qmul evaluate subst_evaluate)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianReciprocalHorner (qmul_associative)
open GaussianRationalCoefficientRecursion (inversePoint subst_inversePoint)
open GaussianRationalFiniteSum (sum multiplyBody multiply_body_at sum_multiply)
open GaussianRationalFubini
  (row column rowBody columnBody rowFirst columnFirst rowSumBody columnSumBody
    row_entry column_entry row_sum_at column_sum_at)
open GaussianRationalPowerExpansion (termBody term_body_at)
open GaussianOffDominantTerms (term subst_term term_congr)
open GaussianBalancedRadiusSyntax (coefficient subst_coefficient)
open GaussianBivariatePowerExpansion (powerSum evaluate_power_sum)
open GaussianRationalReciprocal (power subst_power)
open CountedDiskPoissonGeometricMean (gridData evaluation_at)
open CountedDiskPoissonGeometricError (geometricMean samples sampleCount)
open CountedDiskCauchyKernel (subst_weight)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The query data holds the evaluation point and the truncation length. -/
def weight (ξ v : PTm n) : PTm n :=
  CountedDiskCauchyKernel.weight (fstT v) ξ (sndT v)
ipra_subst weight [CountedDiskCauchyKernel.subst_weight]

def actualBody : PTm 2 :=
  qmul (power (entry (fstT (var 1)) (var 0)) (sndT (sndT (var 1))))
    (weight (entry (fstT (var 1)) (var 0)) (fstT (sndT (var 1))))

theorem actual_at (S v e i : PTm n) :
    Γ ⊢[PRAAx] inst2 actualBody i (gridData S v e) ≐
      qmul (power (entry S i) e) (weight (entry S i) v) := by
  simp only [actualBody,inst2,subst_qmul,subst_power,subst_weight,subst_entry,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  let tails := snd_pair (Γ := Γ) S (pairT v e)
  let root := entry_congr (fst_pair (Γ := Γ) S (pairT v e)) (.eqRefl i)
  unfold gridData
  ipra_congr (qmul (power (var 0) (var 1)) (weight (var 0) (var 2)) : PTm 3)
    with [root,tails.sndE,tails.fstE]

def momentMean (S v m e : PTm n) : PTm n :=
  qmul (inversePoint m) (sum actualBody m (gridData S v e))
ipra_subst momentMean [CountedDiskPoissonGeometricMean.subst_gridData]

/-- The columns of the polynomial fold are the original mixed orbit means. -/
theorem moment_geometric (a T w e K : PTm n) :
    Γ ⊢[PRAAx] momentMean (samples a T) (pairT w K) (sampleCount a) e ≐ geometricMean a T w e K := by
  let S := samples a T
  let m := sampleCount a
  have read : Γ ⊢[PRAAx] sum actualBody m (gridData S (pairT w K) e) ≐
      sum CountedDiskPoissonGeometricMean.evaluationBody m (pairT K (gridData S w e)) := by
    refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
    let Δ := lt (var 0) (Syn.shift m) :: Γ.map Fm.shift
    let U := Syn.shift S
    let W := Syn.shift w
    let E := Syn.shift e
    let J := Syn.shift K
    let z := entry U (var 0)
    have h : Δ ⊢[PRAAx] weight z (pairT W J) ≐ CountedDiskCauchyKernel.weight W z J := by
      unfold weight
      ipra_congr (CountedDiskCauchyKernel.weight (var 0) (var 1) (var 2) : PTm 3)
        with [fst_pair _ _, .eqRefl _, snd_pair _ _]
    have lhs := (actual_at (Γ := Δ) U (pairT W J) E (var 0)).eqTrans (qmul_congr (.eqRefl _) h)
    have rhs := CountedDiskPoissonGeometricMean.evaluation_at (Γ := Δ) U W E J (var 0)
    simpa only [Δ,U,W,E,J,z,Syn.shift,subst_pairT,CountedDiskPoissonGeometricMean.subst_gridData] using
      lhs.eqTrans rhs.eqSymm
  exact qmul_congr (.eqRefl _) read

def data (C d S v : PTm n) : PTm n := pairT C (pairT d (pairT S v))
ipra_subst data

def body : PTm 3 :=
  qmul (weight (entry (fstT (sndT (sndT (var 2)))) (var 0)) (sndT (sndT (sndT (var 2)))))
    (term (fstT (var 2)) (fstT (sndT (var 2)))
      (entry (fstT (sndT (sndT (var 2)))) (var 0)) (var 1))

private theorem body_at (C d S v i j : PTm n) : Γ ⊢[PRAAx]
    inst3 body i j (data C d S v) ≐ qmul (weight (entry S i) v) (term C d (entry S i) j) := by
  simp only [body, data, inst3, subst_qmul, subst_weight, subst_term, subst_entry, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  let rest := snd_pair (Γ := Γ) C (pairT d (pairT S v))
  let sv := rest.sndE
  have atPoint := entry_congr sv.fstE (.eqRefl i)
  have w : Γ ⊢[PRAAx] weight (entry (fstT (sndT (sndT (data C d S v)))) i)
      (sndT (sndT (sndT (data C d S v)))) ≐ weight (entry S i) v := by
    unfold data
    ipra_congr (weight (var 0) (var 1) : PTm 2) with [atPoint, sv.sndE]
  exact qmul_congr w (term_congr (fst_pair _ _) rest.fstE atPoint (.eqRefl j))

private theorem row_sum (C d S v i : PTm n) : Γ ⊢[PRAAx]
    row body i (succ d) (data C d S v) ≐
      qmul (weight (entry S i) v) (powerSum C d (entry S i)) := by
  let z := entry S i
  let w := weight z v
  let x := GaussianRationalPowerExpansion.data C d z
  have read : Γ ⊢[PRAAx] row body i (succ d) (data C d S v) ≐ sum (multiplyBody termBody) (succ d) (pairT w x) := by
    refine GaussianRationalFiniteSum.sum_congr_bounded (rowBody body) (multiplyBody termBody) (succ d)
      (pairT i (data C d S v)) (pairT w x) (.allI (.impI ?_))
    let Δ := lt (var 0) (Syn.shift (succ d)) :: Γ.map Fm.shift
    let A := Syn.shift C
    let D := Syn.shift d
    let T := Syn.shift S
    let V := Syn.shift v
    let I := Syn.shift i
    let Z := entry T I
    let W := weight Z V
    let X := GaussianRationalPowerExpansion.data A D Z
    have lhs : Δ ⊢[PRAAx] inst2 (rowBody body) (var 0) (pairT I (data A D T V)) ≐
        qmul W (term A D Z (var 0)) :=
      (row_entry body I (var 0) _).eqTrans (body_at A D T V I (var 0))
    have rhs : Δ ⊢[PRAAx] inst2 (multiplyBody termBody) (var 0) (pairT W X) ≐ qmul W (term A D Z (var 0)) :=
      (multiply_body_at termBody W (var 0) X).eqTrans
        (qmul_congr (.eqRefl _) (term_body_at A D Z (var 0)))
    simpa only [Δ, z, w, x, A, D, T, V, I, Z, W, X, Syn.shift, subst_pairT, subst_entry, subst_data,
      subst_weight, GaussianRationalPowerExpansion.subst_data] using lhs.eqTrans rhs.eqSymm
  exact read.eqTrans (sum_multiply termBody w (succ d) x)

private theorem swap_factors (a b c : PTm n) : Γ ⊢[PRAAx] qmul a (qmul b c) ≐ qmul b (qmul a c) :=
  (qmul_associative a b c).eqSymm.eqTrans
    ((qmul_congr (qmul_commutative a b) (.eqRefl c)).eqTrans (qmul_associative b a c))

private theorem column_sum (C d S v m j : PTm n) : Γ ⊢[PRAAx]
    column body j m (data C d S v) ≐
      qmul (coefficient C d j) (sum actualBody m (gridData S v j)) := by
  let c := coefficient C d j
  let x := gridData S v j
  have read : Γ ⊢[PRAAx] column body j m (data C d S v) ≐ sum (multiplyBody actualBody) m (pairT c x) := by
    refine GaussianRationalFiniteSum.sum_congr_bounded (columnBody body) (multiplyBody actualBody) m
      (pairT j (data C d S v)) (pairT c x) (.allI (.impI ?_))
    let Δ := lt (var 0) (Syn.shift m) :: Γ.map Fm.shift
    let A := Syn.shift C
    let D := Syn.shift d
    let T := Syn.shift S
    let V := Syn.shift v
    let J := Syn.shift j
    let P := coefficient A D J
    let Z := entry T (var 0)
    let W := weight Z V
    let Q := GaussianRationalReciprocal.power Z J
    have reorder : Δ ⊢[PRAAx] qmul W (term A D Z J) ≐ qmul P (qmul Q W) :=
      (swap_factors W P Q).eqTrans (qmul_congr (.eqRefl _) (qmul_commutative W Q))
    have lhs : Δ ⊢[PRAAx] inst2 (columnBody body) (var 0) (pairT J (data A D T V)) ≐ qmul P (qmul Q W) :=
      (column_entry body (var 0) J _).eqTrans ((body_at A D T V (var 0) J).eqTrans reorder)
    have rhs : Δ ⊢[PRAAx] inst2 (multiplyBody actualBody) (var 0) (pairT P (gridData T V J)) ≐ qmul P (qmul Q W) :=
      (multiply_body_at actualBody P (var 0) _).eqTrans (qmul_congr (.eqRefl _) (actual_at T V J (var 0)))
    simpa only [Δ, c, x, A, D, T, V, J, P, Syn.shift, subst_pairT, subst_data, subst_coefficient,
      CountedDiskPoissonGeometricMean.subst_gridData] using lhs.eqTrans rhs.eqSymm
  exact read.eqTrans (sum_multiply actualBody c m x)

def evaluationData (C S v : PTm n) : PTm n := pairT C (pairT S v)
ipra_subst evaluationData

def evaluationBody : PTm 2 :=
  qmul (weight (entry (fstT (sndT (var 1))) (var 0)) (sndT (sndT (var 1))))
    (evaluate (fstT (var 1)) (entry (fstT (sndT (var 1))) (var 0)))

theorem evaluation_at (C S v i : PTm n) : Γ ⊢[PRAAx]
    inst2 evaluationBody i (evaluationData C S v) ≐ qmul (weight (entry S i) v) (evaluate C (entry S i)) := by
  simp only [evaluationBody, evaluationData, inst2, subst_qmul, subst_weight, subst_evaluate, subst_entry,
    subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  let e := snd_pair (Γ := Γ) C (pairT S v)
  have H := entry_congr e.fstE (.eqRefl i)
  ipra_congr (qmul (weight (var 0) (var 1)) (evaluate (var 2) (var 0)) : PTm 3)
    with [H, e.sndE, fst_pair _ _]

def polynomialMean (C S v m : PTm n) : PTm n :=
  qmul (inversePoint m) (sum evaluationBody m (evaluationData C S v))

def degreeData (C d S v m : PTm n) : PTm n := pairT C (pairT d (pairT S (pairT v m)))
ipra_subst degreeData

def degreeBody : PTm 2 :=
  qmul (coefficient (fstT (var 1)) (fstT (sndT (var 1))) (var 0))
    (momentMean (fstT (sndT (sndT (var 1)))) (fstT (sndT (sndT (sndT (var 1)))))
      (sndT (sndT (sndT (sndT (var 1))))) (var 0))

theorem degree_at (C d S v m j : PTm n) : Γ ⊢[PRAAx]
    inst2 degreeBody j (degreeData C d S v m) ≐ qmul (coefficient C d j) (momentMean S v m j) := by
  simp only [degreeBody, degreeData, inst2, subst_qmul, subst_coefficient, subst_momentMean, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  let t := snd_pair (Γ := Γ) C (pairT d (pairT S (pairT v m)))
  let u := t.sndE
  let z := u.sndE
  have coeff : Γ ⊢[PRAAx] coefficient (fstT (degreeData C d S v m)) (fstT (sndT (degreeData C d S v m))) j ≐
      coefficient C d j := by
    unfold degreeData
    ipra_congr (coefficient (var 0) (var 1) (var 2) : PTm 3)
      with [fst_pair _ _, t.fstE, .eqRefl j]
  have moment : Γ ⊢[PRAAx] momentMean (fstT (sndT (sndT (degreeData C d S v m))))
      (fstT (sndT (sndT (sndT (degreeData C d S v m))))) (sndT (sndT (sndT (sndT (degreeData C d S v m))))) j ≐
      momentMean S v m j := by
    unfold degreeData
    ipra_congr (momentMean (var 0) (var 1) (var 2) (var 3) : PTm 4)
      with [u.fstE, z.fstE, z.sndE, .eqRefl j]
  exact qmul_congr coeff moment

/-- Exchange the exact polynomial evaluations with the degree sum on
the same literal rational sample rows. -/
theorem mean_by_degree (C d S v m : PTm n) (h : Γ ⊢[PRAAx] length C ≐ succ d) :
    Γ ⊢[PRAAx] polynomialMean C S v m ≐ sum degreeBody (succ d) (degreeData C d S v m) := by
  let x := data C d S v
  let p := inversePoint m
  have rows : Γ ⊢[PRAAx] sum evaluationBody m (evaluationData C S v) ≐ rowFirst body m (succ d) x := by
    refine GaussianRationalFiniteSum.sum_congr_bounded evaluationBody (rowSumBody body) m
      (evaluationData C S v) (pairT (succ d) x) (.allI (.impI ?_))
    let Δ := lt (var 0) (Syn.shift m) :: Γ.map Fm.shift
    let A := Syn.shift C
    let D := Syn.shift d
    let T := Syn.shift S
    let V := Syn.shift v
    have size : Δ ⊢[PRAAx] length A ≐ succ D := by
      simpa only [Δ, A, D, Syn.shift, subst_length, ConciseIPRA.PTm.subst_succ] using (Order.shift_eq h).wk
    have lhs := (evaluation_at (Γ := Δ) A T V (var 0)).eqTrans
      (qmul_congr (.eqRefl _) (evaluate_power_sum _ _ _ size))
    have rhs := (row_sum_at (Γ := Δ) body (var 0) (succ D) _).eqTrans (row_sum A D T V (var 0))
    simpa only [Δ, x, A, D, T, V, Syn.shift, subst_pairT, subst_data, subst_evaluationData,
      ConciseIPRA.PTm.subst_succ] using lhs.eqTrans rhs.eqSymm
  have cols : Γ ⊢[PRAAx] sum (multiplyBody (columnSumBody body)) (succ d) (pairT p (pairT m x)) ≐
      sum degreeBody (succ d) (degreeData C d S v m) := by
    refine GaussianRationalFiniteSum.sum_congr_bounded (multiplyBody (columnSumBody body)) degreeBody (succ d)
      (pairT p (pairT m x)) (degreeData C d S v m) (.allI (.impI ?_))
    let Δ := lt (var 0) (Syn.shift (succ d)) :: Γ.map Fm.shift
    let A := Syn.shift C
    let D := Syn.shift d
    let T := Syn.shift S
    let V := Syn.shift v
    let N := Syn.shift m
    let P := inversePoint N
    let X := data A D T V
    let c := coefficient A D (var 0)
    have columnRow : Δ ⊢[PRAAx] inst2 (columnSumBody body) (var 0) (pairT N X) ≐
        qmul c (sum actualBody N (gridData T V (var 0))) :=
      (column_sum_at body (var 0) N X).eqTrans (column_sum A D T V N (var 0))
    have read := (multiply_body_at (Γ := Δ) (columnSumBody body) P (var 0) (pairT N X)).eqTrans
      ((qmul_congr (.eqRefl _) columnRow).eqTrans (swap_factors P c _))
    have rhs := degree_at (Γ := Δ) A D T V N (var 0)
    simpa only [Δ, p, x, A, D, T, V, N, P, X, Syn.shift, subst_pairT, subst_inversePoint, subst_data,
      subst_degreeData] using read.eqTrans rhs.eqSymm
  exact (qmul_congr (.eqRefl p) (rows.eqTrans (GaussianRationalFubini.fubini body m (succ d) x))).eqTrans
    ((sum_multiply (columnSumBody body) p (succ d) (pairT m x)).eqSymm.eqTrans cols)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskCauchyPolynomialMean
