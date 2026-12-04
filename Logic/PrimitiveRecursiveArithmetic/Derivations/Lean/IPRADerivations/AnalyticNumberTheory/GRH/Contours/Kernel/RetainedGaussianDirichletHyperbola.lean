import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Kernel.RetainedGaussianMultipleReindex
import IPRADerivations.Analysis.Polynomials.RootFinding.DominantTerms.DirectionSelection.GaussianDominantPairAlgebra

/-! A rectangular sum of Gaussian Dirichlet divisor rows is the finite
hyperbolic sum of positive factor pairs with product at most the cutoff. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedGaussianDirichletHyperbola

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qmul qzero subst_qmul)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_left)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianDominantPairAlgebra (radiusPoint subst_radiusPoint radius_one radius_represents)
open GaussianReciprocalHorner (qmul_one_right)
open LeanProofs.IPRA (shiftBody inst2_shiftBody)
open GaussianRationalFiniteSum (sum multiplyBody multiply_body_at sum_multiply)
open GaussianRationalFubini (row rowFirst column columnFirst columnBody columnSumBody column_entry column_sum_at fubini)
open RetainedGaussianMultipleReindex (multiplesBody multiples_body_at maskedBody masked_at_multiple
  masked_at_nonmultiple sum_positive_multiples)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The cell at positive dividend m and positive divisor d. -/
def cell (a b : PTm 2) (m d x : PTm n) : PTm n :=
  qmul (radiusPoint (eqb (rem m d) zero) one) (qmul (inst2 a d x) (inst2 b (quo m d) x))

ipra_subst cell [subst_radiusPoint,subst_inst2,subst_ap2,subst_eqb,one,
  ConciseIPRA.PTm.subst_zero,ConciseIPRA.PTm.subst_succ]

def cellBody (a b : PTm 2) : PTm 3 := cell a b (succ (var 0)) (succ (var 1)) (var 2)

theorem cell_body_at (a b : PTm 2) (i j x : PTm n) :
    inst3 (cellBody a b) i j x = cell a b (succ i) (succ j) x := by
  simp [cellBody,inst3,subst_cell]

private theorem cell_at_multiple (a b : PTm 2) (m d x : PTm n)
    (hm : Γ ⊢[PRAAx] dvd d m) :
    Γ ⊢[PRAAx] cell a b m d x ≐ qmul (inst2 a d x) (inst2 b (quo m d) x) := by
  have e := GaussianDominantPairAlgebra.radius_congr (eqb_of_eq hm) (.eqRefl one)
  let P := qmul (inst2 a d x) (inst2 b (quo m d) x)
  exact (qmul_congr (e.eqTrans radius_one) (.eqRefl P)).eqTrans
    ((qmul_commutative _ P).eqTrans (qmul_one_right P (GaussianRationalHorner.qmul_canonical _ _)))

private theorem cell_at_nonmultiple (a b : PTm 2) (m d x : PTm n)
    (hm : Γ ⊢[PRAAx] neg (dvd d m)) :
    Γ ⊢[PRAAx] cell a b m d x ≐ qzero := by
  have zeroValue : Γ ⊢[PRAAx] radiusPoint (zero : PTm n) one ≐ qzero :=
    GaussianRationalHorner.canonical_unique _ _ _ one
      (GaussianRationalHorner.ofGaussian_canonical _ _ (le_refl _))
      GaussianRationalSyntheticDivision.qzero_canonical (le_refl _)
      (radius_represents zero one (le_refl _)) (GaussianRationalHorner.zero_represents one)
  exact (qmul_congr ((GaussianDominantPairAlgebra.radius_congr (eqb_of_ne hm) (.eqRefl one)).eqTrans zeroValue)
    (.eqRefl _)).eqTrans (qmul_zero_left _)

private def columnProduct (a b : PTm 2) : PTm 2 :=
  qmul (inst2 a (fstT (var 1)) (sndT (var 1)))
    (inst2 b (quo (var 0) (fstT (var 1))) (sndT (var 1)))

private theorem column_product_at (a b : PTm 2) (m d x : PTm n) :
    Γ ⊢[PRAAx] inst2 (columnProduct a b) m (pairT d x) ≐
      qmul (inst2 a d x) (inst2 b (quo m d) x) := by
  simp only [columnProduct,inst2,subst_qmul,subst_reindex2,subst_ap2,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  exact qmul_congr (congrInst2 a (fst_pair _ _) (snd_pair _ _))
    (congrInst2 b (congrAp2 quoF (.eqRefl _) (fst_pair _ _)) (snd_pair _ _))

private theorem column_mask (a b : PTm 2) (j X x : PTm n) :
    Γ ⊢[PRAAx] column (cellBody a b) j X x ≐
      sum (maskedBody (columnProduct a b)) X (RetainedGaussianMultipleReindex.data (succ j) X (pairT (succ j) x)) := by
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
  simp only [Syn.shift,subst_pairT,RetainedGaussianMultipleReindex.subst_data,ConciseIPRA.PTm.subst_succ]
  let j' := Syn.shift j
  let X' := Syn.shift X
  let x' := Syn.shift x
  let i : PTm (n+1) := var 0
  let Δ := lt i X' :: Γ.map Fm.shift
  have read := column_entry (Γ := Δ) (cellBody a b) i j' x'
  rw [cell_body_at] at read
  refine read.eqTrans (.orE (eq_or_ne (rem (succ i) (succ j')) zero) ?_ ?_)
  · let Κ := dvd (succ j') (succ i) :: Δ
    have h : Κ ⊢[PRAAx] dvd (succ j') (succ i) := Prf.hyp0
    have active := masked_at_multiple (columnProduct a b) (succ j') X' (pairT (succ j') x') i
      (Common.one_le_succ _) (Prf.hyp1 : Κ ⊢[PRAAx] lt i X') h
    exact (cell_at_multiple a b (succ i) (succ j') x' h).eqTrans
      ((column_product_at a b (succ i) (succ j') x').eqSymm.eqTrans active.eqSymm)
  · let Κ := neg (dvd (succ j') (succ i)) :: Δ
    have h : Κ ⊢[PRAAx] neg (dvd (succ j') (succ i)) := Prf.hyp0
    exact (cell_at_nonmultiple a b (succ i) (succ j') x' h).eqTrans
      (masked_at_nonmultiple (columnProduct a b) (succ j') X' (pairT (succ j') x') i
        (Common.one_le_succ _) h).eqSymm

private theorem multiples_product (a b : PTm 2) (d X x : PTm n) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] sum (multiplesBody (columnProduct a b)) (quo X d) (RetainedGaussianMultipleReindex.data d X (pairT d x)) ≐
      qmul (inst2 a d x) (sum (shiftBody b) (quo X d) x) := by
  let z := pairT (inst2 a d x) x
  have rows : Γ ⊢[PRAAx] GaussianRationalFiniteSum.termsEqual (multiplesBody (columnProduct a b))
      (multiplyBody (shiftBody b)) (quo X d) (RetainedGaussianMultipleReindex.data d X (pairT d x)) z := by
    refine .allI (.impI ?_)
    simp only [Syn.shift,subst_ap2,RetainedGaussianMultipleReindex.subst_data,subst_pairT,z,subst_inst2]
    let d' := Syn.shift d
    let X' := Syn.shift X
    let x' := Syn.shift x
    let i : PTm (n+1) := var 0
    let Δ := lt i (quo X' d') :: Γ.map Fm.shift
    have div : Δ ⊢[PRAAx] quo (d'*succ i) d' ≐ succ i :=
      Division.quo_eq_mul (Common.pos_of_one_le (Order.shift_one_le hd).wk) (.eqRefl _)
    have left := (multiples_body_at (Γ := Δ) (columnProduct a b) d' X' (pairT d' x') i).eqTrans
      (column_product_at a b (d'*succ i) d' x')
    have right := multiply_body_at (Γ := Δ) (shiftBody b) (inst2 a d' x') i x'
    rw [inst2_shiftBody] at right
    exact left.eqTrans ((qmul_congr (.eqRefl _) (congrInst2 b div (.eqRefl _))).eqTrans right.eqSymm)
  exact (GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ rows).eqTrans (sum_multiply _ _ _ _)

theorem column_as_positive_pairs (a b : PTm 2) (j X x : PTm n) :
    Γ ⊢[PRAAx] column (cellBody a b) j X x ≐
      qmul (inst2 a (succ j) x) (sum (shiftBody b) (quo X (succ j)) x) :=
  (column_mask a b j X x).eqTrans
    ((sum_positive_multiples _ (succ j) X (pairT (succ j) x) (Common.one_le_succ _)).eqTrans
      (multiples_product a b (succ j) X x (Common.one_le_succ _)))

/-- A positive-divisor row of the usual hyperbolic sum, at data (X,x). -/
def factorBody (a b : PTm 2) : PTm 2 :=
  qmul (inst2 a (succ (var 0)) (sndT (var 1)))
    (sum (shiftBody b) (quo (fstT (var 1)) (succ (var 0))) (sndT (var 1)))

theorem factor_body_at (a b : PTm 2) (j X x : PTm n) :
    Γ ⊢[PRAAx] inst2 (factorBody a b) j (pairT X x) ≐
      qmul (inst2 a (succ j) x) (sum (shiftBody b) (quo X (succ j)) x) := by
  simp only [factorBody,inst2,subst_qmul,subst_reindex2,GaussianRationalFiniteSum.subst_sum,
    subst_ap2,subst_fstT,subst_sndT,ConciseIPRA.PTm.subst_succ,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  exact qmul_congr (congrInst2 a (.eqRefl _) (snd_pair _ _))
    (GaussianRationalFiniteSum.sum_index_congr _ (congrAp2 quoF (fst_pair _ _) (.eqRefl _)) (snd_pair _ _))

/-- Exact finite regrouping by the two positive factors satisfying d*k ≤ X. -/
theorem finite_hyperbola (a b : PTm 2) (X x : PTm n) :
    Γ ⊢[PRAAx] rowFirst (cellBody a b) X X x ≐ sum (factorBody a b) X (pairT X x) := by
  refine (GaussianRationalFubini.fubini (cellBody a b) X X x).eqTrans ?_
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
  simp only [Syn.shift,subst_pairT]
  exact (column_sum_at (cellBody a b) (var 0) (Syn.shift X) (Syn.shift x)).eqTrans
    ((column_as_positive_pairs a b (var 0) (Syn.shift X) (Syn.shift x)).eqTrans
      (factor_body_at a b (var 0) (Syn.shift X) (Syn.shift x)).eqSymm)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedGaussianDirichletHyperbola
