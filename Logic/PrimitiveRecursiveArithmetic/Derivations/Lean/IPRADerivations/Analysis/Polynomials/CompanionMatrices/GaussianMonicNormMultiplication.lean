import IPRADerivations.Analysis.Polynomials.CompanionMatrices.GaussianMonicProductMatrixOrbit
import IPRADerivations.Analysis.Polynomials.Elimination.Bivariate.Gaussian.GaussianBivariatePolynomialProduct
import IPRADerivations.Analysis.LinearAlgebra.Determinants.GaussianScalarDeterminantMultiplication

/-!
# Multiplicativity for the actual monic product remainder

The controlled remainder of the original coefficient product has the
same specialized multiplication matrix as the product of the two
original multiplication matrices. Consequently its determinant is the
actual product norm at every scalar parameter.
-/

namespace LeanProofs.IPRA.Analysis.GaussianMonicNormMultiplication

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianRationalHorner (qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalMatrixFiniteSums (scalarDot subst_scalarData matrixProduct product_lookup subst_matrixProduct)
open GaussianRationalValueEquality (equal_values_of_recode_equal)
open GaussianTranslatedNonconstant (recode_congr)
open GaussianPolynomialMonicCompanion (values subst_values rowShape subst_rowShape row_shape_at)
open GaussianPolynomialMonicHornerReduction (remainder subst_remainder width subst_width)
open GaussianPolynomialMultiplicationMatrix (slot subst_slot slot_range)
open GaussianScalarDeterminant (scalarDet scalarCellsEqual scalarRowEqual scalar_det_congr)
open GaussianMonicRemainderMatrix (remainder_matrix_orbit)
open GaussianMonicProductMatrixOrbit (sourceMatrix subst_sourceMatrix source_product_shifted_sum)
open GaussianMonicConvolutionOrbit (product_weighted_orbit)
open GaussianMonicShiftedOrbit (weighted weighted_cell weighted_term_at subst_orbitTable subst_column)
open GaussianMonicCompanionAction (column)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem resize_shape (G m a : PTm n) (h : Γ ⊢[PRAAx] rowShape G m a)
    (d : Γ ⊢[PRAAx] succ (pred m) ≐ m) : Γ ⊢[PRAAx] rowShape G (succ (pred m)) a := by
  refine .allI (.impI ?_)
  let E := lt (var 0) (Syn.shift (succ (pred m))) :: Γ.map Fm.shift
  have hs : E ⊢[PRAAx] rowShape (Syn.shift G) (Syn.shift m) (Syn.shift a) := by
    simpa only [E,Fm.shift,Syn.shift,subst_rowShape] using h.shift.wk
  have eq : E ⊢[PRAAx] Syn.shift (succ (pred m)) ≐ Syn.shift m := d.shift.wk
  simpa only [E,Syn.shift,subst_entry,GaussianPolynomialMonicCompanion.subst_rowShape,
    ConciseIPRA.PTm.subst_succ] using
    row_shape_at (Γ := E) (Syn.shift G) (Syn.shift m) (Syn.shift a) (var 0) hs
      (lt_congr (.eqRefl _) eq Prf.hyp0)

private theorem specialize_product_weight (G H m a b x k : PTm n)
    (hG : Γ ⊢[PRAAx] rowShape G m a) (hH : Γ ⊢[PRAAx] rowShape H m b)
    (hd : Γ ⊢[PRAAx] succ (pred m) ≐ m)
    (hk : Γ ⊢[PRAAx] lt k (succ (pred m+pred m))) : Γ ⊢[PRAAx]
    entry (values (GaussianBivariatePolynomialProduct.product G H (pred m) (pred m) a b)
        (succ (pred m+pred m)) x) k ≐
      entry (GaussianRationalPolynomialProduct.product (values G m x) (values H m x) (pred m) (pred m)) k := by
  have e := GaussianBivariatePolynomialProduct.specialized_lookup G H (pred m) (pred m) a b x k
    (resize_shape G m a hG hd) (resize_shape H m b hH hd) (Order.le_of_lt_succ hk)
  have q : Γ ⊢[PRAAx] GaussianRationalPolynomialProduct.product (values G (succ (pred m)) x)
      (values H (succ (pred m)) x) (pred m) (pred m) ≐
      GaussianRationalPolynomialProduct.product (values G m x) (values H m x) (pred m) (pred m) := by
    ipra_congr (GaussianRationalPolynomialProduct.product
      (values (var 0) (var 1) (var 2)) (values (var 3) (var 1) (var 2)) (var 4) (var 4) : PTm 5)
      with [.eqRefl G,hd,.eqRefl x,.eqRefl H,.eqRefl (pred m)]
  exact e.eqTrans (LeanProofs.IPRA.Foundations.SequenceComposition.entry_congr q (.eqRefl k))

/-- The literal controlled remainder of the actual bivariate product. -/
def productRemainder (F G H m a b c : PTm n) : PTm n :=
  remainder F (GaussianBivariatePolynomialProduct.product G H (pred m) (pred m) a b)
    m (a+b) c (pred m+pred m)

ipra_subst productRemainder [subst_remainder,GaussianBivariatePolynomialProduct.subst_product,
  PTm.subst_add,PTm.subst_pred]

/-- The literal matrix of the product remainder uses its original
computed coefficient width. -/
def productRemainderMatrix (F G H m a b c x : PTm n) : PTm n :=
  sourceMatrix F (productRemainder F G H m a b c) m (width (a+b) c (succ (pred m+pred m))) c x

ipra_subst productRemainderMatrix [subst_sourceMatrix,subst_productRemainder,subst_width,
  PTm.subst_add,PTm.subst_pred,ConciseIPRA.PTm.subst_succ]

theorem product_remainder_matrix_cell (F G H m a b c x r j : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hF : Γ ⊢[PRAAx] rowShape F m c)
    (hG : Γ ⊢[PRAAx] rowShape G m a) (hH : Γ ⊢[PRAAx] rowShape H m b)
    (hr : Γ ⊢[PRAAx] lt r m) (hj : Γ ⊢[PRAAx] lt j m) : Γ ⊢[PRAAx]
    cell (productRemainderMatrix F G H m a b c x) r j ≐
      cell (matrixProduct (sourceMatrix F G m a c x) (sourceMatrix F H m b c x) m) r j := by
  let p := pred m
  let L := succ (p+p)
  let U := GaussianBivariatePolynomialProduct.product G H p p a b
  let W := GaussianRationalPolynomialProduct.product (values G m x) (values H m x) p p
  let D := GaussianMonicShiftedOrbit.orbitTable F m c x L j
  let r₀ := slot m r
  have hU : Γ ⊢[PRAAx] rowShape U L (a+b) :=
    (GaussianBivariatePolynomialProduct.product_stored G H p p a b).andE₂.andE₁
  have dot : Γ ⊢[PRAAx] scalarDot D (column (values U L x) L) L r₀ zero ≐
      scalarDot D (column W L) L r₀ zero := by
    unfold scalarDot
    refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
    let Δ := lt (var 0) (Syn.shift L) :: Γ.map Fm.shift
    let F' := Syn.shift F
    let G' := Syn.shift G
    let H' := Syn.shift H
    let m' := Syn.shift m
    let a' := Syn.shift a
    let b' := Syn.shift b
    let c' := Syn.shift c
    let x' := Syn.shift x
    let r' := Syn.shift r
    let j' := Syn.shift j
    let p' := pred m'
    let L' := succ (p'+p')
    let U' := GaussianBivariatePolynomialProduct.product G' H' p' p' a' b'
    let W' := GaussianRationalPolynomialProduct.product (values G' m' x') (values H' m' x') p' p'
    have mm : Δ ⊢[PRAAx] le one m' := by simpa [Δ,m',Fm.shift,Syn.shift] using hm.shift.wk
    have gg : Δ ⊢[PRAAx] rowShape G' m' a' := by
      simpa only [Δ,G',m',a',Fm.shift,Syn.shift,subst_rowShape] using hG.shift.wk
    have hh : Δ ⊢[PRAAx] rowShape H' m' b' := by
      simpa only [Δ,H',m',b',Fm.shift,Syn.shift,subst_rowShape] using hH.shift.wk
    have kk : Δ ⊢[PRAAx] lt (var 0) L' := by
      simpa only [Δ,L,L',p,p',m',Syn.shift,PTm.subst_add,PTm.subst_pred,ConciseIPRA.PTm.subst_succ] using
        (Prf.hyp0 : Δ ⊢[PRAAx] lt (var 0) (Syn.shift L))
    have e := specialize_product_weight (Γ := Δ) G' H' m' a' b' x' (var 0) gg hh (Common.pos_of_one_le mm).eqSymm kk
    have rr := slot_range (Γ := Δ) m' r' (Order.shift_lt hr).wk
    have low := weighted_term_at (Γ := Δ) F' m' c' x' L' j' (values U' L' x') (slot m' r') (var 0) rr kk
    have high := weighted_term_at (Γ := Δ) F' m' c' x' L' j' W' (slot m' r') (var 0) rr kk
    simpa only [Δ,p,L,U,W,D,r₀,F',G',H',m',a',b',c',x',r',j',p',L',U',W',Syn.shift,subst_scalarData,
      subst_orbitTable,subst_column,subst_values,subst_slot,GaussianBivariatePolynomialProduct.subst_product,
      GaussianRationalPolynomialProduct.subst_product,PTm.subst_add,PTm.subst_pred,
      ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero] using
      low.eqTrans ((qmul_congr (.eqRefl _) e).eqTrans high.eqSymm)
  have middle := (weighted_cell F m c x L j (values U L x) r₀ (slot_range _ _ hr)).eqTrans
    (dot.eqTrans (weighted_cell F m c x L j W r₀ (slot_range _ _ hr)).eqSymm)
  exact (remainder_matrix_orbit F U m (a+b) c (p+p) x r j hm hF hU hr hj).eqTrans
    (middle.eqTrans ((product_weighted_orbit F m c x j r₀ (values G m x) (values H m x) p p
      (slot_range _ _ hr)).eqTrans ((source_product_shifted_sum F G H m a b c x r j hm hF hG hH hr hj).eqSymm.eqTrans
        (product_lookup _ _ _ _ _ hr hj).eqSymm)))

/-- Multiplicativity for the scalar determinant of the original
multiplication matrix, with the product formed by the existing
convolution and controlled monic remainder programs. -/
theorem product_remainder_norm (F G H m a b c x : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hF : Γ ⊢[PRAAx] rowShape F m c)
    (hG : Γ ⊢[PRAAx] rowShape G m a) (hH : Γ ⊢[PRAAx] rowShape H m b) : Γ ⊢[PRAAx]
    scalarDet (productRemainderMatrix F G H m a b c x) m ≐
      qmul (scalarDet (sourceMatrix F G m a c x) m) (scalarDet (sourceMatrix F H m b c x) m) := by
  let A := sourceMatrix F G m a c x
  let B := sourceMatrix F H m b c x
  have agree : Γ ⊢[PRAAx] scalarCellsEqual (productRemainderMatrix F G H m a b c x) (matrixProduct A B m) m := by
    unfold scalarCellsEqual scalarRowEqual
    refine .allI (.impI (.allI (.impI ?_)))
    let F' := Syn.shift (Syn.shift F)
    let G' := Syn.shift (Syn.shift G)
    let H' := Syn.shift (Syn.shift H)
    let m' := Syn.shift (Syn.shift m)
    let a' := Syn.shift (Syn.shift a)
    let b' := Syn.shift (Syn.shift b)
    let c' := Syn.shift (Syn.shift c)
    let x' := Syn.shift (Syn.shift x)
    let Δ := lt (var 0) (Syn.shift m) :: Γ.map Fm.shift
    let E := lt (var 0) m' :: Δ.map Fm.shift
    have mm : E ⊢[PRAAx] le one m' := by
      have ms : Δ ⊢[PRAAx] le one (Syn.shift m) := by simpa [Δ,Fm.shift,Syn.shift] using hm.shift.wk
      simpa [E,m',Fm.shift,Syn.shift] using ms.shift.wk
    have ff : E ⊢[PRAAx] rowShape F' m' c' := by
      have fs : Δ ⊢[PRAAx] rowShape (Syn.shift F) (Syn.shift m) (Syn.shift c) := by
        simpa only [Δ,Fm.shift,Syn.shift,subst_rowShape] using hF.shift.wk
      simpa only [E,F',m',c',Fm.shift,Syn.shift,subst_rowShape] using fs.shift.wk
    have gg : E ⊢[PRAAx] rowShape G' m' a' := by
      have gs : Δ ⊢[PRAAx] rowShape (Syn.shift G) (Syn.shift m) (Syn.shift a) := by
        simpa only [Δ,Fm.shift,Syn.shift,subst_rowShape] using hG.shift.wk
      simpa only [E,G',m',a',Fm.shift,Syn.shift,subst_rowShape] using gs.shift.wk
    have hh : E ⊢[PRAAx] rowShape H' m' b' := by
      have hs : Δ ⊢[PRAAx] rowShape (Syn.shift H) (Syn.shift m) (Syn.shift b) := by
        simpa only [Δ,Fm.shift,Syn.shift,subst_rowShape] using hH.shift.wk
      simpa only [E,H',m',b',Fm.shift,Syn.shift,subst_rowShape] using hs.shift.wk
    have ri : Δ ⊢[PRAAx] lt (var 0) (Syn.shift m) := Prf.hyp0
    have rr : E ⊢[PRAAx] lt (var 1) m' := by
      simpa only [E,m',Syn.shift,subst_lt,Syn.subst_var,Fin.succ_zero_eq_one] using (Order.shift_lt ri).wk
    have e := product_remainder_matrix_cell (Γ := E) F' G' H' m' a' b' c' x' (var 1) (var 0)
      mm ff gg hh rr Prf.hyp0
    simpa only [E,Δ,A,B,F',G',H',m',a',b',c',x',Syn.shift,subst_cell,subst_productRemainderMatrix,
      subst_sourceMatrix,subst_matrixProduct,Syn.subst_var,Fin.succ_zero_eq_one] using
      equal_values_of_recode_equal _ _ (recode_congr e)
  exact (scalar_det_congr _ _ _ agree).eqTrans (GaussianScalarDeterminantMultiplication.scalar_det_multiply A B m)

theorem actual_product_remainder_norm_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 8
    (le one (var 3) ⟶ rowShape (var 0) (var 3) (var 6) ⟶ rowShape (var 1) (var 3) (var 4) ⟶
      rowShape (var 2) (var 3) (var 5) ⟶
      scalarDet (productRemainderMatrix (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7)) (var 3) ≐
        qmul (scalarDet (sourceMatrix (var 0) (var 1) (var 3) (var 4) (var 6) (var 7)) (var 3))
          (scalarDet (sourceMatrix (var 0) (var 2) (var 3) (var 5) (var 6) (var 7)) (var 3))) :=
  closeUniv 8 (.impI (.impI (.impI (.impI
    (product_remainder_norm _ _ _ _ _ _ _ _ Prf.hyp1.wk.wk hyp2 Prf.hyp1 Prf.hyp0)))))

end LeanProofs.IPRA.Analysis.GaussianMonicNormMultiplication
