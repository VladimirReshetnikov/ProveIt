import IPRADerivations.Analysis.Polynomials.CompanionMatrices.GaussianMonicNormMultiplication
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicSplitProduct

/-!
# The original rational monic norm respects the computed product remainder

Transport the scalar coefficient evaluations of the actual rational
convolution and remainder through the checked embedding. The literal
rational determinant arithmetic then inherits the companion matrix
product law without a split presentation.
-/

namespace LeanProofs.IPRA.Analysis.RationalMonicConvolutionNorm

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianPolynomialMonicCompanion (rowShape subst_rowShape row_shape_at values subst_values values_lookup)
open GaussianPolynomialMultiplicationMatrix (slot slot_range)
open GaussianRationalMatrixFiniteSums (scalarDot subst_scalarData)
open GaussianRationalHorner (qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianTranslatedNonconstant (recode_congr)
open GaussianRationalValueEquality (equal_values_of_recode_equal)
open GaussianScalarDeterminant
  (scalarDet subst_scalarDet scalar_det_congr scalarCellsEqual scalarRowEqual)
open GaussianMonicProductMatrixOrbit (sourceMatrix subst_sourceMatrix)
open GaussianMonicShiftedOrbit (weighted weighted_cell weighted_term_at subst_orbitTable subst_column)
open GaussianMonicOrbitCoordinates (literal_stage_coordinates)
open GaussianMonicCompanionAction (multiplication_matrix_cell)
open GaussianMonicRemainderMatrix (remainder_matrix_orbit)
open RationalPolynomialMonicCompanionGaussianEmbedding
  (rowsEmbedded subst_rowsEmbedded original_rows_embedded row_embedded_at)
open RationalPolynomialMonicHornerReductionGaussianEmbedding (row_shape_congr)
open RationalMonicScalarNorm (norm norm_matches_polynomial)
open RationalGaussianEmbedding (embed subst_embed embed_eq_iff embed_equal embed_multiply scalarZero subst_scalarZero)
open RationalArgmin (rationalEq)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

variable {n : ℕ} {Γ : List (Fm PTm n)}

local notation "embRows" => RationalRowSpanGaussianEmbedding.matrix
local notation "atZero" => embed scalarZero

private def scalarCoefficientsAgree (A B m : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift m) ⟶ entry (Syn.shift A) (var 0) ≐ entry (Syn.shift B) (var 0))

ipra_subst scalarCoefficientsAgree [Syn.subst_shift,Syn.shift_subst,subst_entry]

private theorem coefficient_at (A B m i : PTm n) (h : Γ ⊢[PRAAx] scalarCoefficientsAgree A B m)
    (hi : Γ ⊢[PRAAx] lt i m) : Γ ⊢[PRAAx] entry A i ≐ entry B i := by
  have rule : Γ ⊢[PRAAx] lt i m ⟶ entry A i ≐ entry B i := by
    simpa only [scalarCoefficientsAgree,Fm.subst_imp,Fm.subst_eq,subst_lt,subst_entry,Syn.subst_var,
      Syn.inst_zero,Syn.subst_inst_shift] using h.allE i
  exact .impE rule hi

private theorem weighted_agree (F m c x N j W V r : PTm n)
    (hr : Γ ⊢[PRAAx] lt r m) (h : Γ ⊢[PRAAx] scalarCoefficientsAgree W V N) : Γ ⊢[PRAAx]
    cell (weighted F m c x N j W) r zero ≐ cell (weighted F m c x N j V) r zero := by
  refine (weighted_cell F m c x N j W r hr).eqTrans (?_ : Γ ⊢[PRAAx] _)
  refine Prf.eqTrans ?_ (weighted_cell F m c x N j V r hr).eqSymm
  unfold scalarDot
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
  let E := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift
  have hs : E ⊢[PRAAx] scalarCoefficientsAgree (Syn.shift W) (Syn.shift V) (Syn.shift N) := by
    simpa only [E,Fm.shift,Syn.shift,subst_scalarCoefficientsAgree] using h.shift.wk
  have e := coefficient_at (Γ := E) (Syn.shift W) (Syn.shift V) (Syn.shift N) (var 0) hs Prf.hyp0
  have low := weighted_term_at (Γ := E) (Syn.shift F) (Syn.shift m) (Syn.shift c) (Syn.shift x)
    (Syn.shift N) (Syn.shift j) (Syn.shift W) (Syn.shift r) (var 0) (Order.shift_lt hr).wk Prf.hyp0
  have high := weighted_term_at (Γ := E) (Syn.shift F) (Syn.shift m) (Syn.shift c) (Syn.shift x)
    (Syn.shift N) (Syn.shift j) (Syn.shift V) (Syn.shift r) (var 0) (Order.shift_lt hr).wk Prf.hyp0
  simpa only [E,Syn.shift,subst_scalarData,subst_orbitTable,subst_column,ConciseIPRA.PTm.subst_zero] using
    low.eqTrans ((qmul_congr (.eqRefl _) e).eqTrans high.eqSymm)

private theorem embedded_values_agree (P Q m w : PTm n)
    (hP : Γ ⊢[PRAAx] rowShape P m w) (hQ : Γ ⊢[PRAAx] rowShape Q m w)
    (hE : Γ ⊢[PRAAx] rowsEmbedded P Q m w) (h0 : Γ ⊢[PRAAx] w ≐ zero) : Γ ⊢[PRAAx]
    scalarCoefficientsAgree (values (embRows P m one) m atZero) (values Q m atZero) m := by
  refine .allI (.impI ?_)
  let E := lt (var 0) (Syn.shift m) :: Γ.map Fm.shift
  let P' := Syn.shift P
  let Q' := Syn.shift Q
  let m' := Syn.shift m
  let w' := Syn.shift w
  let i : PTm (n+1) := var 0
  have hi : E ⊢[PRAAx] lt i m' := Prf.hyp0
  have ps : E ⊢[PRAAx] rowShape P' m' w' := by simpa only [E,P',m',w',Fm.shift,Syn.shift,subst_rowShape] using hP.shift.wk
  have qs : E ⊢[PRAAx] rowShape Q' m' w' := by simpa only [E,Q',m',w',Fm.shift,Syn.shift,subst_rowShape] using hQ.shift.wk
  have es : E ⊢[PRAAx] rowsEmbedded P' Q' m' w' := by simpa only [E,P',Q',m',w',Fm.shift,Syn.shift,subst_rowsEmbedded] using hE.shift.wk
  have zs : E ⊢[PRAAx] w' ≐ zero := by
    simpa only [E,w',Fm.shift,Syn.shift,Fm.subst_eq,ConciseIPRA.PTm.subst_zero] using h0.shift.wk
  have first := RationalBivariateGaussianEmbedding.row_evaluation P' m' zero scalarZero i
    (row_shape_congr (.eqRefl _) (.eqRefl _) zs ps) hi
  have target := RationalPolynomialBuffersGaussianEmbedding.evaluation_transport
    (entry P' i) (entry Q' i) (succ w') scalarZero (row_shape_at _ _ _ _ ps hi)
    (row_shape_at _ _ _ _ qs hi) (row_embedded_at _ _ _ _ _ es hi)
  have e := (values_lookup (embRows P' m' one) m' atZero i hi).eqTrans
    (first.eqSymm.eqTrans (target.eqTrans (values_lookup Q' m' atZero i hi).eqSymm))
  simpa only [E,P',Q',m',i,one,Syn.shift,subst_values,subst_entry,RationalRowSpanGaussianEmbedding.subst_matrix,
    subst_embed,subst_scalarZero,ConciseIPRA.PTm.subst_zero,ConciseIPRA.PTm.subst_succ] using e

private theorem embedded_norm (F G m : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (hF : Γ ⊢[PRAAx] rowShape F m zero) (hG : Γ ⊢[PRAAx] rowShape G m zero) : Γ ⊢[PRAAx]
    embed (norm F G m) ≐ scalarDet (sourceMatrix (embRows F m one) (embRows G m one) m zero zero atZero) m := by
  let h : Γ ⊢[PRAAx] GaussianPolynomialMonicNorm.input F G m zero zero := .andI hm (.andI hF hG)
  let A := RationalPolynomialMultiplicationMatrixGaussianEmbedding.matrix F G m zero zero
  let B := GaussianPolynomialMonicNorm.matrix (embRows F m one) (embRows G m one) m zero zero
  let L := GaussianPolynomialMonicNorm.width m zero zero
  have trans := RationalPolynomialDeterminantTransport.evaluation_transport A B m L scalarZero
    (RationalPolynomialMonicNorm.matrix_embedded F G m zero zero h)
  have shape : Γ ⊢[PRAAx] GaussianPolynomialDeterminantTerms.tableShape B m L :=
    GaussianPolynomialMonicNorm.multiplication_table_shape _ _ _ _ _ hm
      (RationalPolynomialMonicNorm.gaussian_input F G m zero zero h).andE₂.andE₂
  exact (embed_equal _ _ (norm_matches_polynomial F G m h)).eqTrans
    (trans.eqTrans (GaussianScalarDeterminant.determinant_evaluation_specialization B m L atZero shape))

private theorem embedded_matrix_dim (F G m n : PTm n) (h : Γ ⊢[PRAAx] m ≐ n) : Γ ⊢[PRAAx]
    sourceMatrix (embRows F m one) (embRows G m one) m zero zero atZero ≐
      sourceMatrix (embRows F m one) (embRows G n one) m zero zero atZero := by
  ipra_congr (sourceMatrix (embRows (var 0) (var 1) one) (embRows (var 2) (var 3) one) (var 1)
      zero zero atZero : PTm 4) with [.eqRefl F,.eqRefl m,.eqRefl G,h]

private theorem compare_source_cells (F G H m a b x r j : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hF : Γ ⊢[PRAAx] rowShape F m zero)
    (hG : Γ ⊢[PRAAx] rowShape G m a) (hH : Γ ⊢[PRAAx] rowShape H m b)
    (h : Γ ⊢[PRAAx] scalarCoefficientsAgree (values G m x) (values H m x) m)
    (hr : Γ ⊢[PRAAx] lt r m) (hj : Γ ⊢[PRAAx] lt j m) : Γ ⊢[PRAAx]
    cell (sourceMatrix F G m a zero x) r j ≐ cell (sourceMatrix F H m b zero x) r j := by
  have rr := slot_range m r hr
  exact (multiplication_matrix_cell F G m a zero x r j hr hj).eqTrans
    ((literal_stage_coordinates F G m a zero x j (slot m r) hm hF hG rr).eqTrans
      ((weighted_agree F m zero x m j (values G m x) (values H m x) (slot m r) rr h).eqTrans
        ((literal_stage_coordinates F H m b zero x j (slot m r) hm hF hH rr).eqSymm.eqTrans
          (multiplication_matrix_cell F H m b zero x r j hr hj).eqSymm)))

private theorem compare_remainder_cells (F G H m r j : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hLen : Γ ⊢[PRAAx] length F ≐ m)
    (hF : Γ ⊢[PRAAx] rowShape F m zero) (hr : Γ ⊢[PRAAx] lt r m) (hj : Γ ⊢[PRAAx] lt j m) : Γ ⊢[PRAAx]
    cell (sourceMatrix (embRows F m one) (embRows (RationalMonicSplitProduct.productRemainder F G H m) m one)
      m zero zero atZero) r j ≐
      cell (GaussianMonicNormMultiplication.productRemainderMatrix (embRows F m one)
        (embRows G (succ (pred m)) one) (embRows H (succ (pred m)) one) m zero zero zero atZero) r j := by
  let p := pred m
  let d := p+p
  let K := succ d
  let P := RationalBivariatePolynomialProductGaussianEmbedding.product G H p p zero zero
  let F' := embRows F m one
  let G' := embRows G (succ p) one
  let H' := embRows H (succ p) one
  let P' := embRows P K one
  let B := GaussianBivariatePolynomialProduct.product G' H' p p zero zero
  let R := RationalMonicSplitProduct.productRemainder F G H m
  let C := GaussianPolynomialMonicHornerReduction.remainder F' P' m zero zero d
  let w := GaussianPolynomialMonicHornerReduction.width zero zero K
  have zm : Γ ⊢[PRAAx] w ≐ zero := by dsimp [w,GaussianPolynomialMonicHornerReduction.width]; ipra_ring
  have zsum : Γ ⊢[PRAAx] zero+zero ≐ (zero : PTm n) := add_zero zero
  have pShape : Γ ⊢[PRAAx] rowShape P K (zero+zero) :=
    RationalBivariatePolynomialProductGaussianEmbedding.product_shape _ _ _ _ _ _
  have bShape : Γ ⊢[PRAAx] rowShape B K (zero+zero) :=
    (GaussianBivariatePolynomialProduct.product_stored _ _ _ _ _ _).andE₂.andE₁
  have input : Γ ⊢[PRAAx] RationalPolynomialMonicHornerReductionGaussianEmbedding.input F P m zero zero d :=
    .andI hm (.andI hLen (.andI hF (.andI
      (RationalBivariatePolynomialProductGaussianEmbedding.product_length _ _ _ _ _ _)
      (row_shape_congr (.eqRefl _) (.eqRefl _) zsum pShape))))
  have rShape : Γ ⊢[PRAAx] rowShape R m w :=
    RationalPolynomialMonicHornerReductionGaussianEmbedding.remainder_shape _ _ _ _ _ _ input
  have cShape : Γ ⊢[PRAAx] rowShape C m w := GaussianPolynomialMonicHornerReduction.stage_shape _ _ _ _ _ _
  have both : Γ ⊢[PRAAx] rowsEmbedded R C m w :=
    RationalPolynomialMonicHornerReductionGaussianEmbedding.remainder_rows_embedded _ _ _ _ _ _ input
  have ff : Γ ⊢[PRAAx] rowShape F' m zero := RationalBivariateGaussianEmbedding.embedded_row_shape F m zero
  have es : Γ ⊢[PRAAx] rowShape (embRows R m one) m zero := RationalBivariateGaussianEmbedding.embedded_row_shape R m zero
  have rs : Γ ⊢[PRAAx] scalarCoefficientsAgree (values (embRows R m one) m atZero) (values C m atZero) m :=
    embedded_values_agree _ _ _ _ rShape cShape both zm
  have left := compare_source_cells F' (embRows R m one) C m zero w atZero r j hm ff es cShape rs hr hj
  have bEmbed : Γ ⊢[PRAAx] rowsEmbedded P B K (zero+zero) :=
    RationalBivariatePolynomialProductGaussianEmbedding.product_rows_embedded _ _ _ _ _ _ _ _
      (original_rows_embedded G (succ p) zero) (original_rows_embedded H (succ p) zero)
  have coeffs := embedded_values_agree (Γ := Γ) P B K (zero+zero) pShape bShape bEmbed zsum
  have pEmbShape : Γ ⊢[PRAAx] rowShape P' K zero := RationalBivariateGaussianEmbedding.embedded_row_shape P K zero
  exact left.eqTrans ((remainder_matrix_orbit F' P' m zero zero d atZero r j hm ff pEmbShape hr hj).eqTrans
    ((weighted_agree F' m zero atZero K j (values P' K atZero) (values B K atZero)
      (slot m r) (slot_range _ _ hr) coeffs).eqTrans
      (remainder_matrix_orbit F' B m (zero+zero) zero d atZero r j hm ff bShape hr hj).eqSymm))

/-- The original rational norm is multiplicative on the remainder of
the actual rational coefficient product. -/
theorem norm_multiply_remainder (F G H m : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hLen : Γ ⊢[PRAAx] length F ≐ m)
    (hF : Γ ⊢[PRAAx] rowShape F m zero) (hG : Γ ⊢[PRAAx] rowShape G m zero)
    (hH : Γ ⊢[PRAAx] rowShape H m zero) : Γ ⊢[PRAAx]
    rationalEq (norm F (RationalMonicSplitProduct.productRemainder F G H m) m)
      (RationalArithmetic.multiply (norm F G m) (norm F H m)) := by
  let R := RationalMonicSplitProduct.productRemainder F G H m
  let k := succ (pred m)
  let F' := embRows F m one
  let G' := embRows G k one
  let H' := embRows H k one
  let A := sourceMatrix F' (embRows R m one) m zero zero atZero
  let B := GaussianMonicNormMultiplication.productRemainderMatrix F' G' H' m zero zero zero atZero
  have agree : Γ ⊢[PRAAx] scalarCellsEqual A B m := by
    unfold scalarCellsEqual scalarRowEqual
    refine .allI (.impI (.allI (.impI ?_)))
    let F₂ := Syn.shift (Syn.shift F)
    let G₂ := Syn.shift (Syn.shift G)
    let H₂ := Syn.shift (Syn.shift H)
    let m₂ := Syn.shift (Syn.shift m)
    let Δ := lt (var 0) (Syn.shift m) :: Γ.map Fm.shift
    let E := lt (var 0) m₂ :: Δ.map Fm.shift
    have ms : Δ ⊢[PRAAx] le one (Syn.shift m) := (Order.shift_one_le hm).wk
    have mm : E ⊢[PRAAx] le one m₂ := (Order.shift_one_le ms).wk
    have ll : E ⊢[PRAAx] length F₂ ≐ m₂ := by
      have ls : Δ ⊢[PRAAx] length (Syn.shift F) ≐ Syn.shift m := by
        simpa only [Δ,Fm.shift,Fm.subst_eq,Syn.shift,subst_length] using hLen.shift.wk
      simpa only [E,F₂,m₂,Fm.shift,Fm.subst_eq,Syn.shift,subst_length] using ls.shift.wk
    have ff : E ⊢[PRAAx] rowShape F₂ m₂ zero := by
      have fs : Δ ⊢[PRAAx] rowShape (Syn.shift F) (Syn.shift m) zero := by
        simpa only [Δ,Fm.shift,Syn.shift,subst_rowShape,ConciseIPRA.PTm.subst_zero] using hF.shift.wk
      simpa only [E,F₂,m₂,Fm.shift,Syn.shift,subst_rowShape,ConciseIPRA.PTm.subst_zero] using fs.shift.wk
    have ri : Δ ⊢[PRAAx] lt (var 0) (Syn.shift m) := Prf.hyp0
    have rr : E ⊢[PRAAx] lt (var 1) m₂ := by
      simpa only [E,m₂,Syn.shift,subst_lt,Syn.subst_var,Fin.succ_zero_eq_one] using (Order.shift_lt ri).wk
    have e := compare_remainder_cells (Γ := E) F₂ G₂ H₂ m₂ (var 1) (var 0) mm ll ff rr Prf.hyp0
    simpa only [E,Δ,A,B,R,k,F',G',H',F₂,G₂,H₂,m₂,one,Syn.shift,subst_cell,subst_sourceMatrix,
      GaussianMonicNormMultiplication.subst_productRemainderMatrix,RationalMonicSplitProduct.subst_productRemainder,
      RationalRowSpanGaussianEmbedding.subst_matrix,subst_embed,subst_scalarZero,PTm.subst_pred,
      ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero,Syn.subst_var,Fin.succ_zero_eq_one] using
      equal_values_of_recode_equal _ _ (recode_congr e)
  have fm : Γ ⊢[PRAAx] rowShape F' m zero := RationalBivariateGaussianEmbedding.embedded_row_shape F m zero
  have mk : Γ ⊢[PRAAx] m ≐ k := Common.pos_of_one_le hm
  have gg : Γ ⊢[PRAAx] rowShape G' m zero :=
    row_shape_congr (.eqRefl _) mk.eqSymm (.eqRefl _) (RationalBivariateGaussianEmbedding.embedded_row_shape _ _ _)
  have hh : Γ ⊢[PRAAx] rowShape H' m zero :=
    row_shape_congr (.eqRefl _) mk.eqSymm (.eqRefl _) (RationalBivariateGaussianEmbedding.embedded_row_shape _ _ _)
  have back (P : PTm n) (hs : Γ ⊢[PRAAx] rowShape P m zero) : Γ ⊢[PRAAx]
      scalarDet (sourceMatrix F' (embRows P k one) m zero zero atZero) m ≐ embed (norm F P m) := by
    have e := embedded_matrix_dim F P m k mk
    have det : Γ ⊢[PRAAx] scalarDet (sourceMatrix F' (embRows P m one) m zero zero atZero) m ≐
        scalarDet (sourceMatrix F' (embRows P k one) m zero zero atZero) m := by
      ipra_congr (scalarDet (var 0) (var 1) : PTm 2) with [e,.eqRefl m]
    exact det.eqSymm.eqTrans (embedded_norm F P m hm hF hs).eqSymm
  exact (embed_eq_iff _ _).iffMp ((embedded_norm F R m hm hF (RationalMonicSplitProduct.product_remainder_shape _ _ _ _)).eqTrans
    ((scalar_det_congr _ _ _ agree).eqTrans
      ((GaussianMonicNormMultiplication.product_remainder_norm F' G' H' m zero zero zero atZero hm fm gg hh).eqTrans
        ((qmul_congr (back G hG) (back H hH)).eqTrans (embed_multiply _ _).eqSymm))))

theorem actual_norm_multiply_remainder_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 4
    (le one (var 3) ⟶ length (var 0) ≐ var 3 ⟶ rowShape (var 0) (var 3) zero ⟶
      rowShape (var 1) (var 3) zero ⟶ rowShape (var 2) (var 3) zero ⟶
      rationalEq (norm (var 0) (RationalMonicSplitProduct.productRemainder (var 0) (var 1) (var 2) (var 3)) (var 3))
        (RationalArithmetic.multiply (norm (var 0) (var 1) (var 3)) (norm (var 0) (var 2) (var 3)))) :=
  closeUniv 4 (.impI (.impI (.impI (.impI (.impI
    (norm_multiply_remainder _ _ _ _ Prf.hyp1.wk.wk.wk Prf.hyp1.wk.wk hyp2 Prf.hyp1 Prf.hyp0))))))

end LeanProofs.IPRA.Analysis.RationalMonicConvolutionNorm
