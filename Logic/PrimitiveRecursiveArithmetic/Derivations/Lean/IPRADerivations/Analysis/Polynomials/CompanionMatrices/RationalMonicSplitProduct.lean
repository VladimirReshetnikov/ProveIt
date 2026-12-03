import IPRADerivations.Analysis.Polynomials.CompanionMatrices.GaussianMonicSplitNorm
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicScalarNorm
import IPRADerivations.Analysis.Polynomials.Elimination.Bivariate.Rational.RationalBivariatePolynomialProductGaussianEmbedding
import IPRADerivations.Analysis.Polynomials.Horner.MonicDivision.RationalPolynomialMonicHornerReductionGaussianEmbedding

/-!
# Norm multiplication for the computed monic remainder on a split presentation

Compute the ordinary product of the original coefficient lists, then the
actual monic Horner remainder. Each root value of the returned remainder
is the product of the original root values. The split norm formula lifts
these equalities to the rational determinant norm.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace LeanProofs.IPRA.Analysis.RationalMonicSplitProduct

open_ipra
open GaussianRationalHorner (qmul qzero evaluate hornerF)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianPolynomialMonicCompanion (rowShape values monicValues values_lookup values_length)
open RationalPolynomialMonicCompanionGaussianEmbedding (rowsEmbedded row_embedded_at)
open GaussianMonicSplitNorm (split roots root_at productValues valueProduct)
open RationalMonicScalarNorm (norm)
open RationalGaussianEmbedding (embed scalarZero embed_eq_iff)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)

local notation "embedRows" => RationalRowSpanGaussianEmbedding.matrix
local notation "RationalProduct" => RationalBivariatePolynomialProductGaussianEmbedding.product
local notation "RationalRemainder" => RationalPolynomialMonicHornerReductionGaussianEmbedding.remainder
local notation "atZero" => embed scalarZero

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem embedded_rows_evaluation (P Q m c z y : PTm n)
    (hP : Γ ⊢[PRAAx] rowShape P m c) (hQ : Γ ⊢[PRAAx] rowShape Q m c)
    (hE : Γ ⊢[PRAAx] rowsEmbedded P Q m c) : Γ ⊢[PRAAx]
    evaluate (values (embedRows P m (succ c)) m (embed z)) y ≐ evaluate (values Q m (embed z)) y := by
  let C := values (embedRows P m (succ c)) m (embed z)
  let D := values Q m (embed z)
  have entries : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m) ⟶
      entry (Syn.shift C) (var 0) ≐ entry (Syn.shift D) (var 0)) := by
    refine .allI (.impI ?_)
    let P' := Syn.shift P
    let Q' := Syn.shift Q
    let m' := Syn.shift m
    let c' := Syn.shift c
    let z' := Syn.shift z
    let i : PTm (n+1) := var 0
    let Δ := lt i m' :: Γ.map Fm.shift
    have hi : Δ ⊢[PRAAx] lt i m' := Prf.hyp0
    have ps : Δ ⊢[PRAAx] rowShape P' m' c' := by
      simpa only [Δ,P',m',c',i,Fm.shift,Syn.shift,GaussianPolynomialMonicCompanion.subst_rowShape] using hP.shift.wk
    have qs : Δ ⊢[PRAAx] rowShape Q' m' c' := by
      simpa only [Δ,Q',m',c',i,Fm.shift,Syn.shift,GaussianPolynomialMonicCompanion.subst_rowShape] using hQ.shift.wk
    have es : Δ ⊢[PRAAx] rowsEmbedded P' Q' m' c' := by
      simpa only [Δ,P',Q',m',c',i,Fm.shift,Syn.shift,RationalPolynomialMonicCompanionGaussianEmbedding.subst_rowsEmbedded] using hE.shift.wk
    have first := RationalBivariateGaussianEmbedding.row_evaluation P' m' c' z' i ps hi
    have second := RationalPolynomialBuffersGaussianEmbedding.evaluation_transport (entry P' i) (entry Q' i)
      (succ c') z' (GaussianPolynomialMonicCompanion.row_shape_at _ _ _ _ ps hi)
      (GaussianPolynomialMonicCompanion.row_shape_at _ _ _ _ qs hi) (row_embedded_at _ _ _ _ _ es hi)
    have e := (values_lookup (embedRows P' m' (succ c')) m' (embed z') i hi).eqTrans
      (first.eqSymm.eqTrans (second.eqTrans (values_lookup Q' m' (embed z') i hi).eqSymm))
    simpa only [Δ,P',Q',m',c',z',i,C,D,Syn.shift,GaussianPolynomialMonicCompanion.subst_values,
      RationalRowSpanGaussianEmbedding.subst_matrix,ConciseIPRA.PTm.subst_succ,
      RationalGaussianEmbedding.subst_embed] using e
  exact (congrAp3 hornerF (values_length _ _ _) (.eqRefl _) (.eqRefl _)).eqTrans
    ((GaussianRationalLinearProduct.horner_ext C D y m m entries (le_refl _)).eqTrans
      (congrAp3 hornerF (values_length _ _ _).eqSymm (.eqRefl _) (.eqRefl _)))

private theorem embedded_evaluation_congr {P Q m k d e : PTm n} (y : PTm n)
    (hP : Γ ⊢[PRAAx] P ≐ Q) (hm : Γ ⊢[PRAAx] m ≐ k) (hd : Γ ⊢[PRAAx] d ≐ e) :
    Γ ⊢[PRAAx] evaluate (values (embedRows P m (succ d)) m atZero) y ≐
      evaluate (values (embedRows Q k (succ e)) k atZero) y := by
  ipra_congr (evaluate (values (embedRows (var 0) (var 1) (succ (var 2))) (var 1) atZero) (var 3) : PTm 4)
    with [hP, hm, hd, Prf.eqRefl y]

private def productDegree (m : PTm n) : PTm n := pred m + pred m
private def polynomialProduct (G H m : PTm n) : PTm n := RationalProduct G H (pred m) (pred m) zero zero
def productRemainder (F G H m : PTm n) : PTm n :=
  RationalRemainder F (polynomialProduct G H m) m zero zero (productDegree m)
ipra_subst productDegree
ipra_subst polynomialProduct
ipra_subst productRemainder

private theorem product_shape (G H m : PTm n) : Γ ⊢[PRAAx]
    rowShape (polynomialProduct G H m) (succ (productDegree m)) zero := by
  exact RationalPolynomialMonicHornerReductionGaussianEmbedding.row_shape_congr
    (.eqRefl _) (.eqRefl _) (add_zero zero)
    (RationalBivariatePolynomialProductGaussianEmbedding.product_shape G H (pred m) (pred m) zero zero)

private theorem remainder_input (F G H m : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (hF : Γ ⊢[PRAAx] length F ≐ m) (Fs : Γ ⊢[PRAAx] rowShape F m zero) : Γ ⊢[PRAAx]
    RationalPolynomialMonicHornerReductionGaussianEmbedding.input F (polynomialProduct G H m) m zero zero (productDegree m) :=
  .andI hm (.andI hF (.andI Fs (.andI
    (RationalBivariatePolynomialProductGaussianEmbedding.product_length G H (pred m) (pred m) zero zero)
    (product_shape G H m))))

theorem product_remainder_shape (F G H m : PTm n) : Γ ⊢[PRAAx] rowShape (productRemainder F G H m) m zero := by
  have hs := RationalPolynomialMonicHornerReductionGaussianEmbedding.remainder_computed_shape
    (Γ := Γ) F (polynomialProduct G H m) m zero zero (productDegree m)
  exact RationalPolynomialMonicHornerReductionGaussianEmbedding.row_shape_congr (.eqRefl _) (.eqRefl _)
    (by unfold RationalPolynomialMonicHornerReductionGaussianEmbedding.width; ipra_ring) hs

private theorem product_evaluation (G H m y : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] evaluate (values (embedRows (polynomialProduct G H m) (succ (productDegree m)) one)
      (succ (productDegree m)) atZero) y ≐
      qmul (evaluate (values (embedRows G m one) m atZero) y) (evaluate (values (embedRows H m one) m atZero) y) := by
  let p := pred m
  let N := succ (productDegree m)
  let G' := embedRows G (succ p) one
  let H' := embedRows H (succ p) one
  let P := GaussianBivariatePolynomialProduct.product G' H' p p zero zero
  have pos := Common.pos_of_one_le hm
  have hG := RationalBivariateGaussianEmbedding.embedded_row_shape (Γ := Γ) G (succ p) zero
  have hH := RationalBivariateGaussianEmbedding.embedded_row_shape (Γ := Γ) H (succ p) zero
  have hp := RationalBivariatePolynomialProductGaussianEmbedding.product_rows_embedded (Γ := Γ) G G' H H' p p zero zero
    (RationalPolynomialMonicCompanionGaussianEmbedding.original_rows_embedded _ _ _)
    (RationalPolynomialMonicCompanionGaussianEmbedding.original_rows_embedded _ _ _)
  have trans := embedded_rows_evaluation (polynomialProduct G H m) P N (zero+zero) scalarZero y
    (RationalBivariatePolynomialProductGaussianEmbedding.product_shape _ _ _ _ _ _)
    (GaussianBivariatePolynomialProduct.product_stored G' H' p p zero zero).andE₂.andE₁ hp
  exact (embedded_evaluation_congr y (.eqRefl _) (.eqRefl _) (add_zero zero).eqSymm).eqTrans
    (trans.eqTrans ((GaussianBivariatePolynomialProduct.product_evaluation G' H' p p zero zero atZero y hG hH).eqTrans
      (qmul_congr (embedded_evaluation_congr y (.eqRefl G) pos.eqSymm (.eqRefl zero))
        (embedded_evaluation_congr y (.eqRefl H) pos.eqSymm (.eqRefl zero)))))

theorem product_remainder_evaluation (F G H m y : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (hF : Γ ⊢[PRAAx] length F ≐ m) (Fs : Γ ⊢[PRAAx] rowShape F m zero)
    (hy : Γ ⊢[PRAAx] evaluate (monicValues (embedRows F m one) m atZero) y ≐ qzero) : Γ ⊢[PRAAx]
    evaluate (values (embedRows (productRemainder F G H m) m one) m atZero) y ≐
      qmul (evaluate (values (embedRows G m one) m atZero) y)
        (evaluate (values (embedRows H m one) m atZero) y) := by
  let T := polynomialProduct G H m
  let N := succ (productDegree m)
  let C := productRemainder F G H m
  let F' := embedRows F m one
  let T' := embedRows T N one
  let C' := GaussianPolynomialMonicHornerReduction.stage F' T' m zero zero N
  let w := RationalPolynomialMonicHornerReductionGaussianEmbedding.width zero zero N
  have given := remainder_input F G H m hm hF Fs
  have widthZero : Γ ⊢[PRAAx] w ≐ zero := by dsimp [w,RationalPolynomialMonicHornerReductionGaussianEmbedding.width]; ipra_ring
  have transport := embedded_rows_evaluation C C' m w scalarZero y
    (RationalPolynomialMonicHornerReductionGaussianEmbedding.remainder_shape _ _ _ _ _ _ given)
    (GaussianPolynomialMonicHornerReduction.stage_shape _ _ _ _ _ _)
    (RationalPolynomialMonicHornerReductionGaussianEmbedding.remainder_rows_embedded _ _ _ _ _ _ given)
  have reduced := GaussianPolynomialMonicHornerReduction.prefix_evaluation F' T' m zero zero N atZero y N hm
    (RationalBivariateGaussianEmbedding.embedded_row_shape F m zero)
    (RationalBivariateGaussianEmbedding.embedded_row_shape T N zero) hy (le_refl N)
  have unfoldLength : Γ ⊢[PRAAx] GaussianRationalHorner.horner (values T' N atZero) y N ≐
      evaluate (values T' N atZero) y :=
    congrAp3 hornerF (values_length _ _ _).eqSymm (.eqRefl _) (.eqRefl _)
  exact (embedded_evaluation_congr y (.eqRefl C) (.eqRefl m) widthZero.eqSymm).eqTrans
    (transport.eqTrans (reduced.eqTrans (unfoldLength.eqTrans (product_evaluation G H m y hm))))

private theorem embedded_norm_product (F G m R : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (Fs : Γ ⊢[PRAAx] rowShape F m zero) (Gs : Γ ⊢[PRAAx] rowShape G m zero)
    (hR : Γ ⊢[PRAAx] split (embedRows F m one) m atZero R) : Γ ⊢[PRAAx]
    embed (norm F G m) ≐ valueProduct (embedRows G m one) m atZero R := by
  have h : Γ ⊢[PRAAx] GaussianPolynomialMonicNorm.input F G m zero zero := .andI hm (.andI Fs Gs)
  have target := RationalPolynomialMonicNorm.gaussian_input F G m zero zero h
  let P := GaussianPolynomialMonicNorm.matrix (embedRows F m one) (embedRows G m one) m zero zero
  have eval := RationalPolynomialDeterminantTransport.evaluation_transport
    (RationalPolynomialMultiplicationMatrixGaussianEmbedding.matrix F G m zero zero) P m
    (GaussianPolynomialMonicNorm.width m zero zero) scalarZero
    (RationalPolynomialMonicNorm.matrix_embedded F G m zero zero h)
  exact (RationalGaussianEmbedding.embed_equal _ _ (RationalMonicScalarNorm.norm_matches_polynomial F G m h)).eqTrans
    (eval.eqTrans (GaussianMonicSplitNorm.norm_evaluation_product _ _ _ _ _ _ _ target hR))

theorem norm_multiply_remainder (F G H m R : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (hF : Γ ⊢[PRAAx] length F ≐ m) (Fs : Γ ⊢[PRAAx] rowShape F m zero)
    (Gs : Γ ⊢[PRAAx] rowShape G m zero) (Hs : Γ ⊢[PRAAx] rowShape H m zero)
    (hR : Γ ⊢[PRAAx] split (embedRows F m one) m atZero R) : Γ ⊢[PRAAx]
    RationalArgmin.rationalEq (norm F (productRemainder F G H m) m)
      (RationalArithmetic.multiply (norm F G m) (norm F H m)) := by
  let C := productRemainder F G H m
  let F' := embedRows F m one
  have rule : Γ ⊢[PRAAx] productValues (embedRows G m one) (embedRows H m one) (embedRows C m one) m atZero R := by
    refine .allI (.impI ?_)
    let F₁ := Syn.shift F
    let G₁ := Syn.shift G
    let H₁ := Syn.shift H
    let m₁ := Syn.shift m
    let R₁ := Syn.shift R
    let i : PTm (n+1) := var 0
    let Δ := lt i m₁ :: Γ.map Fm.shift
    have ms : Δ ⊢[PRAAx] le one m₁ := (Order.shift_one_le hm).wk
    have FL : Δ ⊢[PRAAx] length F₁ ≐ m₁ := by
      simpa only [Δ,F₁,m₁,i,Fm.shift,Fm.subst_eq,Syn.shift,Foundations.SequenceComposition.subst_length] using hF.shift.wk
    have FS : Δ ⊢[PRAAx] rowShape F₁ m₁ zero := by
      simpa only [Δ,F₁,m₁,i,Fm.shift,Syn.shift,GaussianPolynomialMonicCompanion.subst_rowShape,ConciseIPRA.PTm.subst_zero]
        using Fs.shift.wk
    have Rs : Δ ⊢[PRAAx] roots (embedRows F₁ m₁ one) m₁ atZero R₁ := by
      simpa only [Δ,F',F₁,m₁,R₁,i,Fm.shift,Syn.shift,GaussianMonicSplitNorm.subst_roots,
        RationalRowSpanGaussianEmbedding.subst_matrix,RationalGaussianEmbedding.subst_embed,RationalGaussianEmbedding.subst_scalarZero,
        ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero] using hR.andE₂.andE₂.shift.wk
    have e := product_remainder_evaluation F₁ G₁ H₁ m₁ (entry R₁ i) ms FL FS (root_at _ _ _ _ _ Rs Prf.hyp0)
    simpa only [Δ,F₁,G₁,H₁,m₁,R₁,i,C,Syn.shift,subst_productRemainder,
      RationalRowSpanGaussianEmbedding.subst_matrix,RationalGaussianEmbedding.subst_embed,RationalGaussianEmbedding.subst_scalarZero,
      ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero] using e
  exact (embed_eq_iff _ _).iffMp ((embedded_norm_product F C m R hm Fs (product_remainder_shape _ _ _ _) hR).eqTrans
    ((GaussianMonicSplitNorm.value_product_multiply _ _ _ _ _ _ rule).eqTrans
      ((qmul_congr (embedded_norm_product F G m R hm Fs Gs hR).eqSymm
        (embedded_norm_product F H m R hm Fs Hs hR).eqSymm).eqTrans
          (RationalGaussianEmbedding.embed_multiply _ _).eqSymm)))

theorem norm_prime_product_of_values (F G m R : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (Fs : Γ ⊢[PRAAx] rowShape F m zero) (Gs : Γ ⊢[PRAAx] rowShape G m zero)
    (hR : Γ ⊢[PRAAx] split (embedRows F m one) m atZero R)
    (h : Γ ⊢[PRAAx] GaussianMonicSplitNorm.valuesNonzero (embedRows G m one) m atZero R) :
    Γ ⊢[PRAAx] RationalMonicScalarNorm.normPrimeBalance F G m := by
  have e := (RationalMonicScalarNorm.norm_embedding F G m).eqSymm.eqTrans
    (embedded_norm_product F G m R hm Fs Gs hR)
  have hn := GaussianMonicSplitNorm.value_product_nonzero _ _ _ _ h
  exact RationalDeterminantPrimeProduct.determinant_prime_product_formula _ _
    (.impI (.impE hn.wk (e.wk.eqSymm.eqTrans Prf.hyp0)))

theorem norm_multiply_remainder_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 5
    (le one (var 3) ⟶ length (var 0) ≐ var 3 ⟶ rowShape (var 0) (var 3) zero ⟶
      rowShape (var 1) (var 3) zero ⟶ rowShape (var 2) (var 3) zero ⟶
      split (embedRows (var 0) (var 3) one) (var 3) atZero (var 4) ⟶
      RationalArgmin.rationalEq (norm (var 0) (productRemainder (var 0) (var 1) (var 2) (var 3)) (var 3))
        (RationalArithmetic.multiply (norm (var 0) (var 1) (var 3)) (norm (var 0) (var 2) (var 3)))) :=
  closeUniv 5 (.impI (.impI (.impI (.impI (.impI (.impI
    (norm_multiply_remainder _ _ _ _ _ Prf.hyp1.wk.wk.wk.wk Prf.hyp1.wk.wk.wk Prf.hyp1.wk.wk
      Prf.hyp1.wk Prf.hyp1 Prf.hyp0)))))))

theorem norm_prime_product_of_values_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 4
    (le one (var 2) ⟶ rowShape (var 0) (var 2) zero ⟶ rowShape (var 1) (var 2) zero ⟶
      split (embedRows (var 0) (var 2) one) (var 2) atZero (var 3) ⟶
      GaussianMonicSplitNorm.valuesNonzero (embedRows (var 1) (var 2) one) (var 2) atZero (var 3) ⟶
      RationalMonicScalarNorm.normPrimeBalance (var 0) (var 1) (var 2)) :=
  closeUniv 4 (.impI (.impI (.impI (.impI (.impI
    (norm_prime_product_of_values _ _ _ _ Prf.hyp1.wk.wk.wk Prf.hyp1.wk.wk Prf.hyp1.wk Prf.hyp1 Prf.hyp0))))))


end LeanProofs.IPRA.Analysis.RationalMonicSplitProduct
