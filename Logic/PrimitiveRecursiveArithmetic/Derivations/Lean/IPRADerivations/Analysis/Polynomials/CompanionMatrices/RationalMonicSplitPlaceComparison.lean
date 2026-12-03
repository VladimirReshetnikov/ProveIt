import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicPlaceComparison
import IPRADerivations.Analysis.LinearAlgebra.Determinants.SpecialMatrices.GaussianScalarTriangularDeterminant
import IPRADerivations.Foundations.SignedSums

/-!
# Finite-place comparison with a completely split table

A vector of nonzero rational scalars specifies a diagonal table. If the
finite-precision basis comparison succeeds, the original monic norm has
the sum of the signed valuations of those scalars. All exponents are
computed from the original rational entries.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace LeanProofs.IPRA.Analysis.RationalMonicSplitPlaceComparison

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.RationalPrimeProductFormula (placeFactor)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open RationalSupMetric (numeratorOf denominatorOf)
open LeanProofs.IPRA.AnalyticNumberTheory.ValuationMul (not_dvd_one)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table table_lookup)
open GaussianScalarTriangularDeterminant (belowZeros upper_triangular_det diagonal_body_at)
open RationalGaussianEmbedding (embed embed_congr embed_eq_iff scalarZero scalarOne embed_zero)
open RationalRowSpanGaussianEmbedding (matrix matrix_lookup subst_matrix)
open RationalScalarDeterminantGaussianEmbedding (product product_zero product_succ product_embedding determinant determinant_embedding)
open RationalPrimeValuation (nonzero value congr_value value_multiply place_factor_of_value inverse_place_factor_of_value)
open RationalMonicScalarNorm (norm)
open RationalMonicPlaceComparison (basisComparisonBit norm_valuation_of_basis_comparison)
open RationalPrimeCongruence (unit_value one_numerator_unit)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def diagonalEntry (S i j : PTm n) : PTm n :=
  RationalArithmetic.select (eqb i j) scalarZero (entry S i)
ipra_subst diagonalEntry [RationalArithmetic.select, RationalGaussianEmbedding.subst_scalarZero]

private def diagonalBody : PTm 3 := diagonalEntry (var 2) (var 0) (var 1)

def diagonal (S m : PTm n) : PTm n := table diagonalBody m m S
ipra_subst diagonal

private theorem diagonal_cell (S m i j : PTm n) (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (diagonal S m) i j ≐ diagonalEntry S i j := by
  simpa only [diagonal,diagonalBody,inst3,subst_diagonalEntry,Syn.subst_var, Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons] using
    table_lookup diagonalBody m m S i j hi hj

private def factorBody : PTm 2 := entry (var 1) (var 0)

private theorem factor_body_at (S i : PTm n) : inst2 factorBody i S = entry S i := by
  simp only [factorBody,inst2,subst_entry,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]

def diagonalProduct (S m : PTm n) : PTm n := product factorBody m S
ipra_subst diagonalProduct

theorem diagonal_determinant (S m : PTm n) :
    Γ ⊢[PRAAx] RationalArgmin.rationalEq (determinant (diagonal S m) m) (diagonalProduct S m) := by
  let A := matrix (diagonal S m) m m
  have hz : Γ ⊢[PRAAx] belowZeros A m := by
    refine .allI (.impI (.allI (.impI (.impI ?_))))
    let S₂ := Syn.shift (Syn.shift S)
    let m₂ := Syn.shift (Syn.shift m)
    let i : PTm (n+2) := var 1
    let j : PTm (n+2) := var 0
    let Δ := lt j i :: lt j m₂ :: lt i m₂ :: (Γ.map Fm.shift).map Fm.shift
    have hcut : Δ ⊢[PRAAx] lt j i := Prf.hyp0
    have hi : Δ ⊢[PRAAx] lt i m₂ := Prf.hyp1.wk
    have hj : Δ ⊢[PRAAx] lt j m₂ := Prf.hyp1
    have ne : Δ ⊢[PRAAx] neg (i ≐ j) := .impI (.impE (Common.ne_of_lt hcut).wk Prf.hyp0.eqSymm)
    have z := (diagonal_cell S₂ m₂ i j hi hj).eqTrans
      (RationalArithmetic.select_zero _ _ _ (eqb_of_ne ne))
    have e := ((matrix_lookup (diagonal S₂ m₂) m₂ m₂ i j hi hj).eqTrans (embed_congr z)).eqTrans embed_zero
    simpa only [A,Δ,S₂,m₂,i,j,Syn.shift,Fm.shift,List.map_cons,subst_diagonal,subst_matrix,subst_lt,
      Syn.subst_var,Fin.succ_zero_eq_one,subst_cell] using
      (GaussianTranslatedNonconstant.recode_congr e).eqTrans GaussianRationalMonicReconstruction.recode_zero
  have hterms : Γ ⊢[PRAAx] GaussianRationalFiniteSum.termsEqual
      GaussianScalarTriangularDeterminant.diagonalBody (RationalGaussianRealPart.embedBody factorBody) m A S := by
    refine .allI (.impI ?_)
    let S' := Syn.shift S
    let m' := Syn.shift m
    let i : PTm (n+1) := var 0
    let Δ := lt i m' :: Γ.map Fm.shift
    have hi : Δ ⊢[PRAAx] lt i m' := Prf.hyp0
    have d := (diagonal_cell S' m' i i hi hi).eqTrans (RationalArithmetic.select_one _ _ _ (eqb_of_eq (.eqRefl i)))
    have e := (matrix_lookup (diagonal S' m') m' m' i i hi hi).eqTrans (embed_congr d)
    have z : Δ ⊢[PRAAx] inst2 GaussianScalarTriangularDeterminant.diagonalBody i
        (matrix (diagonal S' m') m' m') ≐ inst2 (RationalGaussianRealPart.embedBody factorBody) i S' := by
      rw [diagonal_body_at]
      simpa only [RationalGaussianRealPart.embedBody,inst2,RationalGaussianEmbedding.subst_embed,factorBody,
        subst_entry,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one] using e
    simpa only [A,Δ,S',m',i,Syn.shift,subst_matrix,subst_diagonal] using z
  exact (embed_eq_iff _ _).iffMp ((determinant_embedding (diagonal S m) m).eqTrans
    ((upper_triangular_det A m hz).eqTrans
      ((GaussianRationalFiniteProduct.product_congr_bounded _ _ _ _ _ hterms).eqTrans
        (product_embedding factorBody m S).eqSymm)))

def nonzeroEntries (S m : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift m) ⟶ nonzero (entry (Syn.shift S) (var 0)))
ipra_subst nonzeroEntries [Syn.subst_shift,Syn.shift_subst]

private theorem entry_nonzero (S m i : PTm n) (h : Γ ⊢[PRAAx] nonzeroEntries S m)
    (hi : Γ ⊢[PRAAx] lt i m) : Γ ⊢[PRAAx] nonzero (entry S i) := by
  have all : Γ ⊢[PRAAx] lt i m ⟶ nonzero (entry S i) := by
    ipra_simpa_inst [Fm.subst_imp,subst_lt,RationalPrimeValuation.subst_nonzero,subst_entry] using h.allE i
  exact .impE all hi

private def valueBody : ZB :=
  let v := value (fstT (var 1)) (entry (sndT (var 1)) (var 0))
  ⟨v.pos, v.neg⟩

def diagonalValuation (p S m : PTm n) : ZT n := valueBody.sum m (pairT p S)
ipra_subst diagonalValuation [ZT.subst,ZB.sum]

private theorem value_body_at (p S i : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (valueBody.val i (pairT p S)) (value p (entry S i)) := by
  have e := (RationalPrimeValuation.subst_value ![i,pairT p S] (fstT (var 1))
    (entry (sndT (var 1)) (var 0)))
  have h : valueBody.val i (pairT p S) = value (fstT (pairT p S)) (entry (sndT (pairT p S)) i) := by
    simpa only [valueBody,ZB.val,inst2,ZT.subst,subst_fstT,subst_sndT,subst_entry,Syn.subst_var,
      Matrix.cons_val_zero,Matrix.cons_val_one] using e
  rw [h]
  have eq := Prf.eqSubst (Γ := Γ) (Ax := PRAAx)
    (ZT.eq (value (var 0) (entry (var 1) (var 2))) (value (var 3) (entry (var 4) (var 2))) : Fm PTm 5)
      ![fstT (pairT p S),sndT (pairT p S),i,fstT (pairT p S),sndT (pairT p S)]
      ![fstT (pairT p S),sndT (pairT p S),i,p,S] (fun j => by
        fin_cases j <;> first | exact fst_pair p S | exact snd_pair p S | exact .eqRefl _)
      (by
        simp only [ZT.subst_eq,RationalPrimeValuation.subst_value,subst_entry,Syn.subst_var,
          Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four,
          Matrix.head_cons,Matrix.tail_cons]
        exact ZT.derive rfl)
  simpa only [ZT.subst_eq,RationalPrimeValuation.subst_value,subst_entry,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four,
    Matrix.head_cons,Matrix.tail_cons] using eq

private def diagonalLaw (p S m : PTm n) : Fm PTm n :=
  nonzero (diagonalProduct S m) ⋏ ZT.eq (value p (diagonalProduct S m)) (diagonalValuation p S m)
ipra_subst diagonalLaw

private theorem equality_of_code {x y : PTm n} (h : Γ ⊢[PRAAx] x ≐ y) :
    Γ ⊢[PRAAx] RationalArgmin.rationalEq x y :=
  RationalArgmin.rationalEq_congr h.eqSymm (.eqRefl _) (.eqRefl _)

theorem diagonal_product_valuation (p S m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hs : Γ ⊢[PRAAx] nonzeroEntries S m) : Γ ⊢[PRAAx] diagonalLaw p S m := by
  have all : Γ ⊢[PRAAx] .all (le (var 0) (Syn.shift m) ⟶ diagonalLaw (Syn.shift p) (Syn.shift S) (var 0)) := by
    ipra_qfind (⟨le_QF _ _,⟨le_QF _ _,trivial⟩⟩) [subst_le,subst_diagonalLaw]
    · refine .impI ?_
      have d : Γ ⊢[PRAAx] RationalSupMetric.denominatorOf scalarOne ≐ one :=
        RationalIntegerNormalization.normalize_unit_denominator (ZT.ofNat one)
      have du : Γ ⊢[PRAAx] neg (dvd p (RationalSupMetric.denominatorOf scalarOne)) :=
        .impI (.impE (not_dvd_one hp.andE₁).wk (dvd_congr d.wk Prf.hyp0))
      have v := unit_value p scalarOne hp du (one_numerator_unit p hp)
      have t := congr_value p (diagonalProduct S zero) scalarOne hp v.andE₁
        (equality_of_code (product_zero factorBody S))
      refine .andI t.andE₁.wk (ZT.derive ?_)
      rw [ZT.toZ_eq t.andE₂.wk, ZT.toZ_eq v.andE₂.wk, diagonalValuation, ZB.toZ_sum_zero]
      simp only [ZT.toZ_ofNat,Q.mk_zero,map_zero]
    · refine .impI ?_
      let p' := Syn.shift p
      let S' := Syn.shift S
      let m' := Syn.shift m
      let i : PTm (n+1) := var 0
      let Δ := lt i m' :: (le i m' ⟶ diagonalLaw p' S' i) :: Γ.map Fm.shift
      have hi : Δ ⊢[PRAAx] lt i m' := Prf.hyp0
      have ih := Prf.impE (Prf.hyp1 : Δ ⊢[PRAAx] le i m' ⟶ diagonalLaw p' S' i) (le_trans (le_succ_self i) hi)
      have hp' : Δ ⊢[PRAAx] prime p' := by
        simpa only [Δ,p',Fm.shift,AnalyticNumberTheory.Fermat.subst_prime,Syn.shift] using hp.shift.wk.wk
      have hs' : Δ ⊢[PRAAx] nonzeroEntries S' m' := by
        simpa only [Δ,S',m',Fm.shift,subst_nonzeroEntries,Syn.shift] using hs.shift.wk.wk
      have v := value_multiply p' (diagonalProduct S' i) (entry S' i) hp' ih.andE₁ (entry_nonzero S' m' i hs' hi)
      have e := (product_succ (Γ := Δ) factorBody i S')
      rw [factor_body_at] at e
      have h := congr_value p' (diagonalProduct S' (succ i)) _ hp' v.andE₁ (equality_of_code e)
      refine .andI h.andE₁ (ZT.derive ?_)
      change ZT.toZ Δ (value p' (diagonalProduct S' (succ i))) = ZT.toZ Δ (diagonalValuation p' S' (succ i))
      rw [ZT.toZ_eq h.andE₂, ZT.toZ_eq v.andE₂, ZT.toZ_add, ZT.toZ_eq ih.andE₂,
        diagonalValuation, diagonalValuation, ZB.toZ_sum_succ, ZT.toZ_eq (value_body_at p' S' i)]
  have law : Γ ⊢[PRAAx] le m m ⟶ diagonalLaw p S m := by
    ipra_simpa_inst [Fm.subst_imp,subst_le,subst_diagonalLaw] using all.allE m
  exact .impE law (le_refl _)

theorem diagonal_determinant_valuation (p S m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hs : Γ ⊢[PRAAx] nonzeroEntries S m) :
    Γ ⊢[PRAAx] nonzero (determinant (diagonal S m) m) ⋏
      ZT.eq (value p (determinant (diagonal S m) m)) (diagonalValuation p S m) := by
  have h := diagonal_product_valuation p S m hp hs
  have t := congr_value p (determinant (diagonal S m) m) _ hp h.andE₁ (diagonal_determinant S m)
  exact .andI t.andE₁ (ZT.derive ((ZT.toZ_eq t.andE₂).trans (ZT.toZ_eq h.andE₂)))

def splitComparisonBit (p F G S E m : PTm n) : PTm n := basisComparisonBit p F G (diagonal S m) E m

theorem split_norm_valuation (p F G S E m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hs : Γ ⊢[PRAAx] nonzeroEntries S m) (he : Γ ⊢[PRAAx] nonzero (determinant E m))
    (h : Γ ⊢[PRAAx] splitComparisonBit p F G S E m ≐ one) :
    Γ ⊢[PRAAx] nonzero (norm F G m) ⋏ ZT.eq (value p (norm F G m)) (diagonalValuation p S m) := by
  have d := diagonal_determinant_valuation p S m hp hs
  have c := norm_valuation_of_basis_comparison p F G (diagonal S m) E m hp d.andE₁ he h
  exact .andI c.andE₁ (ZT.derive ((ZT.toZ_eq c.andE₂).trans (ZT.toZ_eq d.andE₂)))

def splitPlaceFactors (p F G S m : PTm n) : Fm PTm n :=
  let q := norm F G m
  let v := diagonalValuation p S m
  (placeFactor p (zabs (numeratorOf q)) (denominatorOf q) ≐ pw p (monus v.pos v.neg)) ⋏
    (placeFactor p (denominatorOf q) (zabs (numeratorOf q)) ≐ pw p (monus v.neg v.pos))

theorem split_norm_place_factors (p F G S E m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hs : Γ ⊢[PRAAx] nonzeroEntries S m) (he : Γ ⊢[PRAAx] nonzero (determinant E m))
    (h : Γ ⊢[PRAAx] splitComparisonBit p F G S E m ≐ one) :
    Γ ⊢[PRAAx] splitPlaceFactors p F G S m :=
  let hv := (split_norm_valuation p F G S E m hp hs he h).andE₂
  .andI (place_factor_of_value p _ _ hp hv) (inverse_place_factor_of_value p _ _ hp hv)

theorem actual_split_norm_valuation_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 6
    (prime (var 0) ⟶ nonzeroEntries (var 3) (var 5) ⟶ nonzero (determinant (var 4) (var 5)) ⟶
      splitComparisonBit (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) ≐ one ⟶
      nonzero (norm (var 1) (var 2) (var 5)) ⋏
        ZT.eq (value (var 0) (norm (var 1) (var 2) (var 5))) (diagonalValuation (var 0) (var 3) (var 5))) :=
  closeUniv 6 (.impI (.impI (.impI (.impI
    (split_norm_valuation _ _ _ _ _ _ Prf.hyp1.wk.wk hyp2 Prf.hyp1 Prf.hyp0)))))

theorem actual_split_norm_factors_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 6
    (prime (var 0) ⟶ nonzeroEntries (var 3) (var 5) ⟶ nonzero (determinant (var 4) (var 5)) ⟶
      splitComparisonBit (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) ≐ one ⟶
      splitPlaceFactors (var 0) (var 1) (var 2) (var 3) (var 5)) :=
  closeUniv 6 (.impI (.impI (.impI (.impI
    (split_norm_place_factors _ _ _ _ _ _ Prf.hyp1.wk.wk hyp2 Prf.hyp1 Prf.hyp0)))))

end LeanProofs.IPRA.Analysis.RationalMonicSplitPlaceComparison
