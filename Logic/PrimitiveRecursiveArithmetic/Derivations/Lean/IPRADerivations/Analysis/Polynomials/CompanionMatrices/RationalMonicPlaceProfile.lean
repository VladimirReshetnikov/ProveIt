import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicPlaceValuation
import IPRADerivations.Analysis.LinearAlgebra.Determinants.SpecialMatrices.GaussianScalarTriangularDeterminant
import IPRADerivations.Foundations.SignedSums

/-!
# Mixed signs in a presented finite-place profile

A table of signed exponents determines the diagonal factors
`p^(a_i-b_i)` separately. The actual norm's valuation equals the sum of
the presented signed exponents if the bounded matrix comparison certifies
this diagonal form up to determinant units. Independent signs survive
until this summation, including cancellation above one rational prime.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace LeanProofs.IPRA.Analysis.RationalMonicPlaceProfile

open_ipra
open RationalPrimeValuation (value nonzero ratio value_ratio value_multiply congr_value)
open RationalSupMetric (numeratorOf denominatorOf)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open LeanProofs.IPRA.AnalyticNumberTheory.RationalPrimeProductFormula (placeFactor)
open RationalScalarDeterminantGaussianEmbedding (determinant determinant_embedding product product_embedding product_succ product_zero subst_product)
open RationalMonicScalarNorm (norm multiplicationMatrix agreementBit agreement_sound)
open RationalMonicPlaceValuation (detUnit)
open RationalGaussianEmbedding (embed embed_congr embed_multiply embed_eq_iff scalarOne)
open RationalGaussianRealPart (embedBody)
open GaussianRationalMatrixFiniteSums (matrixProduct)
open GaussianScalarDeterminant (scalarDet scalar_det_congr)
open GaussianScalarDeterminantMultiplication (scalar_det_multiply)
open GaussianScalarTriangularDeterminant (belowZeros belowRow diagonalProduct upper_triangular_det diagonal_body_at)
open GaussianRationalHorner (qmul qzero)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_left)
open GaussianRationalFiberVandermonde (table table_lookup delta)
open GaussianPolynomialDeterminantTerms (cell)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def exponent (E i : PTm n) : ZT n := ⟨fstT (Foundations.MasterCertificate.entry E i), sndT (Foundations.MasterCertificate.entry E i)⟩
def exponentBody : ZB := ⟨(exponent (var 1) (var 0)).pos, (exponent (var 1) (var 0)).neg⟩
def exponentSum (E k : PTm n) : ZT n := exponentBody.sum k E
ipra_subst exponent [ZT.subst, Foundations.MasterCertificate.subst_entry]
ipra_subst exponentSum [ZT.subst, ZB.sum]

private theorem exponent_body_at (i E : PTm n) : exponentBody.val i E = exponent E i := by
  simp only [exponentBody, exponent, ZB.val, inst2, subst_fstT, subst_sndT, Foundations.MasterCertificate.subst_entry,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]

def data (p E : PTm n) : PTm n := pairT p E
def ratioBody : PTm 2 :=
  let e := exponent (sndT (var 1)) (var 0)
  ratio (fstT (var 1)) e.pos e.neg
def diagonalBody : PTm 3 :=
  qmul (delta (var 0) (var 1)) (embed (inst2 ratioBody (var 0) (var 2)))
def diagonal (p E m : PTm n) : PTm n := table diagonalBody m m (data p E)
def profileProduct (p E k : PTm n) : PTm n := product ratioBody k (data p E)
ipra_subst data
ipra_subst diagonal
ipra_subst profileProduct

theorem ratio_body_at (p E i : PTm n) : Γ ⊢[PRAAx]
    inst2 ratioBody i (data p E) ≐ ratio p (exponent E i).pos (exponent E i).neg := by
  simp only [ratioBody, inst2, RationalPrimeValuation.subst_ratio, subst_fstT, subst_sndT, exponent,
    Foundations.MasterCertificate.subst_entry, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_congr (ratio (var 0) (fstT (Foundations.MasterCertificate.entry (var 1) (var 2))) (sndT (Foundations.MasterCertificate.entry (var 1) (var 2))) : PTm 3) with
    [fst_pair p E, snd_pair p E, .eqRefl i] using [data]

theorem diagonal_lookup (p E m i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (diagonal p E m) i j ≐ qmul (delta i j) (embed (inst2 ratioBody i (data p E))) := by
  simpa only [diagonal, diagonalBody, inst3, GaussianRationalHorner.subst_qmul, RationalGaussianEmbedding.subst_embed,
    GaussianRationalFiberVandermonde.subst_delta, subst_inst2, Syn.subst_var, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] using
    table_lookup diagonalBody m m (data p E) i j hi hj

theorem diagonal_determinant (p E m : PTm n) :
    Γ ⊢[PRAAx] scalarDet (diagonal p E m) m ≐ embed (profileProduct p E m) := by
  have hz : Γ ⊢[PRAAx] belowZeros (diagonal p E m) m := by
    refine .allI (.impI (.allI (.impI (.impI ?_))))
    let p' := Syn.shift (Syn.shift p)
    let E' := Syn.shift (Syn.shift E)
    let m' := Syn.shift (Syn.shift m)
    let i : PTm (n+2) := var 1
    let j : PTm (n+2) := var 0
    let Δ := lt j i :: lt j m' :: lt i m' :: (Γ.map Fm.shift).map Fm.shift
    have hcut : Δ ⊢[PRAAx] lt j i := Prf.hyp0
    have ne : Δ ⊢[PRAAx] neg (i ≐ j) := .impI (.impE (Common.ne_of_lt hcut).wk Prf.hyp0.eqSymm)
    have e := (diagonal_lookup p' E' m' i j (Prf.hyp1.wk : Δ ⊢[PRAAx] lt i m') Prf.hyp1).eqTrans
      ((qmul_congr (GaussianRationalLagrangeCardinals.delta_unequal _ _ ne) (.eqRefl _)).eqTrans (qmul_zero_left _))
    have zeroed := (GaussianTranslatedNonconstant.recode_congr e).eqTrans GaussianRationalMonicReconstruction.recode_zero
    simpa only [Δ,p',E',m',i,j,Syn.shift,Fm.shift,List.map_cons,subst_diagonal,subst_lt,Syn.subst_var,
      Fin.succ_zero_eq_one] using zeroed
  have terms : Γ ⊢[PRAAx] GaussianRationalFiniteSum.termsEqual GaussianScalarTriangularDeterminant.diagonalBody
      (embedBody ratioBody) m (diagonal p E m) (data p E) := by
    refine .allI (.impI ?_)
    let p' := Syn.shift p
    let E' := Syn.shift E
    let m' := Syn.shift m
    let i : PTm (n+1) := var 0
    let Δ := lt i m' :: Γ.map Fm.shift
    have hi : Δ ⊢[PRAAx] lt i m' := Prf.hyp0
    have e : Δ ⊢[PRAAx] inst2 GaussianScalarTriangularDeterminant.diagonalBody i (diagonal p' E' m') ≐
        embed (inst2 ratioBody i (data p' E')) := by
      rw [diagonal_body_at]
      exact (diagonal_lookup p' E' m' i i hi hi).eqTrans
        ((qmul_congr (GaussianRationalLagrangeCardinals.delta_equal _ _ (.eqRefl i)) (.eqRefl _)).eqTrans
          (GaussianPolynomialDeterminantTerms.one_mul_canonical _ (RationalGaussianEmbedding.embed_canonical _)))
    simpa only [Δ,p',E',m',i,Syn.shift,subst_diagonal,subst_data,embedBody,inst2,
      RationalGaussianEmbedding.subst_embed] using e
  exact (upper_triangular_det _ _ hz).eqTrans
    ((GaussianRationalFiniteProduct.product_congr_bounded _ _ _ _ _ terms).eqTrans
      (product_embedding ratioBody m (data p E)).eqSymm)

def profileLaw (p E k : PTm n) : Fm PTm n :=
  nonzero (profileProduct p E k) ⋏ ZT.eq (value p (profileProduct p E k)) (exponentSum E k)
ipra_subst profileLaw

private theorem equal_of_code {a b : PTm n} (e : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] RationalArgmin.rationalEq a b :=
  RationalArgmin.rationalEq_congr e.eqSymm (.eqRefl _) (.eqRefl _)

private theorem ratio_one (p : PTm n) : Γ ⊢[PRAAx] ratio p zero zero ≐ scalarOne := by
  ipra_congr (RationalIntegerNormalization.normalize (ZT.ofNat (var 0)) (var 1) : PTm 2) with
    [pw_zero p, pw_zero p] using [ratio,scalarOne,RationalIntegerNormalization.subst_normalize]

/-- The finite sum has each original signed entry once, with no absolute
value applied until after the whole prefix is accumulated. -/
theorem profile_product_valuation (p E k : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] profileLaw p E k := by
  have all : Γ ⊢[PRAAx] .all (profileLaw (Syn.shift p) (Syn.shift E) (var 0)) := by
    ipra_qfind (⟨le_QF _ _,trivial⟩) [subst_profileLaw]
    · have eq := (product_zero (Γ := Γ) ratioBody (data p E)).eqTrans (ratio_one p).eqSymm
      have v := value_ratio p zero zero hp
      have h := congr_value p (profileProduct p E zero) _ hp v.andE₁ (equal_of_code eq)
      refine .andI h.andE₁ (ZT.derive ?_)
      rw [ZT.toZ_eq h.andE₂, ZT.toZ_eq v.andE₂, exponentSum, ZB.toZ_sum_zero]
      simp only [ZT.toZ,Q.mk_zero,map_zero,sub_self]
    · let p' := Syn.shift p
      let E' := Syn.shift E
      let i : PTm (n+1) := var 0
      let Δ := profileLaw p' E' i :: Γ.map Fm.shift
      have hs : Δ ⊢[PRAAx] prime p' := by
        simpa only [Δ,p',Fm.shift,AnalyticNumberTheory.Fermat.subst_prime,Syn.shift] using hp.shift.wk
      have ih : Δ ⊢[PRAAx] profileLaw p' E' i := Prf.hyp0
      let e := exponent E' i
      let q := ratio p' e.pos e.neg
      have hr := value_ratio p' e.pos e.neg hs
      have hpv := value_multiply p' (profileProduct p' E' i) q hs ih.andE₁ hr.andE₁
      have hc := (product_succ (Γ := Δ) ratioBody i (data p' E')).eqTrans
        (by
          ipra_congr (RationalArithmetic.multiply (var 0) (var 1) : PTm 2) with
            [Prf.eqRefl (profileProduct p' E' i), ratio_body_at p' E' i] using [profileProduct,q,e])
      have h := congr_value p' (profileProduct p' E' (succ i)) _ hs hpv.andE₁ (equal_of_code hc)
      refine .andI h.andE₁ (ZT.derive ?_)
      rw [ZT.toZ_eq h.andE₂, ZT.toZ_eq hpv.andE₂, ZT.toZ_add, ZT.toZ_eq ih.andE₂, ZT.toZ_eq hr.andE₂,
        exponentSum, exponentSum, ZB.toZ_sum_succ, exponent_body_at]
  simpa only [subst_profileLaw,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] using all.allE k

private def onAxis (A m : PTm n) : PTm n := RationalRowSpanGaussianEmbedding.matrix A m m

def profileCheck (A L R p E m : PTm n) : PTm n :=
  agreementBit (onAxis A m)
    (matrixProduct (onAxis L m) (matrixProduct (diagonal p E m) (onAxis R m) m) m) m

theorem determinant_profile_value (A L R p E m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hl : Γ ⊢[PRAAx] detUnit p L m) (hr : Γ ⊢[PRAAx] detUnit p R m)
    (h : Γ ⊢[PRAAx] profileCheck A L R p E m ≐ one) :
    Γ ⊢[PRAAx] nonzero (determinant A m) ⋏ ZT.eq (value p (determinant A m)) (exponentSum E m) := by
  let q := profileProduct p E m
  let tail := RationalArithmetic.multiply q (determinant R m)
  let prod := RationalArithmetic.multiply (determinant L m) tail
  have e := (scalar_det_congr _ _ _ (agreement_sound _ _ _ h)).eqTrans (scalar_det_multiply _ _ m)
  have inner := (scalar_det_multiply (Γ := Γ) (diagonal p E m) (onAxis R m) m).eqTrans
    ((qmul_congr (diagonal_determinant p E m) (determinant_embedding R m).eqSymm).eqTrans
      (embed_multiply q (determinant R m)).eqSymm)
  have eq : Γ ⊢[PRAAx] RationalArgmin.rationalEq (determinant A m) prod :=
    (embed_eq_iff _ _).iffMp ((determinant_embedding A m).eqTrans (e.eqTrans
      ((qmul_congr (determinant_embedding L m).eqSymm inner).eqTrans
        (embed_multiply (determinant L m) tail).eqSymm)))
  have hq := profile_product_valuation p E m hp
  have rhs := value_multiply p q (determinant R m) hp hq.andE₁ hr.andE₁
  have all := value_multiply p (determinant L m) tail hp hl.andE₁ rhs.andE₁
  have actual := congr_value p (determinant A m) prod hp all.andE₁ eq
  refine .andI actual.andE₁ (ZT.derive ?_)
  rw [ZT.toZ_eq actual.andE₂, ZT.toZ_eq all.andE₂, ZT.toZ_add, ZT.toZ_eq hl.andE₂,
    ZT.toZ_eq rhs.andE₂, ZT.toZ_add, ZT.toZ_eq hr.andE₂, ZT.toZ_eq hq.andE₂]
  simp only [ZT.toZ_ofNat,Q.mk_zero,map_zero]
  ring

/-- Read the two actual rational prime-product factors after adding
all entries of the certified signed profile. -/
theorem norm_profile_place_factors (F G L R p E m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hl : Γ ⊢[PRAAx] detUnit p L m) (hr : Γ ⊢[PRAAx] detUnit p R m)
    (h : Γ ⊢[PRAAx] profileCheck (multiplicationMatrix F G m) L R p E m ≐ one) :
    Γ ⊢[PRAAx] (placeFactor p (zabs (numeratorOf (norm F G m))) (denominatorOf (norm F G m)) ≐
      pw p (monus (exponentSum E m).pos (exponentSum E m).neg)) ⋏
        (placeFactor p (denominatorOf (norm F G m)) (zabs (numeratorOf (norm F G m))) ≐
          pw p (monus (exponentSum E m).neg (exponentSum E m).pos)) :=
  let hv := (determinant_profile_value (multiplicationMatrix F G m) L R p E m hp hl hr h).andE₂
  .andI (RationalPrimeValuation.place_factor_of_value p _ _ hp hv)
    (RationalPrimeValuation.inverse_place_factor_of_value p _ _ hp hv)

theorem norm_profile_value_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 7
    (prime (var 4) ⟶ detUnit (var 4) (var 2) (var 6) ⟶ detUnit (var 4) (var 3) (var 6) ⟶
      profileCheck (multiplicationMatrix (var 0) (var 1) (var 6)) (var 2) (var 3) (var 4)
          (var 5) (var 6) ≐ one ⟶
      nonzero (norm (var 0) (var 1) (var 6)) ⋏
        ZT.eq (value (var 4) (norm (var 0) (var 1) (var 6))) (exponentSum (var 5) (var 6))) :=
  closeUniv 7 (.impI (.impI (.impI (.impI
    (determinant_profile_value _ _ _ _ _ _ Prf.hyp1.wk.wk Prf.hyp1.wk Prf.hyp1 Prf.hyp0)))))

end LeanProofs.IPRA.Analysis.RationalMonicPlaceProfile
