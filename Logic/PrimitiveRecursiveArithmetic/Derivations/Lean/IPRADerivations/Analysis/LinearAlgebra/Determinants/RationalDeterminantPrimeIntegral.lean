import IPRADerivations.Analysis.RationalArithmetic.Representations.RationalPrimeValuation
import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantPrimeProduct
import IPRADerivations.Analysis.LinearAlgebra.Determinants.GaussianScalarDeterminantMultiplication
import IPRADerivations.Analysis.LinearAlgebra.Determinants.SpecialMatrices.GaussianScalarIdentityDeterminant

/-!
# Checking a prime-integral rational determinant and inverse

A rational code passes the local entry test when its actual denominator
is prime to the chosen prime. The normalized additions and products in
the original determinant program preserve this test, also for zero
entries. An integral inverse then proves that the two actual nonzero
determinants have signed valuation zero.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace LeanProofs.IPRA.Analysis.RationalDeterminantPrimeIntegral

open_ipra
open RationalSupMetric (numeratorOf denominatorOf)
open RationalNormalForm (denominator_positive)
open RationalIntegerNormalization (normalize normalize_denominator normalize_unit_denominator
  reduced_denominator_identity divisor reducedDenominator integerCode normalize_preserves_value)
open RationalArithmetic (add multiply negative productDenominator product_denominator_positive)
open RationalGaussianEmbedding (scalarOne embed embed_eq_iff embed_multiply embed_one)
open RationalScalarDeterminantGaussianEmbedding (determinant determinant_embedding
  product product_zero product_succ subst_product signedTerm signedBody signed_body_at rawProduct sign sign_even sign_odd)
open GaussianScalarDeterminant (scalarDet scalarCellsEqual scalar_det_congr factorBody factorData factor_body_at)
open GaussianScalarIdentityDeterminant (identityTable identity_det_of_values)
open GaussianRationalMatrixFiniteSums (matrixProduct)
open GaussianRationalHorner (qzero qmul)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_left qmul_zero_right)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (count digit digit_bound parity_cases)
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_ofNat)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val)
open LeanProofs.IPRA.AnalyticNumberTheory.ValuationMul (val_unique not_dvd_one val_one)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_mul')

variable {n : ℕ} {Γ : List (Fm PTm n)}

def integral (p x : PTm n) : Fm PTm n := neg (dvd p (denominatorOf x))
ipra_subst integral [dvd]

private theorem integral_congr (p : PTm n) {x y : PTm n} (h : Γ ⊢[PRAAx] x ≐ y)
    (hy : Γ ⊢[PRAAx] integral p y) : Γ ⊢[PRAAx] integral p x := by
  have den : Γ ⊢[PRAAx] denominatorOf x ≐ denominatorOf y := by
    ipra_congr (denominatorOf (var 0) : PTm 1) with [h]
  exact .impI (.impE hy.wk (dvd_congr den.wk Prf.hyp0))

private theorem integral_normalize (p D : PTm n) (a : ZT n) (hp : Γ ⊢[PRAAx] prime p)
    (hd : Γ ⊢[PRAAx] le one D) (h : Γ ⊢[PRAAx] neg (dvd p D)) :
    Γ ⊢[PRAAx] integral p (normalize a D) := by
  have den := normalize_denominator a D hd
  have eq := reduced_denominator_identity a D hd
  exact .impI (.impE h.wk (dvd_congr
    ((mul_comm _ _).eqTrans eq.wk.eqSymm)
    (dvd_mul' (Common.pos_of_two_le hp.andE₁).wk (divisor a D) (dvd_congr den.wk Prf.hyp0))))

private theorem product_den_unit (p x y : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hx : Γ ⊢[PRAAx] integral p x) (hy : Γ ⊢[PRAAx] integral p y) :
    Γ ⊢[PRAAx] neg (dvd p (productDenominator x y)) :=
  .impI (.orE (euclid_lemma_at hp.wk Prf.hyp0) (.impE hx.wk.wk Prf.hyp0) (.impE hy.wk.wk Prf.hyp0))

theorem integral_add (p x y : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hx : Γ ⊢[PRAAx] integral p x) (hy : Γ ⊢[PRAAx] integral p y) : Γ ⊢[PRAAx] integral p (add x y) :=
  integral_normalize p _ _ hp (product_denominator_positive x y) (product_den_unit p x y hp hx hy)

theorem integral_multiply (p x y : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hx : Γ ⊢[PRAAx] integral p x) (hy : Γ ⊢[PRAAx] integral p y) :
    Γ ⊢[PRAAx] integral p (multiply x y) :=
  integral_normalize p _ _ hp (product_denominator_positive x y) (product_den_unit p x y hp hx hy)

theorem integral_negative (p x : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hx : Γ ⊢[PRAAx] integral p x) : Γ ⊢[PRAAx] integral p (negative x) :=
  integral_normalize p _ _ hp (denominator_positive x) hx

private theorem integral_of_den_one (p x : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] denominatorOf x ≐ one) : Γ ⊢[PRAAx] integral p x :=
  .impI (.impE (not_dvd_one hp.andE₁).wk (dvd_congr h.wk Prf.hyp0))

private theorem integral_one (p : PTm n) (hp : Γ ⊢[PRAAx] prime p) : Γ ⊢[PRAAx] integral p scalarOne :=
  integral_of_den_one p _ hp (normalize_unit_denominator (ZT.ofNat one))

def integralTerms (body : PTm 2) (p x N : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶ integral (Syn.shift p) (inst2 body (var 0) (Syn.shift x)))
ipra_subst integralTerms [subst_inst2, Syn.subst_shift, Syn.shift_subst]

private theorem integral_at (body : PTm 2) (p x N i : PTm n) (h : Γ ⊢[PRAAx] integralTerms body p x N)
    (hi : Γ ⊢[PRAAx] lt i N) : Γ ⊢[PRAAx] integral p (inst2 body i x) := by
  have all : Γ ⊢[PRAAx] lt i N ⟶ integral p (inst2 body i x) := by
    ipra_simpa_inst [Fm.subst_imp,subst_lt,subst_integral,subst_inst2] using h.allE i
  exact .impE all hi

private theorem prefix_integral (body fold : PTm 2) (p x N : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (h : Γ ⊢[PRAAx] integralTerms body p x N)
    (h0 : Γ ⊢[PRAAx] integral p (inst2 fold zero x))
    (step : ∀ {j : ℕ} {Δ : List (Fm PTm j)} (p x i : PTm j), (Δ ⊢[PRAAx] prime p) →
      (Δ ⊢[PRAAx] integral p (inst2 fold i x)) → (Δ ⊢[PRAAx] integral p (inst2 body i x)) →
      (Δ ⊢[PRAAx] integral p (inst2 fold (succ i) x))) :
    Γ ⊢[PRAAx] integral p (inst2 fold N x) := by
  have all : Γ ⊢[PRAAx] .all (le (var 0) (Syn.shift N) ⟶
      integral (Syn.shift p) (inst2 fold (var 0) (Syn.shift x))) := by
    ipra_qfind (⟨le_QF _ _,by simp [integral,dvd,neg,Fm.QF]⟩) [subst_le,subst_integral,subst_inst2]
    · exact .impI h0.wk
    · refine .impI ?_
      let p' := Syn.shift p
      let x' := Syn.shift x
      let N' := Syn.shift N
      let i : PTm (n+1) := var 0
      let Δ := le (succ i) N' :: (le i N' ⟶ integral p' (inst2 fold i x')) :: Γ.map Fm.shift
      have hi : Δ ⊢[PRAAx] lt i N' := Prf.hyp0
      have hp' : Δ ⊢[PRAAx] prime p' := by
        simpa only [Δ,p',Fm.shift,AnalyticNumberTheory.Fermat.subst_prime,Syn.shift] using hp.shift.wk.wk
      have hall : Δ ⊢[PRAAx] integralTerms body p' x' N' := by
        simpa only [Δ,p',x',N',Fm.shift,subst_integralTerms,Syn.shift] using h.shift.wk.wk
      exact step p' x' i hp' (.impE (Prf.hyp1 : Δ ⊢[PRAAx] _) (le_trans (le_succ_self i) hi))
        (integral_at body p' x' N' i hall hi)
  have atN : Γ ⊢[PRAAx] le N N ⟶ integral p (inst2 fold N x) := by
    ipra_simpa_inst [Fm.subst_imp,subst_le,subst_integral,subst_inst2] using all.allE N
  exact .impE atN (le_refl N)

theorem integral_product (body : PTm 2) (p x N : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] integralTerms body p x N) : Γ ⊢[PRAAx] integral p (product body N x) := by
  let fold : PTm 2 := product body (var 0) (var 1)
  have atI {j : ℕ} (i x : PTm j) : inst2 fold i x = product body i x := by
    simp only [fold,inst2,subst_product,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  have result := prefix_integral body fold p x N hp h
    (by rw [atI]; exact integral_congr p (product_zero _ _) (integral_one p hp))
    (by
      intro j Δ q y i hq hi hy
      rw [atI] at hi ⊢
      exact integral_congr q (product_succ body i y) (integral_multiply q _ _ hq hi hy))
  simpa only [atI] using result

theorem integral_sum (body : PTm 2) (p x N : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] integralTerms body p x N) : Γ ⊢[PRAAx] integral p (RationalFiniteSum.sum body N x) := by
  let fold : PTm 2 := RationalFiniteSum.sum body (var 0) (var 1)
  have atI {j : ℕ} (i x : PTm j) : inst2 fold i x = RationalFiniteSum.sum body i x := by
    simp only [fold,inst2,RationalFiniteSum.subst_sum,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  have z : Γ ⊢[PRAAx] denominatorOf (integerCode (ZT.natLit 0)) ≐ (one : PTm n) := by
    exact congrSucc (snd_pair _ _)
  have result := prefix_integral body fold p x N hp h
    (by rw [atI]; exact integral_congr p (RationalFiniteSum.sum_zero _ _) (integral_of_den_one p _ hp z))
    (by
      intro j Δ q y i hq hi hy
      rw [atI] at hi ⊢
      exact integral_congr q (RationalFiniteSum.sum_succ body i y) (integral_add q _ _ hq hi hy))
  simpa only [atI] using result

def integralRow (p A m i : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift m) ⟶ integral (Syn.shift p) (cell (Syn.shift A) (Syn.shift i) (var 0)))
def integralMatrix (p A m : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift m) ⟶ integralRow (Syn.shift p) (Syn.shift A) (Syn.shift m) (var 0))
ipra_subst integralRow [Syn.subst_shift,Syn.shift_subst]
ipra_subst integralMatrix [Syn.subst_shift,Syn.shift_subst]

private theorem integral_cell (p A m i j : PTm n) (h : Γ ⊢[PRAAx] integralMatrix p A m)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) : Γ ⊢[PRAAx] integral p (cell A i j) := by
  have r : Γ ⊢[PRAAx] lt i m ⟶ integralRow p A m i := by
    ipra_simpa_inst [Fm.subst_imp,subst_lt,subst_integralRow] using h.allE i
  have c : Γ ⊢[PRAAx] lt j m ⟶ integral p (cell A i j) := by
    ipra_simpa_inst [Fm.subst_imp,subst_lt,subst_integral,subst_cell] using (Prf.impE r hi).allE j
  exact .impE c hj

private theorem integral_sign (p m w : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] integral p (sign m w) :=
  .orE (parity_cases m w)
    (integral_congr p (sign_even m w Prf.hyp0) (integral_one p hp.wk))
    (integral_congr p (sign_odd m w Prf.hyp0) (integral_negative p scalarOne hp.wk (integral_one p hp.wk)))

private theorem integral_word_product (p A m w : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] integralMatrix p A m) : Γ ⊢[PRAAx] integral p (rawProduct A m w) := by
  apply integral_product factorBody p (factorData A m w) m hp
  refine .allI (.impI ?_)
  let p' := Syn.shift p
  let A' := Syn.shift A
  let m' := Syn.shift m
  let w' := Syn.shift w
  let j : PTm (n+1) := var 0
  let Δ := lt j m' :: Γ.map Fm.shift
  have hj : Δ ⊢[PRAAx] lt j m' := Prf.hyp0
  have hi := digit_bound m' w' j hj
  have h' : Δ ⊢[PRAAx] integralMatrix p' A' m' := by
    simpa only [Δ,p',A',m',Fm.shift,subst_integralMatrix,Syn.shift] using h.shift.wk
  have e := integral_congr p' (factor_body_at A' m' w' j) (integral_cell p' A' m' _ _ h' hi hj)
  simpa only [Δ,p',A',m',w',j,Syn.shift,GaussianScalarDeterminant.subst_factorData] using e

/-- Every term in the actual retained determinant scan has prime-unit
denominator, so the determinant has one as well, including at zero. -/
theorem determinant_integral (p A m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] integralMatrix p A m) : Γ ⊢[PRAAx] integral p (determinant A m) := by
  apply integral_sum signedBody p (pairT A m) (count m) hp
  refine .allI (.impI ?_)
  let p' := Syn.shift p
  let A' := Syn.shift A
  let m' := Syn.shift m
  let j : PTm (n+1) := var 0
  let w := GaussianPolynomialDeterminant.wordCode m' j
  let Δ := lt j (Syn.shift (count m)) :: Γ.map Fm.shift
  have hp' : Δ ⊢[PRAAx] prime p' := by
    simpa only [Δ,p',Fm.shift,AnalyticNumberTheory.Fermat.subst_prime,Syn.shift] using hp.shift.wk
  have h' : Δ ⊢[PRAAx] integralMatrix p' A' m' := by
    simpa only [Δ,p',A',m',Fm.shift,subst_integralMatrix,Syn.shift] using h.shift.wk
  have sg := integral_sign p' m' w hp'
  have D := integral_word_product p' A' m' w hp' h'
  have e := integral_congr p' (signed_body_at A' m' j) (integral_multiply p' _ _ hp' sg D)
  simpa only [Δ,p',A',m',j,Syn.shift,subst_pairT,RationalFiniteSum.term] using e

theorem denominator_valuation_zero (p x : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] integral p x) : Γ ⊢[PRAAx] val p (denominatorOf x) ≐ zero :=
  val_unique hp.andE₁ (Common.pos_of_one_le (denominator_positive x))
    ((one_mul _).eqSymm.eqTrans (congrMul (pw_zero p).eqSymm (.eqRefl _))) h

private def onAxis (A m : PTm n) : PTm n := RationalRowSpanGaussianEmbedding.matrix A m m

def inverseAgreement (A B m : PTm n) : Fm PTm n :=
  scalarCellsEqual (matrixProduct (onAxis A m) (onAxis B m) m) (identityTable m) m

private theorem unit_of_nonnegative_product (p x y : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hx : Γ ⊢[PRAAx] integral p x) (hy : Γ ⊢[PRAAx] integral p y)
    (nx : Γ ⊢[PRAAx] RationalPrimeValuation.nonzero x) (ny : Γ ⊢[PRAAx] RationalPrimeValuation.nonzero y)
    (h : Γ ⊢[PRAAx] RationalArgmin.rationalEq (multiply x y) scalarOne) :
    Γ ⊢[PRAAx] ZT.eq (RationalPrimeValuation.value p x) (ZT.ofNat zero) := by
  have oneVal := RationalPrimeValuation.value_of_representation p scalarOne one (ZT.ofNat one) hp
    (le_congr (.eqRefl _) (zabs_ofNat one).eqSymm (le_refl one)) (le_refl one)
    (normalize_preserves_value _ _ (le_refl one))
  have unit := RationalPrimeValuation.congr_value p (multiply x y) scalarOne hp oneVal.andE₁ h
  have mul := RationalPrimeValuation.value_multiply p x y hp nx ny
  have eq := (ZT.toZ_eq mul.andE₂).symm.trans ((ZT.toZ_eq unit.andE₂).trans (ZT.toZ_eq oneVal.andE₂))
  have dx := denominator_valuation_zero p x hp hx
  have dy := denominator_valuation_zero p y hp hy
  have nxny : Γ ⊢[PRAAx] val p (zabs (numeratorOf x)) + val p (zabs (numeratorOf y)) ≐ zero := by
    have oneNum := (AnalyticNumberTheory.ValuationMul.val_congr p (zabs_ofNat one)).eqTrans (val_one hp.andE₁)
    have d1 := val_one hp.andE₁
    apply deriveNat
    rw [ZT.toZ_add] at eq
    simp only [RationalPrimeValuation.value, ZT.toZ, Q.mk_add, map_add] at eq ⊢
    rw [natEq dx, natEq dy, natEq oneNum, natEq d1] at eq
    simpa only [Q.mk_zero, map_zero, _root_.sub_zero, sub_self] using eq
  have xn := le_antisymm (le_congr (.eqRefl _) nxny (le_add_right _ _)) (zero_le _)
  change Γ ⊢[PRAAx] val p (zabs (numeratorOf x)) + zero ≐ zero + val p (denominatorOf x)
  exact (add_zero _).eqTrans (xn.eqTrans ((zero_add zero).eqSymm.eqTrans (congrAdd (.eqRefl zero) dx.eqSymm)))

/-- Inverting the presented matrix with prime-integral entries certifies
its actual rational determinant as a unit at that prime. -/
theorem determinant_unit_of_integral_inverse (p A B m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (ha : Γ ⊢[PRAAx] integralMatrix p A m)
    (hb : Γ ⊢[PRAAx] integralMatrix p B m) (h : Γ ⊢[PRAAx] inverseAgreement A B m) :
    Γ ⊢[PRAAx] RationalPrimeValuation.nonzero (determinant A m) ⋏
      ZT.eq (RationalPrimeValuation.value p (determinant A m)) (ZT.ofNat zero) := by
  let da := scalarDet (onAxis A m) m
  let db := scalarDet (onAxis B m) m
  have prod : Γ ⊢[PRAAx] qmul da db ≐ GaussianRationalSyntheticDivision.qone :=
    (GaussianScalarDeterminantMultiplication.scalar_det_multiply (onAxis A m) (onAxis B m) m).eqSymm.eqTrans
      (identity_det_of_values _ _ h)
  have na : Γ ⊢[PRAAx] neg (da ≐ qzero) := by
    refine .impI (.impE GaussianRationalCurveFibers.gaussian_one_nonzero
      (prod.wk.eqSymm.eqTrans ?_))
    exact (qmul_congr Prf.hyp0 (.eqRefl db)).eqTrans (qmul_zero_left db)
  have nb : Γ ⊢[PRAAx] neg (db ≐ qzero) := by
    refine .impI (.impE GaussianRationalCurveFibers.gaussian_one_nonzero
      (prod.wk.eqSymm.eqTrans ?_))
    exact (qmul_congr (.eqRefl da) Prf.hyp0).eqTrans (qmul_zero_right da)
  have an := RationalDeterminantPrimeProduct.determinant_numerator_positive A m na
  have bn := RationalDeterminantPrimeProduct.determinant_numerator_positive B m nb
  have eq := (embed_eq_iff (multiply (determinant A m) (determinant B m)) scalarOne).iffMp
    ((embed_multiply _ _).eqTrans
      ((qmul_congr (determinant_embedding A m) (determinant_embedding B m)).eqTrans
        (prod.eqTrans embed_one.eqSymm)))
  exact .andI an (unit_of_nonnegative_product p _ _ hp (determinant_integral p A m hp ha)
    (determinant_integral p B m hp hb) an bn eq)

theorem determinant_unit_of_integral_inverse_closed :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 4
      (prime (var 0) ⟶ integralMatrix (var 0) (var 1) (var 3) ⟶ integralMatrix (var 0) (var 2) (var 3) ⟶
        inverseAgreement (var 1) (var 2) (var 3) ⟶
        RationalPrimeValuation.nonzero (determinant (var 1) (var 3)) ⋏
          ZT.eq (RationalPrimeValuation.value (var 0) (determinant (var 1) (var 3))) (ZT.ofNat zero)) :=
  closeUniv 4 (.impI (.impI (.impI (.impI (determinant_unit_of_integral_inverse _ _ _ _
    Prf.hyp1.wk.wk Prf.hyp1.wk Prf.hyp1 Prf.hyp0)))))

end LeanProofs.IPRA.Analysis.RationalDeterminantPrimeIntegral
