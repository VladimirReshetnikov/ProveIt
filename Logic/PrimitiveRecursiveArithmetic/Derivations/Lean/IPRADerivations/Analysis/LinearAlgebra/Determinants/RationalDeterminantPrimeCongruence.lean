import IPRADerivations.Analysis.RationalArithmetic.Representations.RationalPrimeCongruence
import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantPrimeIntegral
import IPRADerivations.Foundations.BoundedSyntax

/-!
# Reducing the actual rational determinant modulo a prime

Matching prime-integral residues modulo a prime power in bounded rows
and columns give matching residues of the literal retained determinant
program. Once the checked precision exceeds the reference determinant
valuation, its value transfers to the other determinant.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace LeanProofs.IPRA.Analysis.RationalDeterminantPrimeCongruence

open_ipra
open RationalSupMetric (denominatorOf)
open RationalGaussianEmbedding (scalarOne)
open RationalIntegerNormalization (integerCode normalize_unit_denominator)
open RationalNormalForm (denominator_positive)
open RationalPrimeCongruence (congruent congruent_QF of_code_eq_modulus add_congruent_modulus
  multiply_congruent_modulus modulus_coprime_of_prime_power value_of_prime_power_congruence
  absoluteCrossDifference subst_absoluteCrossDifference)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val pw_pos')
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula bit bounded_reflection)
open RationalDeterminantPrimeIntegral (integral integral_add integral_multiply integral_negative)
open RationalScalarDeterminantGaussianEmbedding (determinant product product_zero product_succ
  signedTerm signedBody signed_body_at rawProduct sign sign_even sign_odd)
open GaussianScalarDeterminant (factorBody factorData factor_body_at)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (count digit_bound parity_cases)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.ValuationMul (not_dvd_one)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def sameResidueModulo (p M x y : PTm n) : Fm PTm n :=
  integral p x ⋏ integral p y ⋏ congruent M x y
ipra_subst sameResidueModulo

def sameResidue (p x y : PTm n) : Fm PTm n := sameResidueModulo p p x y
ipra_subst sameResidue

private theorem residue_congr (p M : PTm n) {x x' y y' : PTm n}
    (hx : Γ ⊢[PRAAx] x ≐ x') (hy : Γ ⊢[PRAAx] y ≐ y')
    (h : Γ ⊢[PRAAx] sameResidueModulo p M x' y') : Γ ⊢[PRAAx] sameResidueModulo p M x y := by
  have t := Prf.eqSubst (Γ := Γ) (Ax := PRAAx) (sameResidueModulo (var 0) (var 1) (var 2) (var 3) : Fm PTm 4)
    ![p,M,x',y'] ![p,M,x,y] (fun i => by fin_cases i <;> first | exact hx.eqSymm | exact hy.eqSymm | exact .eqRefl _)
    (by simpa only [subst_sameResidueModulo, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] using h)
  simpa only [subst_sameResidueModulo, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] using t

private theorem modulus_positive {p M k : PTm n} (hp : Γ ⊢[PRAAx] prime p) (hM : Γ ⊢[PRAAx] M ≐ pw p k) :
    Γ ⊢[PRAAx] M ≐ succ (pred M) :=
  Common.pos_of_one_le (le_congr (.eqRefl _) hM.eqSymm
    (Common.one_le_of_pos (pw_pos' (Common.pos_of_two_le hp.andE₁) k)))

private theorem same_residue_of_integral (p M x : PTm n)
    (hM : Γ ⊢[PRAAx] M ≐ succ (pred M)) (hx : Γ ⊢[PRAAx] integral p x) :
    Γ ⊢[PRAAx] sameResidueModulo p M x x :=
  .andI hx (.andI hx (of_code_eq_modulus M hM (.eqRefl x)))

private theorem integral_of_den_one (p x : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] denominatorOf x ≐ one) : Γ ⊢[PRAAx] integral p x :=
  .impI (.impE (not_dvd_one hp.andE₁).wk (dvd_congr h.wk Prf.hyp0))

private theorem one_integral (p : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] integral p scalarOne :=
  integral_of_den_one p _ hp (normalize_unit_denominator (ZT.ofNat one))

private theorem residue_multiply (p M k x x' y y' : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hM : Γ ⊢[PRAAx] M ≐ pw p k)
    (hx : Γ ⊢[PRAAx] sameResidueModulo p M x x') (hy : Γ ⊢[PRAAx] sameResidueModulo p M y y') :
    Γ ⊢[PRAAx] sameResidueModulo p M (RationalArithmetic.multiply x y) (RationalArithmetic.multiply x' y') := by
  have cp (z : PTm n) (h : Γ ⊢[PRAAx] integral p z) : Γ ⊢[PRAAx] gcd M (denominatorOf z) ≐ one :=
    modulus_coprime_of_prime_power p M k _ hp hM (denominator_positive z) h
  exact .andI (integral_multiply p x y hp hx.andE₁ hy.andE₁)
    (.andI (integral_multiply p x' y' hp hx.andE₂.andE₁ hy.andE₂.andE₁)
      (multiply_congruent_modulus M x x' y y' (modulus_positive hp hM)
        (cp x hx.andE₁) (cp x' hx.andE₂.andE₁) (cp y hy.andE₁) (cp y' hy.andE₂.andE₁) hx.andE₂.andE₂ hy.andE₂.andE₂))

private theorem residue_add (p M k x x' y y' : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hM : Γ ⊢[PRAAx] M ≐ pw p k)
    (hx : Γ ⊢[PRAAx] sameResidueModulo p M x x') (hy : Γ ⊢[PRAAx] sameResidueModulo p M y y') :
    Γ ⊢[PRAAx] sameResidueModulo p M (RationalArithmetic.add x y) (RationalArithmetic.add x' y') := by
  have cp (z : PTm n) (h : Γ ⊢[PRAAx] integral p z) : Γ ⊢[PRAAx] gcd M (denominatorOf z) ≐ one :=
    modulus_coprime_of_prime_power p M k _ hp hM (denominator_positive z) h
  exact .andI (integral_add p x y hp hx.andE₁ hy.andE₁)
    (.andI (integral_add p x' y' hp hx.andE₂.andE₁ hy.andE₂.andE₁)
      (add_congruent_modulus M x x' y y' (modulus_positive hp hM)
        (cp x hx.andE₁) (cp x' hx.andE₂.andE₁) (cp y hy.andE₁) (cp y' hy.andE₂.andE₁) hx.andE₂.andE₂ hy.andE₂.andE₂))

def terms (body : PTm 2) (p M x y N : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶ sameResidueModulo (Syn.shift p) (Syn.shift M)
    (inst2 body (var 0) (Syn.shift x)) (inst2 body (var 0) (Syn.shift y)))
ipra_subst terms [subst_inst2, Syn.subst_shift, Syn.shift_subst]

private theorem terms_at (body : PTm 2) (p M x y N i : PTm n)
    (h : Γ ⊢[PRAAx] terms body p M x y N) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] sameResidueModulo p M (inst2 body i x) (inst2 body i y) := by
  have all : Γ ⊢[PRAAx] lt i N ⟶ sameResidueModulo p M (inst2 body i x) (inst2 body i y) := by
    ipra_simpa_inst [Fm.subst_imp,subst_lt,subst_sameResidueModulo,subst_inst2] using h.allE i
  exact .impE all hi

private theorem prefix_residue (body fold : PTm 2) (p M k x y N : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hM : Γ ⊢[PRAAx] M ≐ pw p k) (h : Γ ⊢[PRAAx] terms body p M x y N)
    (h0 : Γ ⊢[PRAAx] sameResidueModulo p M (inst2 fold zero x) (inst2 fold zero y))
    (step : ∀ {j : ℕ} {Δ : List (Fm PTm j)} (q L t a b i : PTm j), (Δ ⊢[PRAAx] prime q) → (Δ ⊢[PRAAx] L ≐ pw q t) →
      (Δ ⊢[PRAAx] sameResidueModulo q L (inst2 fold i a) (inst2 fold i b)) →
      (Δ ⊢[PRAAx] sameResidueModulo q L (inst2 body i a) (inst2 body i b)) →
      (Δ ⊢[PRAAx] sameResidueModulo q L (inst2 fold (succ i) a) (inst2 fold (succ i) b))) :
    Γ ⊢[PRAAx] sameResidueModulo p M (inst2 fold N x) (inst2 fold N y) := by
  have all : Γ ⊢[PRAAx] .all (le (var 0) (Syn.shift N) ⟶
      sameResidueModulo (Syn.shift p) (Syn.shift M) (inst2 fold (var 0) (Syn.shift x)) (inst2 fold (var 0) (Syn.shift y))) := by
    ipra_qfind (⟨le_QF _ _, by simp [sameResidueModulo,integral,dvd,neg,Fm.QF,congruent_QF]⟩)
      [subst_le,subst_sameResidueModulo,subst_inst2]
    · exact .impI h0.wk
    · refine .impI ?_
      let q := Syn.shift p
      let L := Syn.shift M
      let t := Syn.shift k
      let a := Syn.shift x
      let b := Syn.shift y
      let N' := Syn.shift N
      let i : PTm (n+1) := var 0
      let Δ := le (succ i) N' :: (le i N' ⟶ sameResidueModulo q L (inst2 fold i a) (inst2 fold i b)) ::
        Γ.map Fm.shift
      have hi : Δ ⊢[PRAAx] lt i N' := Prf.hyp0
      have hq : Δ ⊢[PRAAx] prime q := by
        simpa only [Δ,q,Fm.shift,AnalyticNumberTheory.Fermat.subst_prime,Syn.shift] using hp.shift.wk.wk
      have hL : Δ ⊢[PRAAx] L ≐ pw q t := by
        simpa only [Δ,q,L,t,Fm.shift,Fm.subst_eq,Syn.shift,pw,subst_ap2] using hM.shift.wk.wk
      have ht : Δ ⊢[PRAAx] terms body q L a b N' := by
        simpa only [Δ,q,L,a,b,N',Fm.shift,subst_terms,Syn.shift] using h.shift.wk.wk
      exact step q L t a b i hq hL (.impE (Prf.hyp1 : Δ ⊢[PRAAx] _) (le_trans (le_succ_self i) hi))
        (terms_at body q L a b N' i ht hi)
  have atN : Γ ⊢[PRAAx] le N N ⟶ sameResidueModulo p M (inst2 fold N x) (inst2 fold N y) := by
    ipra_simpa_inst [Fm.subst_imp,subst_le,subst_sameResidueModulo,subst_inst2] using all.allE N
  exact .impE atN (le_refl N)

theorem product_residue (body : PTm 2) (p M k x y N : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hM : Γ ⊢[PRAAx] M ≐ pw p k)
    (h : Γ ⊢[PRAAx] terms body p M x y N) : Γ ⊢[PRAAx] sameResidueModulo p M (product body N x) (product body N y) := by
  let fold : PTm 2 := product body (var 0) (var 1)
  have atI {j : ℕ} (i x : PTm j) : inst2 fold i x = product body i x := by
    simp only [fold,inst2,RationalScalarDeterminantGaussianEmbedding.subst_product,Syn.subst_var,
      Matrix.cons_val_zero,Matrix.cons_val_one]
  have result := prefix_residue body fold p M k x y N hp hM h
    (by
      simp only [atI]
      exact residue_congr p M (product_zero _ _) (product_zero _ _)
        (same_residue_of_integral p M scalarOne (modulus_positive hp hM) (one_integral p hp)))
    (by
      intro j Δ q L t a b i hq hL hi ht
      simp only [atI] at hi ⊢
      exact residue_congr q L (product_succ body i a) (product_succ body i b) (residue_multiply q L t _ _ _ _ hq hL hi ht))
  simpa only [atI] using result

theorem sum_residue (body : PTm 2) (p M k x y N : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hM : Γ ⊢[PRAAx] M ≐ pw p k)
    (h : Γ ⊢[PRAAx] terms body p M x y N) :
    Γ ⊢[PRAAx] sameResidueModulo p M (RationalFiniteSum.sum body N x) (RationalFiniteSum.sum body N y) := by
  let fold : PTm 2 := RationalFiniteSum.sum body (var 0) (var 1)
  have atI {j : ℕ} (i x : PTm j) : inst2 fold i x = RationalFiniteSum.sum body i x := by
    simp only [fold,inst2,RationalFiniteSum.subst_sum,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  have z : Γ ⊢[PRAAx] denominatorOf (integerCode (ZT.natLit 0)) ≐ (one : PTm n) :=
    congrSucc (snd_pair _ _)
  have result := prefix_residue body fold p M k x y N hp hM h
    (by
      simp only [atI]
      exact residue_congr p M (RationalFiniteSum.sum_zero _ _) (RationalFiniteSum.sum_zero _ _)
        (same_residue_of_integral p M _ (modulus_positive hp hM) (integral_of_den_one p _ hp z)))
    (by
      intro j Δ q L t a b i hq hL hi ht
      simp only [atI] at hi ⊢
      exact residue_congr q L (RationalFiniteSum.sum_succ body i a) (RationalFiniteSum.sum_succ body i b)
        (residue_add q L t _ _ _ _ hq hL hi ht))
  simpa only [atI] using result

def rowModulo (p M A B m i : PTm n) : Fm PTm n := .all (lt (var 0) (Syn.shift m) ⟶
  sameResidueModulo (Syn.shift p) (Syn.shift M)
    (cell (Syn.shift A) (Syn.shift i) (var 0)) (cell (Syn.shift B) (Syn.shift i) (var 0)))
def matrixModulo (p M A B m : PTm n) : Fm PTm n := .all (lt (var 0) (Syn.shift m) ⟶
  rowModulo (Syn.shift p) (Syn.shift M) (Syn.shift A) (Syn.shift B) (Syn.shift m) (var 0))
ipra_subst rowModulo [Syn.subst_shift,Syn.shift_subst]
ipra_subst matrixModulo [Syn.subst_shift,Syn.shift_subst]

def matrix (p A B m : PTm n) : Fm PTm n := matrixModulo p p A B m
ipra_subst matrix

private def residueSyntax (p M x y : PTm n) : BFm n :=
  .and (.not (.eq (rem (denominatorOf x) p) zero))
    (.and (.not (.eq (rem (denominatorOf y) p) zero))
      (.eq (rem (absoluteCrossDifference x y) M) zero))

/-- Check both prime-unit denominators and the signed cross-product
congruence of every pair of corresponding entries. -/
private def matrixSyntax (p M A B m : PTm n) : BFm n :=
  .all m (.all (Syn.shift m) (residueSyntax (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift M))
    (cell (Syn.shift (Syn.shift A)) (var 1) (var 0))
    (cell (Syn.shift (Syn.shift B)) (var 1) (var 0))))

def matrixResidueModuloBit (p M A B m : PTm n) : PTm n :=
  bit (matrixSyntax (var 0) (var 1) (var 2) (var 3) (var 4)) ![p,M,A,B,m]

theorem matrix_residue_modulo_bit_sound (p M A B m : PTm n)
    (h : Γ ⊢[PRAAx] matrixResidueModuloBit p M A B m ≐ one) :
    Γ ⊢[PRAAx] matrixModulo p M A B m := by
  have reflected :=
    (bounded_reflection (matrixSyntax (var 0) (var 1) (var 2) (var 3) (var 4)) ![p,M,A,B,m]).iffMp h
  simpa only [matrixSyntax,residueSyntax,formula,matrixModulo,rowModulo,sameResidueModulo,integral,congruent,
    dvd,Fm.subst_all,Fm.subst_imp,Fm.subst_and,subst_neg,Fm.subst_eq,subst_lt,rem,subst_ap2,PTm.subst_zero,
    RationalSupMetric.subst_denominatorOf,subst_cell,subst_absoluteCrossDifference,Syn.subst_var,
    Syn.up_zero,Syn.up_succ,Syn.up_one,Syn.shift_var,Fin.succ_zero_eq_one,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four,Matrix.head_cons,Matrix.tail_cons] using reflected

def matrixResidueBit (p A B m : PTm n) : PTm n := matrixResidueModuloBit p p A B m

theorem matrix_residue_bit_sound (p A B m : PTm n) (h : Γ ⊢[PRAAx] matrixResidueBit p A B m ≐ one) :
    Γ ⊢[PRAAx] matrix p A B m := matrix_residue_modulo_bit_sound p p A B m h

private theorem cell_residue (p M A B m i j : PTm n) (h : Γ ⊢[PRAAx] matrixModulo p M A B m)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] sameResidueModulo p M (cell A i j) (cell B i j) := by
  have r : Γ ⊢[PRAAx] lt i m ⟶ rowModulo p M A B m i := by
    ipra_simpa_inst [Fm.subst_imp,subst_lt,subst_rowModulo] using h.allE i
  have c : Γ ⊢[PRAAx] lt j m ⟶ sameResidueModulo p M (cell A i j) (cell B i j) := by
    ipra_simpa_inst [Fm.subst_imp,subst_lt,subst_sameResidueModulo,subst_cell] using (Prf.impE r hi).allE j
  exact .impE c hj

private theorem sign_residue (p M m w : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hM : Γ ⊢[PRAAx] M ≐ succ (pred M)) :
    Γ ⊢[PRAAx] sameResidueModulo p M (sign m w) (sign m w) := by
  refine .orE (parity_cases m w) ?_ ?_
  · have e := sign_even (Γ := _ :: Γ) m w Prf.hyp0
    exact residue_congr p M e e (same_residue_of_integral p M scalarOne hM.wk (one_integral p hp.wk))
  · have e := sign_odd (Γ := _ :: Γ) m w Prf.hyp0
    exact residue_congr p M e e (same_residue_of_integral p M _ hM.wk
      (integral_negative p scalarOne hp.wk (one_integral p hp.wk)))

private theorem word_residue (p M k A B m w : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hM : Γ ⊢[PRAAx] M ≐ pw p k)
    (h : Γ ⊢[PRAAx] matrixModulo p M A B m) : Γ ⊢[PRAAx] sameResidueModulo p M (rawProduct A m w) (rawProduct B m w) := by
  apply product_residue factorBody p M k (factorData A m w) (factorData B m w) m hp hM
  refine .allI (.impI ?_)
  let p' := Syn.shift p
  let M' := Syn.shift M
  let A' := Syn.shift A
  let B' := Syn.shift B
  let m' := Syn.shift m
  let w' := Syn.shift w
  let j : PTm (n+1) := var 0
  let Δ := lt j m' :: Γ.map Fm.shift
  have hj : Δ ⊢[PRAAx] lt j m' := Prf.hyp0
  have hi := digit_bound m' w' j hj
  have h' : Δ ⊢[PRAAx] matrixModulo p' M' A' B' m' := by
    simpa only [Δ,p',M',A',B',m',Fm.shift,subst_matrixModulo,Syn.shift] using h.shift.wk
  have e := residue_congr p' M' (factor_body_at A' m' w' j) (factor_body_at B' m' w' j)
    (cell_residue p' M' A' B' m' _ _ h' hi hj)
  simpa only [Δ,p',M',A',B',m',w',j,Syn.shift,GaussianScalarDeterminant.subst_factorData] using e

theorem determinant_residue_modulo (p M k A B m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hM : Γ ⊢[PRAAx] M ≐ pw p k)
    (h : Γ ⊢[PRAAx] matrixModulo p M A B m) : Γ ⊢[PRAAx] sameResidueModulo p M (determinant A m) (determinant B m) := by
  apply sum_residue signedBody p M k (pairT A m) (pairT B m) (count m) hp hM
  refine .allI (.impI ?_)
  let p' := Syn.shift p
  let M' := Syn.shift M
  let A' := Syn.shift A
  let B' := Syn.shift B
  let m' := Syn.shift m
  let j : PTm (n+1) := var 0
  let w := GaussianPolynomialDeterminant.wordCode m' j
  let Δ := lt j (Syn.shift (count m)) :: Γ.map Fm.shift
  have hp' : Δ ⊢[PRAAx] prime p' := by
    simpa only [Δ,p',Fm.shift,AnalyticNumberTheory.Fermat.subst_prime,Syn.shift] using hp.shift.wk
  have h' : Δ ⊢[PRAAx] matrixModulo p' M' A' B' m' := by
    simpa only [Δ,p',M',A',B',m',Fm.shift,subst_matrixModulo,Syn.shift] using h.shift.wk
  have hM' : Δ ⊢[PRAAx] M' ≐ pw p' (Syn.shift k) := by
    simpa only [Δ,p',M',Fm.shift,Fm.subst_eq,Syn.shift,pw,subst_ap2] using hM.shift.wk
  have sg := sign_residue p' M' m' w hp' (modulus_positive hp' hM')
  have D := word_residue p' M' (Syn.shift k) A' B' m' w hp' hM' h'
  have e := residue_congr p' M' (signed_body_at A' m' j) (signed_body_at B' m' j)
    (residue_multiply p' M' (Syn.shift k) _ _ _ _ hp' hM' sg D)
  simpa only [Δ,p',M',A',B',m',j,Syn.shift,subst_pairT,RationalFiniteSum.term] using e

theorem determinant_residue (p A B m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] matrix p A B m) : Γ ⊢[PRAAx] sameResidue p (determinant A m) (determinant B m) :=
  determinant_residue_modulo p p one A B m hp (Common.pw_one p).eqSymm h

theorem determinant_valuation_of_precision (p k A B m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] matrixModulo p (pw p k) A B m)
    (hB : Γ ⊢[PRAAx] RationalPrimeValuation.nonzero (determinant B m))
    (hprec : Γ ⊢[PRAAx] lt (val p (zabs (RationalSupMetric.numeratorOf (determinant B m)))) k) :
    Γ ⊢[PRAAx] RationalPrimeValuation.nonzero (determinant A m) ⋏
      ZT.eq (RationalPrimeValuation.value p (determinant A m)) (RationalPrimeValuation.value p (determinant B m)) := by
  have hdet := determinant_residue_modulo p (pw p k) k A B m hp (.eqRefl _) h
  exact value_of_prime_power_congruence p k _ _ hp hdet.andE₁ hdet.andE₂.andE₁ hB hprec hdet.andE₂.andE₂

theorem determinant_residue_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 4
    (prime (var 0) ⟶ matrix (var 0) (var 1) (var 2) (var 3) ⟶
      sameResidue (var 0) (determinant (var 1) (var 3)) (determinant (var 2) (var 3))) :=
  closeUniv 4 (.impI (.impI (determinant_residue _ _ _ _ Prf.hyp1 Prf.hyp0)))

theorem actual_determinant_valuation_of_precision_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 5
    (prime (var 0) ⟶ matrixResidueModuloBit (var 0) (pw (var 0) (var 1)) (var 2) (var 3) (var 4) ≐ one ⟶
      RationalPrimeValuation.nonzero (determinant (var 3) (var 4)) ⟶
      lt (val (var 0) (zabs (RationalSupMetric.numeratorOf (determinant (var 3) (var 4))))) (var 1) ⟶
      RationalPrimeValuation.nonzero (determinant (var 2) (var 4)) ⋏
        ZT.eq (RationalPrimeValuation.value (var 0) (determinant (var 2) (var 4)))
          (RationalPrimeValuation.value (var 0) (determinant (var 3) (var 4)))) :=
  closeUniv 5 (.impI (.impI (.impI (.impI
    (determinant_valuation_of_precision _ _ _ _ _ Prf.hyp1.wk.wk
      (matrix_residue_modulo_bit_sound _ _ _ _ _ hyp2) Prf.hyp1 Prf.hyp0)))))

/-- One more digit than the prime valuation of the reference numerator.
Both determinants have prime-unit denominators when the comparison passes. -/
def referencePrecision (p B m : PTm n) : PTm n :=
  succ (val p (zabs (RationalSupMetric.numeratorOf (determinant B m))))

def referenceResidueBit (p A B m : PTm n) : PTm n :=
  matrixResidueModuloBit p (pw p (referencePrecision p B m)) A B m

theorem determinant_valuation_of_reference (p A B m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hB : Γ ⊢[PRAAx] RationalPrimeValuation.nonzero (determinant B m))
    (h : Γ ⊢[PRAAx] referenceResidueBit p A B m ≐ one) :
    Γ ⊢[PRAAx] RationalPrimeValuation.nonzero (determinant A m) ⋏
      ZT.eq (RationalPrimeValuation.value p (determinant A m)) (RationalPrimeValuation.value p (determinant B m)) :=
  determinant_valuation_of_precision p (referencePrecision p B m) A B m hp
    (matrix_residue_modulo_bit_sound _ _ _ _ _ h) hB (le_refl _)

end LeanProofs.IPRA.Analysis.RationalDeterminantPrimeCongruence
