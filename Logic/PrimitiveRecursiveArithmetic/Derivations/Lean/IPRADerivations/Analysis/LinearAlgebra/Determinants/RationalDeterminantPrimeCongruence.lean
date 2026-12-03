import IPRADerivations.Analysis.RationalArithmetic.Representations.RationalPrimeCongruence
import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantPrimeIntegral
import IPRADerivations.Foundations.BoundedSyntax

/-!
# Reducing the actual rational determinant modulo a prime

Matching prime-integral residues in bounded rows and columns give matching
residues of the literal retained determinant program. Both finite folds,
including the original word signs, preserve this relation.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace LeanProofs.IPRA.Analysis.RationalDeterminantPrimeCongruence

open_ipra
open RationalSupMetric (denominatorOf)
open RationalGaussianEmbedding (scalarOne)
open RationalIntegerNormalization (integerCode normalize_unit_denominator)
open RationalPrimeCongruence (congruent congruent_QF of_code_eq add_congruent multiply_congruent
  absoluteCrossDifference subst_absoluteCrossDifference)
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

def sameResidue (p x y : PTm n) : Fm PTm n := integral p x ⋏ integral p y ⋏ congruent p x y
ipra_subst sameResidue

private theorem residue_congr (p : PTm n) {x x' y y' : PTm n}
    (hx : Γ ⊢[PRAAx] x ≐ x') (hy : Γ ⊢[PRAAx] y ≐ y')
    (h : Γ ⊢[PRAAx] sameResidue p x' y') : Γ ⊢[PRAAx] sameResidue p x y := by
  have t := Prf.eqSubst (Γ := Γ) (Ax := PRAAx) (sameResidue (var 0) (var 1) (var 2) : Fm PTm 3)
    ![p,x',y'] ![p,x,y] (fun i => by fin_cases i <;> first | exact hx.eqSymm | exact hy.eqSymm | exact .eqRefl _)
    (by simpa only [subst_sameResidue, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] using h)
  simpa only [subst_sameResidue, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] using t

private theorem same_residue_of_integral (p x : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hx : Γ ⊢[PRAAx] integral p x) : Γ ⊢[PRAAx] sameResidue p x x :=
  .andI hx (.andI hx (of_code_eq p hp (.eqRefl x)))

private theorem integral_of_den_one (p x : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] denominatorOf x ≐ one) : Γ ⊢[PRAAx] integral p x :=
  .impI (.impE (not_dvd_one hp.andE₁).wk (dvd_congr h.wk Prf.hyp0))

private theorem one_integral (p : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] integral p scalarOne :=
  integral_of_den_one p _ hp (normalize_unit_denominator (ZT.ofNat one))

private theorem residue_multiply (p x x' y y' : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hx : Γ ⊢[PRAAx] sameResidue p x x') (hy : Γ ⊢[PRAAx] sameResidue p y y') :
    Γ ⊢[PRAAx] sameResidue p (RationalArithmetic.multiply x y) (RationalArithmetic.multiply x' y') :=
  .andI (integral_multiply p x y hp hx.andE₁ hy.andE₁)
    (.andI (integral_multiply p x' y' hp hx.andE₂.andE₁ hy.andE₂.andE₁)
      (multiply_congruent p x x' y y' hp hx.andE₁ hx.andE₂.andE₁ hy.andE₁ hy.andE₂.andE₁
        hx.andE₂.andE₂ hy.andE₂.andE₂))

private theorem residue_add (p x x' y y' : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hx : Γ ⊢[PRAAx] sameResidue p x x') (hy : Γ ⊢[PRAAx] sameResidue p y y') :
    Γ ⊢[PRAAx] sameResidue p (RationalArithmetic.add x y) (RationalArithmetic.add x' y') :=
  .andI (integral_add p x y hp hx.andE₁ hy.andE₁)
    (.andI (integral_add p x' y' hp hx.andE₂.andE₁ hy.andE₂.andE₁)
      (add_congruent p x x' y y' hp hx.andE₁ hx.andE₂.andE₁ hy.andE₁ hy.andE₂.andE₁
        hx.andE₂.andE₂ hy.andE₂.andE₂))

def terms (body : PTm 2) (p x y N : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶ sameResidue (Syn.shift p)
    (inst2 body (var 0) (Syn.shift x)) (inst2 body (var 0) (Syn.shift y)))
ipra_subst terms [subst_inst2, Syn.subst_shift, Syn.shift_subst]

private theorem terms_at (body : PTm 2) (p x y N i : PTm n)
    (h : Γ ⊢[PRAAx] terms body p x y N) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] sameResidue p (inst2 body i x) (inst2 body i y) := by
  have all : Γ ⊢[PRAAx] lt i N ⟶ sameResidue p (inst2 body i x) (inst2 body i y) := by
    ipra_simpa_inst [Fm.subst_imp,subst_lt,subst_sameResidue,subst_inst2] using h.allE i
  exact .impE all hi

private theorem prefix_residue (body fold : PTm 2) (p x y N : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (h : Γ ⊢[PRAAx] terms body p x y N)
    (h0 : Γ ⊢[PRAAx] sameResidue p (inst2 fold zero x) (inst2 fold zero y))
    (step : ∀ {j : ℕ} {Δ : List (Fm PTm j)} (q a b i : PTm j), (Δ ⊢[PRAAx] prime q) →
      (Δ ⊢[PRAAx] sameResidue q (inst2 fold i a) (inst2 fold i b)) →
      (Δ ⊢[PRAAx] sameResidue q (inst2 body i a) (inst2 body i b)) →
      (Δ ⊢[PRAAx] sameResidue q (inst2 fold (succ i) a) (inst2 fold (succ i) b))) :
    Γ ⊢[PRAAx] sameResidue p (inst2 fold N x) (inst2 fold N y) := by
  have all : Γ ⊢[PRAAx] .all (le (var 0) (Syn.shift N) ⟶
      sameResidue (Syn.shift p) (inst2 fold (var 0) (Syn.shift x)) (inst2 fold (var 0) (Syn.shift y))) := by
    ipra_qfind (⟨le_QF _ _, by simp [sameResidue,integral,dvd,neg,Fm.QF,congruent_QF]⟩)
      [subst_le,subst_sameResidue,subst_inst2]
    · exact .impI h0.wk
    · refine .impI ?_
      let q := Syn.shift p
      let a := Syn.shift x
      let b := Syn.shift y
      let N' := Syn.shift N
      let i : PTm (n+1) := var 0
      let Δ := le (succ i) N' :: (le i N' ⟶ sameResidue q (inst2 fold i a) (inst2 fold i b)) ::
        Γ.map Fm.shift
      have hi : Δ ⊢[PRAAx] lt i N' := Prf.hyp0
      have hq : Δ ⊢[PRAAx] prime q := by
        simpa only [Δ,q,Fm.shift,AnalyticNumberTheory.Fermat.subst_prime,Syn.shift] using hp.shift.wk.wk
      have ht : Δ ⊢[PRAAx] terms body q a b N' := by
        simpa only [Δ,q,a,b,N',Fm.shift,subst_terms,Syn.shift] using h.shift.wk.wk
      exact step q a b i hq (.impE (Prf.hyp1 : Δ ⊢[PRAAx] _) (le_trans (le_succ_self i) hi))
        (terms_at body q a b N' i ht hi)
  have atN : Γ ⊢[PRAAx] le N N ⟶ sameResidue p (inst2 fold N x) (inst2 fold N y) := by
    ipra_simpa_inst [Fm.subst_imp,subst_le,subst_sameResidue,subst_inst2] using all.allE N
  exact .impE atN (le_refl N)

theorem product_residue (body : PTm 2) (p x y N : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] terms body p x y N) : Γ ⊢[PRAAx] sameResidue p (product body N x) (product body N y) := by
  let fold : PTm 2 := product body (var 0) (var 1)
  have atI {j : ℕ} (i x : PTm j) : inst2 fold i x = product body i x := by
    simp only [fold,inst2,RationalScalarDeterminantGaussianEmbedding.subst_product,Syn.subst_var,
      Matrix.cons_val_zero,Matrix.cons_val_one]
  have result := prefix_residue body fold p x y N hp h
    (by
      simp only [atI]
      exact residue_congr p (product_zero _ _) (product_zero _ _)
        (same_residue_of_integral p scalarOne hp (one_integral p hp)))
    (by
      intro j Δ q a b i hq hi ht
      simp only [atI] at hi ⊢
      exact residue_congr q (product_succ body i a) (product_succ body i b) (residue_multiply q _ _ _ _ hq hi ht))
  simpa only [atI] using result

theorem sum_residue (body : PTm 2) (p x y N : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] terms body p x y N) :
    Γ ⊢[PRAAx] sameResidue p (RationalFiniteSum.sum body N x) (RationalFiniteSum.sum body N y) := by
  let fold : PTm 2 := RationalFiniteSum.sum body (var 0) (var 1)
  have atI {j : ℕ} (i x : PTm j) : inst2 fold i x = RationalFiniteSum.sum body i x := by
    simp only [fold,inst2,RationalFiniteSum.subst_sum,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  have z : Γ ⊢[PRAAx] denominatorOf (integerCode (ZT.natLit 0)) ≐ (one : PTm n) :=
    congrSucc (snd_pair _ _)
  have result := prefix_residue body fold p x y N hp h
    (by
      simp only [atI]
      exact residue_congr p (RationalFiniteSum.sum_zero _ _) (RationalFiniteSum.sum_zero _ _)
        (same_residue_of_integral p _ hp (integral_of_den_one p _ hp z)))
    (by
      intro j Δ q a b i hq hi ht
      simp only [atI] at hi ⊢
      exact residue_congr q (RationalFiniteSum.sum_succ body i a) (RationalFiniteSum.sum_succ body i b)
        (residue_add q _ _ _ _ hq hi ht))
  simpa only [atI] using result

def row (p A B m i : PTm n) : Fm PTm n := .all (lt (var 0) (Syn.shift m) ⟶
  sameResidue (Syn.shift p) (cell (Syn.shift A) (Syn.shift i) (var 0)) (cell (Syn.shift B) (Syn.shift i) (var 0)))
def matrix (p A B m : PTm n) : Fm PTm n := .all (lt (var 0) (Syn.shift m) ⟶
  row (Syn.shift p) (Syn.shift A) (Syn.shift B) (Syn.shift m) (var 0))
ipra_subst row [Syn.subst_shift,Syn.shift_subst]
ipra_subst matrix [Syn.subst_shift,Syn.shift_subst]

private def residueSyntax (p x y : PTm n) : BFm n :=
  .and (.not (.eq (rem (denominatorOf x) p) zero))
    (.and (.not (.eq (rem (denominatorOf y) p) zero))
      (.eq (rem (absoluteCrossDifference x y) p) zero))

/-- Check both prime-unit denominators and the signed cross-product
congruence of every pair of corresponding entries. -/
private def matrixSyntax (p A B m : PTm n) : BFm n :=
  .all m (.all (Syn.shift m) (residueSyntax (Syn.shift (Syn.shift p))
    (cell (Syn.shift (Syn.shift A)) (var 1) (var 0))
    (cell (Syn.shift (Syn.shift B)) (var 1) (var 0))))

def matrixResidueBit (p A B m : PTm n) : PTm n :=
  bit (matrixSyntax (var 0) (var 1) (var 2) (var 3)) ![p,A,B,m]

theorem matrix_residue_bit_sound (p A B m : PTm n) (h : Γ ⊢[PRAAx] matrixResidueBit p A B m ≐ one) :
    Γ ⊢[PRAAx] matrix p A B m := by
  have reflected := (bounded_reflection (matrixSyntax (var 0) (var 1) (var 2) (var 3)) ![p,A,B,m]).iffMp h
  simpa only [matrixSyntax,residueSyntax,formula,matrix,row,sameResidue,integral,congruent,
    dvd,Fm.subst_all,Fm.subst_imp,Fm.subst_and,subst_neg,Fm.subst_eq,subst_lt,rem,subst_ap2,PTm.subst_zero,
    RationalSupMetric.subst_denominatorOf,subst_cell,subst_absoluteCrossDifference,Syn.subst_var,
    Syn.up_zero,Syn.up_succ,Syn.up_one,Syn.shift_var,Fin.succ_zero_eq_one,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons] using reflected

private theorem cell_residue (p A B m i j : PTm n) (h : Γ ⊢[PRAAx] matrix p A B m)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] sameResidue p (cell A i j) (cell B i j) := by
  have r : Γ ⊢[PRAAx] lt i m ⟶ row p A B m i := by
    ipra_simpa_inst [Fm.subst_imp,subst_lt,subst_row] using h.allE i
  have c : Γ ⊢[PRAAx] lt j m ⟶ sameResidue p (cell A i j) (cell B i j) := by
    ipra_simpa_inst [Fm.subst_imp,subst_lt,subst_sameResidue,subst_cell] using (Prf.impE r hi).allE j
  exact .impE c hj

private theorem sign_residue (p m w : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] sameResidue p (sign m w) (sign m w) := by
  refine .orE (parity_cases m w) ?_ ?_
  · have e := sign_even (Γ := _ :: Γ) m w Prf.hyp0
    exact residue_congr p e e (same_residue_of_integral p scalarOne hp.wk (one_integral p hp.wk))
  · have e := sign_odd (Γ := _ :: Γ) m w Prf.hyp0
    exact residue_congr p e e (same_residue_of_integral p _ hp.wk
      (integral_negative p scalarOne hp.wk (one_integral p hp.wk)))

private theorem word_residue (p A B m w : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] matrix p A B m) : Γ ⊢[PRAAx] sameResidue p (rawProduct A m w) (rawProduct B m w) := by
  apply product_residue factorBody p (factorData A m w) (factorData B m w) m hp
  refine .allI (.impI ?_)
  let p' := Syn.shift p
  let A' := Syn.shift A
  let B' := Syn.shift B
  let m' := Syn.shift m
  let w' := Syn.shift w
  let j : PTm (n+1) := var 0
  let Δ := lt j m' :: Γ.map Fm.shift
  have hj : Δ ⊢[PRAAx] lt j m' := Prf.hyp0
  have hi := digit_bound m' w' j hj
  have h' : Δ ⊢[PRAAx] matrix p' A' B' m' := by
    simpa only [Δ,p',A',B',m',Fm.shift,subst_matrix,Syn.shift] using h.shift.wk
  have e := residue_congr p' (factor_body_at A' m' w' j) (factor_body_at B' m' w' j)
    (cell_residue p' A' B' m' _ _ h' hi hj)
  simpa only [Δ,p',A',B',m',w',j,Syn.shift,GaussianScalarDeterminant.subst_factorData] using e

theorem determinant_residue (p A B m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] matrix p A B m) : Γ ⊢[PRAAx] sameResidue p (determinant A m) (determinant B m) := by
  apply sum_residue signedBody p (pairT A m) (pairT B m) (count m) hp
  refine .allI (.impI ?_)
  let p' := Syn.shift p
  let A' := Syn.shift A
  let B' := Syn.shift B
  let m' := Syn.shift m
  let j : PTm (n+1) := var 0
  let w := GaussianPolynomialDeterminant.wordCode m' j
  let Δ := lt j (Syn.shift (count m)) :: Γ.map Fm.shift
  have hp' : Δ ⊢[PRAAx] prime p' := by
    simpa only [Δ,p',Fm.shift,AnalyticNumberTheory.Fermat.subst_prime,Syn.shift] using hp.shift.wk
  have h' : Δ ⊢[PRAAx] matrix p' A' B' m' := by
    simpa only [Δ,p',A',B',m',Fm.shift,subst_matrix,Syn.shift] using h.shift.wk
  have sg := sign_residue p' m' w hp'
  have D := word_residue p' A' B' m' w hp' h'
  have e := residue_congr p' (signed_body_at A' m' j) (signed_body_at B' m' j)
    (residue_multiply p' _ _ _ _ hp' sg D)
  simpa only [Δ,p',A',B',m',j,Syn.shift,subst_pairT,RationalFiniteSum.term] using e

theorem determinant_residue_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 4
    (prime (var 0) ⟶ matrix (var 0) (var 1) (var 2) (var 3) ⟶
      sameResidue (var 0) (determinant (var 1) (var 3)) (determinant (var 2) (var 3))) :=
  closeUniv 4 (.impI (.impI (determinant_residue _ _ _ _ Prf.hyp1 Prf.hyp0)))

end LeanProofs.IPRA.Analysis.RationalDeterminantPrimeCongruence
