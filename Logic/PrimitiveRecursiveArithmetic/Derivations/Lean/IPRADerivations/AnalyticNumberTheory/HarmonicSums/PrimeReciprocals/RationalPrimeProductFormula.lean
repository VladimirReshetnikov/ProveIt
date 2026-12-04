import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.FactorVector
import IPRADerivations.Analysis.RationalArithmetic.Representations.RationalNormalForm

/-!
# The finite rational product formula

For a nonzero rational with unsigned numerator `a` and positive denominator
`d`, the positive valuation part at `p` is `v_p(a) ∸ v_p(d)`. Its negative
part exchanges the arguments. Products of these natural powers give a
cleared product formula. A prime cutoff covering the denominator is already
enough for the direction used in a finite-support height estimate.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace LeanProofs.IPRA.AnalyticNumberTheory.RationalPrimeProductFormula

open_ipra
open Valuation (isP val)
open FactorVector (R)
open LeanProofs.IPRA.Analysis.RationalSupMetric (numeratorOf denominatorOf)
open LeanProofs.IPRA.Analysis.RationalNormalForm (denominator_positive)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_le')
open LeanProofs.IPRA.Foundations.GapDecision (zabs)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The upward valuation contribution of `a/d` at the candidate prime `p`. -/
def placeFactor (p a d : PTm n) : PTm n := pw p (isP p * monus (val p a) (val p d))
def placeBody : PTm 3 := placeFactor (var 0) (var 1) (var 2)
def placeProduct (N a d : PTm n) : PTm n := ap3 (prod2F placeBody) N a d
ipra_subst placeFactor [FactorVector.subst_isP, FactorVector.subst_val]
ipra_subst placeProduct

@[simp] theorem place_body_at (p a d : PTm n) : inst3 placeBody p a d = placeFactor p a d := by
  simp only [placeBody,inst3,subst_placeFactor,Syn.subst_var,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]

private theorem monus_balance (a b : PTm n) : Γ ⊢[PRAAx] a + monus b a ≐ b + monus a b := by
  refine .orE (le_total a b) ?_ ?_
  · exact (eq_add_of_le Prf.hyp0).eqSymm.eqTrans
      ((congrAdd (.eqRefl _) Prf.hyp0).eqTrans (add_zero _)).eqSymm
  · exact ((congrAdd (.eqRefl _) Prf.hyp0).eqTrans (add_zero _)).eqTrans (eq_add_of_le Prf.hyp0)

private theorem place_balance (p a d : PTm n) : Γ ⊢[PRAAx]
    pw p (isP p * val p a) * placeFactor p d a ≐
      pw p (isP p * val p d) * placeFactor p a d := by
  let u := val p a
  let v := val p d
  have exponents : Γ ⊢[PRAAx] isP p * u + isP p * monus v u ≐ isP p * v + isP p * monus u v := by
    exact (by ipra_ring : Γ ⊢[PRAAx] isP p * u + isP p * monus v u ≐ isP p * (u + monus v u)).eqTrans
      ((congrMul (.eqRefl _) (monus_balance u v)).eqTrans (by ipra_ring))
  exact (pw_add _ _ _).eqSymm.eqTrans
    ((congrAp2 powF exponents (.eqRefl p)).eqTrans (pw_add _ _ _))

private def originalFactor : PTm 3 := Syn.subst ![var 0, var 2] FactorVector.fB

private theorem original_at (p a d : PTm n) :
    inst3 originalFactor p a d = pw p (isP p * val p d) :=
  (inst3_ignore_parameter FactorVector.fB p a d).trans (FactorVector.inst2_fB p d)

private theorem original_product (N a d : PTm n) : Γ ⊢[PRAAx]
    ap3 (prod2F originalFactor) N a d ≐ R N d :=
  prod2_eq_prod_ignore_parameter FactorVector.fB N a d

/-- Separate the positive and negative parts over any common prime cut. -/
theorem prefix_balance (N a d : PTm n) : Γ ⊢[PRAAx]
    R N a * placeProduct N d a ≐ R N d * placeProduct N a d := by
  have terms : Γ ⊢[PRAAx] ap3 (prod2F (originalFactor * placeBody)) N d a ≐
      ap3 (prod2F (originalFactor * placeBody)) N a d := by
    refine prod2_congr_bounded _ _ _ _ _ _ _ (.allI (.impI ?_))
    simpa only [EulerProduct.inst3_mul',original_at,place_body_at] using
      (place_balance (Γ := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift) (var 0) (Syn.shift a) (Syn.shift d))
  have left := (prod2_mul (Γ := Γ) originalFactor placeBody N d a).eqTrans
    (congrMul (original_product N d a) (.eqRefl _))
  have right := (prod2_mul (Γ := Γ) originalFactor placeBody N a d).eqTrans
    (congrMul (original_product N a d) (.eqRefl _))
  exact left.eqSymm.eqTrans (terms.eqTrans right)

/-- Cleared product formula when the cutoff contains both prime supports. -/
theorem finite_product_formula (N a d : PTm n)
    (ha : Γ ⊢[PRAAx] le one a) (hd : Γ ⊢[PRAAx] le one d)
    (haN : Γ ⊢[PRAAx] lt a N) (hdN : Γ ⊢[PRAAx] lt d N) : Γ ⊢[PRAAx]
    a * placeProduct N d a ≐ d * placeProduct N a d :=
  (congrMul (FactorVector.reconstruct (Common.pos_of_one_le ha) haN).eqSymm (.eqRefl _)).eqTrans
    ((prefix_balance N a d).eqTrans (congrMul (FactorVector.reconstruct (Common.pos_of_one_le hd) hdN) (.eqRefl _)))

/-- Omitting numerator primes can only decrease the retained ratio.
The denominator hypothesis detects full coverage even below its value. -/
theorem finite_product_le_of_denominator_covered (N a d : PTm n)
    (ha : Γ ⊢[PRAAx] le one a) (hd : Γ ⊢[PRAAx] R N d ≐ d) : Γ ⊢[PRAAx]
    le (d * placeProduct N a d) (a * placeProduct N d a) := by
  have hpos := Common.pos_of_one_le ha
  have hdiv := (FactorVector.inv_all (N := N) hpos).andE₁
  have hle : Γ ⊢[PRAAx] le (R N a) a := dvd_le' (FactorVector.R_pos N a) hdiv hpos
  exact le_congr ((prefix_balance N a d).eqTrans (congrMul hd (.eqRefl _))) (.eqRefl _)
    (mul_le_mul_right (placeProduct N d a) hle)

theorem finite_product_le (N a d : PTm n)
    (ha : Γ ⊢[PRAAx] le one a) (hd : Γ ⊢[PRAAx] le one d) (hdN : Γ ⊢[PRAAx] lt d N) : Γ ⊢[PRAAx]
    le (d * placeProduct N a d) (a * placeProduct N d a) :=
  finite_product_le_of_denominator_covered N a d ha (FactorVector.reconstruct (Common.pos_of_one_le hd) hdN)

/-- The formula on the actual rational-code numerator and denominator. -/
theorem rational_code_product_formula (N x : PTm n)
    (hx : Γ ⊢[PRAAx] le one (zabs (numeratorOf x)))
    (ha : Γ ⊢[PRAAx] lt (zabs (numeratorOf x)) N)
    (hd : Γ ⊢[PRAAx] lt (denominatorOf x) N) : Γ ⊢[PRAAx]
    zabs (numeratorOf x) * placeProduct N (denominatorOf x) (zabs (numeratorOf x)) ≐
      denominatorOf x * placeProduct N (zabs (numeratorOf x)) (denominatorOf x) :=
  finite_product_formula _ _ _ hx (denominator_positive x) ha hd

theorem rational_code_product_le (N x : PTm n)
    (hx : Γ ⊢[PRAAx] le one (zabs (numeratorOf x))) (hd : Γ ⊢[PRAAx] lt (denominatorOf x) N) : Γ ⊢[PRAAx]
    le (denominatorOf x * placeProduct N (zabs (numeratorOf x)) (denominatorOf x))
      (zabs (numeratorOf x) * placeProduct N (denominatorOf x) (zabs (numeratorOf x))) :=
  finite_product_le _ _ _ hx (denominator_positive x) hd

theorem finite_product_formula_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 3
    (le one (var 1) ⟶ le one (var 2) ⟶ lt (var 1) (var 0) ⟶ lt (var 2) (var 0) ⟶
      var 1 * placeProduct (var 0) (var 2) (var 1) ≐
        var 2 * placeProduct (var 0) (var 1) (var 2)) :=
  closeUniv 3 (.impI (.impI (.impI (.impI
    (finite_product_formula _ _ _ Prf.hyp1.wk.wk Prf.hyp1.wk Prf.hyp1 Prf.hyp0)))))

theorem finite_product_le_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 3
    (le one (var 1) ⟶ le one (var 2) ⟶ lt (var 2) (var 0) ⟶
      le (var 2 * placeProduct (var 0) (var 1) (var 2))
        (var 1 * placeProduct (var 0) (var 2) (var 1))) :=
  closeUniv 3 (.impI (.impI (.impI (finite_product_le _ _ _ Prf.hyp1.wk Prf.hyp1 Prf.hyp0))))

end LeanProofs.IPRA.AnalyticNumberTheory.RationalPrimeProductFormula
