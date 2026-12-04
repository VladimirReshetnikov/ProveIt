import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Nonprincipal.Outer.NonprincipalOuterExponentialStep
import IPRADerivations.Analysis.Polynomials.Coefficients.GaussianRationalCoefficientScaling

/-!
# Finite outer-radius exponential telescope

The integral part of the local bound telescopes along the fixed
factorial harmonic mesh. An explicit finite product records the
strict fractional gain at every increment.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.NonprincipalOuterExponentialTelescope

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianHarmonicIntervalStep (harmonicPrefix prefix_positive prefix_succ prefix_zero)
open GaussianPositiveExponentialProduct (positive_scalar_sum scalar_sum_submultiplicative)
open GaussianPositiveRealArithmetic (positive positive_embed positive_multiply sign)
open GaussianRationalHorner (positive_product qadd qmul)
open GaussianRationalPolynomialExponential (scalarBody scalarSum)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_right)
open NonprincipalOuterExponentialStep (harmonicIncrement outerScale outerScaleAt scaled_increment_order_at)
open RationalArgmin (rationalLE rationalLE_congr reflexive transitive)
open RationalArithmetic (multiply)
open RationalCubeMidpoint (fraction fraction_negative_zero fraction_represents)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Natural product with initial value `A` and stride `f+1`. -/
abbrev strideStepAt (f : ℕ) : PTm 3 := var 1 * (var 2+succ (num f)*var 0)
abbrev strideFAt (f : ℕ) : PR 2 := rec2 one (strideStepAt f)
def strideProductAt (f : ℕ) (A k : PTm n) : PTm n := ap2 (strideFAt f) k A

ipra_subst strideProductAt [subst_ap2]

theorem stride_zero_at (f : ℕ) (A : PTm n) : Γ ⊢[PRAAx] strideProductAt f A zero ≐ one := by
  simpa only [strideProductAt,ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero] using rec2_zero (Γ := Γ) one (strideStepAt f) A

theorem stride_succ_at (f : ℕ) (A k : PTm n) : Γ ⊢[PRAAx]
    strideProductAt f A (succ k) ≐ strideProductAt f A k*(A+succ (num f)*k) := by
  have h := rec2_succ (Γ := Γ) one (strideStepAt f) k A
  simpa [strideProductAt] using h

theorem stride_positive_at (f : ℕ) (A k : PTm n) (hA : Γ ⊢[PRAAx] le one A) :
    Γ ⊢[PRAAx] le one (strideProductAt f A k) := by
  have hA' : Γ.map Fm.shift ⊢[PRAAx] le one (Syn.shift A) := by
    simpa only [Fm.shift,Syn.shift,subst_le,ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero]
      using hA.shift
  have all : Γ ⊢[PRAAx] .all (le one (strideProductAt f (Syn.shift A) (var 0))) := by
    ipra_qfind (le_QF _ _) [subst_le,subst_strideProductAt,ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero]
    · exact le_congr (.eqRefl _) (stride_zero_at f A).eqSymm (le_refl one)
    · exact le_congr (.eqRefl _) (stride_succ_at f _ _).eqSymm
        (positive_product _ _ Prf.hyp0 (le_trans hA'.wk (le_add_right _ _)))
  ipra_simpa_inst [subst_strideProductAt,subst_le,ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero] using Prf.allE k all

abbrev strideStep : PTm 3 := strideStepAt 127
abbrev strideF : PR 2 := strideFAt 127

def strideProduct (A k : PTm n) : PTm n := ap2 strideF k A

ipra_subst strideProduct [subst_ap2]

theorem stride_zero (A : PTm n) : Γ ⊢[PRAAx] strideProduct A zero ≐ one := stride_zero_at 127 A

theorem stride_succ (A k : PTm n) : Γ ⊢[PRAAx]
    strideProduct A (succ k) ≐ strideProduct A k*(A+num 128*k) := stride_succ_at 127 A k

theorem stride_positive (A k : PTm n) (hA : Γ ⊢[PRAAx] le one A) : Γ ⊢[PRAAx] le one (strideProduct A k) :=
  stride_positive_at 127 A k hA

/-- Numerator of the product of the strict local fractional gains. -/
def gainNumeratorAt (f : ℕ) (Q k : PTm n) : PTm n := strideProductAt f (succ (num f)*Q) k

/-- Denominator of the product of the strict local fractional gains. -/
def gainDenominatorAt (f : ℕ) (Q k : PTm n) : PTm n := strideProductAt f (succ (num f)*Q+one) k

private def budgetNumeratorAt (f : ℕ) (Q a k : PTm n) : PTm n :=
  pw (Q+k) a*(Q+k)*gainNumeratorAt f Q k

private def budgetDenominatorAt (f : ℕ) (Q a k : PTm n) : PTm n :=
  pw Q a*Q*gainDenominatorAt f Q k

private def scaledPrefixAt (f : ℕ) (Q L a k : PTm n) : PTm n :=
  qmul (outerScaleAt (num f) a) (harmonicPrefix Q L k)

ipra_subst gainNumeratorAt
ipra_subst gainDenominatorAt
ipra_subst budgetNumeratorAt
ipra_subst budgetDenominatorAt
ipra_subst scaledPrefixAt [NonprincipalOuterExponentialStep.outerScaleAt, PTm.subst_num,
  GaussianHarmonicIntervalStep.subst_harmonicPrefix]

private def prefixOrderAt (f : ℕ) (Q L a j k : PTm n) : Fm PTm n :=
  rationalLE (fstT (scalarSum (scaledPrefixAt f Q L a k) j))
    (fraction (budgetNumeratorAt f Q a k) (budgetDenominatorAt f Q a k))

private def prefixLawAt (f : ℕ) (Q L a j k : PTm n) : Fm PTm n :=
  le (Q+k) L ⟶ prefixOrderAt f Q L a j k

ipra_subst prefixOrderAt
ipra_subst prefixLawAt

private theorem budget_positive (f : ℕ) (Q a k : PTm n) (hQ : Γ ⊢[PRAAx] le one Q) :
    Γ ⊢[PRAAx] le one (budgetDenominatorAt f Q a k) :=
  positive_product _ _ (positive_product _ _ (GaussianFactorBudget.power_positive Q a hQ) hQ)
    (stride_positive_at f _ _ (le_add_left one _))

private theorem fraction_sign (A B : PTm n) : Γ ⊢[PRAAx] sign (fraction A B) :=
  le_congr (fraction_negative_zero A B).eqSymm (.eqRefl _) (zero_le _)

private theorem fraction_diag (D : PTm n) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] fraction D D ≐ fraction one one := by
  apply RationalFiniteSum.canonical_equal _ _ _ _ _ _
    (RationalNormalForm.normalize_well_formed _ _ hD)
    (RationalNormalForm.normalize_well_formed _ _ (le_refl one))
    (fraction_represents _ _ hD) (fraction_represents _ _ (le_refl one)) hD (le_refl one)
  apply ZT.derive
  simp only [ZT.toZ_mul,ZT.toZ_ofNat]
  ipra_simps
  ring

private theorem scalar_congr {u v : PTm n} (j : PTm n) (h : Γ ⊢[PRAAx] u ≐ v) :
    Γ ⊢[PRAAx] fstT (scalarSum u j) ≐ fstT (scalarSum v j) :=
  congrFst (GaussianRationalFiniteSum.sum_index_congr scalarBody (.eqRefl (succ j)) h)

private theorem outer_positive (f : ℕ) (a : PTm n) : Γ ⊢[PRAAx] positive (outerScaleAt (num f) a) :=
  positive_embed _ (fraction_sign _ _)

private theorem step_num (f : ℕ) (Q a k : PTm n) : Γ ⊢[PRAAx]
    budgetNumeratorAt f Q a (succ k) ≐
      pw (succ (Q+k)) a * succ (Q+k) * (gainNumeratorAt f Q k*(succ (num f)*(Q+k))) := by
  have e : Γ ⊢[PRAAx] gainNumeratorAt f Q (succ k) ≐ gainNumeratorAt f Q k*(succ (num f)*(Q+k)) :=
    (stride_succ_at f _ _).eqTrans (congrMul (.eqRefl _) (by ipra_ring))
  exact congrMul (congrMul (congrAp2 powF (.eqRefl a) (add_succ Q k)) (add_succ Q k)) e

private theorem step_den (f : ℕ) (Q a k : PTm n) : Γ ⊢[PRAAx]
    budgetDenominatorAt f Q a (succ k) ≐
      pw Q a*Q*(gainDenominatorAt f Q k*(succ (num f)*(Q+k)+one)) := by
  have e : Γ ⊢[PRAAx] gainDenominatorAt f Q (succ k) ≐ gainDenominatorAt f Q k*(succ (num f)*(Q+k)+one) :=
    (stride_succ_at f _ _).eqTrans (congrMul (.eqRefl _) (by ipra_ring))
  exact congrMul (.eqRefl _) e

private theorem budget_step (f : ℕ) (Q a k : PTm n) (hQ : Γ ⊢[PRAAx] le one Q) :
    let r := Q+k
    Γ ⊢[PRAAx] multiply (fraction (budgetNumeratorAt f Q a k) (budgetDenominatorAt f Q a k))
      (fraction (pw (succ r) a*(succ (num f)*succ r)) (pw r a*(succ (num f)*r+one))) ≐
      fraction (budgetNumeratorAt f Q a (succ k)) (budgetDenominatorAt f Q a (succ k)) := by
  let r := Q+k
  let A := budgetNumeratorAt f Q a k
  let B := budgetDenominatorAt f Q a k
  let C := pw (succ r) a*(succ (num f)*succ r)
  let D := pw r a*(succ (num f)*r+one)
  have hB := budget_positive f Q a k hQ
  have hD : Γ ⊢[PRAAx] le one D := positive_product _ _
    (GaussianFactorBudget.power_positive _ _ (le_trans hQ (le_add_right Q k))) (le_add_left one _)
  have hBD := positive_product _ _ hB hD
  have hNext := budget_positive f Q a (succ k) hQ
  refine (RationalNonnegativePowers.fraction_multiply A B C D hB hD).eqTrans ?_
  apply RationalFiniteSum.canonical_equal _ _ _ _ _ _
    (RationalNormalForm.normalize_well_formed _ _ hBD)
    (RationalNormalForm.normalize_well_formed _ _ hNext)
    (fraction_represents _ _ hBD) (fraction_represents _ _ hNext) hBD hNext
  apply ZT.derive
  simp only [ZT.toZ_mul,ZT.toZ_ofNat]
  rw [natEq (step_num (Γ := Γ) f Q a k),natEq (step_den (Γ := Γ) f Q a k)]
  dsimp only [A,B,C,D,budgetNumeratorAt,budgetDenominatorAt,r]
  ipra_simps
  ring

private theorem telescope_base (f : ℕ) (Q L a j : PTm n) (hQ : Γ ⊢[PRAAx] le one Q) :
    Γ ⊢[PRAAx] prefixOrderAt f Q L a j zero := by
  have e : Γ ⊢[PRAAx] scaledPrefixAt f Q L a zero ≐ GaussianRationalHorner.qzero :=
    (qmul_congr (.eqRefl _) (prefix_zero Q L)).eqTrans (qmul_zero_right _)
  have left : Γ ⊢[PRAAx] fstT (scalarSum (scaledPrefixAt f Q L a zero) j) ≐ fraction one one :=
    (scalar_congr j (e.eqTrans GaussianRationalNaturalScale.natural_point_zero.eqSymm)).eqTrans
      (GaussianPositiveExponentialMajorant.value_at_zero j)
  have bn : Γ ⊢[PRAAx] budgetNumeratorAt f Q a zero ≐ pw Q a*Q :=
    (congrMul (congrMul (congrAp2 powF (.eqRefl a) (add_zero Q)) (add_zero Q)) (stride_zero_at f _)).eqTrans
      (Common.mul_one_right _)
  have bd : Γ ⊢[PRAAx] budgetDenominatorAt f Q a zero ≐ pw Q a*Q :=
    (congrMul (.eqRefl _) (stride_zero_at f _)).eqTrans (Common.mul_one_right _)
  have right := (RationalNonnegativePowers.fraction_congr bn bd).eqTrans
    (fraction_diag _ (positive_product _ _ (GaussianFactorBudget.power_positive Q a hQ) hQ))
  exact rationalLE_congr left.eqSymm right.eqSymm (reflexive _)

private theorem telescope_step (f : ℕ) (Q L a j k : PTm n) (hQ : Γ ⊢[PRAAx] le one Q)
    (hL : Γ ⊢[PRAAx] le (Q+succ k) L) (ih : Γ ⊢[PRAAx] prefixOrderAt f Q L a j k) :
    Γ ⊢[PRAAx] prefixOrderAt f Q L a j (succ k) := by
  let r := Q+k
  let w := outerScaleAt (num f) a
  let u := harmonicPrefix Q L k
  let v := harmonicIncrement r
  have hw := outer_positive (Γ := Γ) f a
  have hv : Γ ⊢[PRAAx] positive v := positive_embed _ (fraction_sign _ _)
  have eq : Γ ⊢[PRAAx] scaledPrefixAt f Q L a (succ k) ≐ qadd (scaledPrefixAt f Q L a k) (qmul w v) :=
    (qmul_congr (.eqRefl w) (prefix_succ Q L k (le_congr (add_succ Q k) (.eqRefl _) hL))).eqTrans
      (GaussianRationalCoefficientScaling.qmul_add w u v)
  have right := positive_scalar_sum (qmul w v) j (positive_multiply _ _ hw hv)
  have hsum := rationalLE_congr (scalar_congr j eq).eqSymm (.eqRefl _)
    (scalar_sum_submultiplicative _ _ j (positive_multiply _ _ hw (prefix_positive Q L k))
      (positive_multiply _ _ hw hv))
  have hb := RationalAlgebra.multiply_monotone₂ _ _ _ _ right.andE₂ (fraction_sign _ _) ih
    (scaled_increment_order_at (num f) a r j (le_trans hQ (le_add_right Q k)))
  exact transitive hsum (rationalLE_congr (.eqRefl _) (budget_step f Q a k hQ) hb)

/-- The literal fixed-horizon harmonic prefix has a finite exponential
bound with the full product of strict local fractional gains. -/
theorem prefix_scaled_scalar_sum_order_at (f : ℕ) (Q L a j k : PTm n) (hQ : Γ ⊢[PRAAx] le one Q)
    (hL : Γ ⊢[PRAAx] le (Q+k) L) : Γ ⊢[PRAAx]
    rationalLE (fstT (scalarSum (qmul (outerScaleAt (num f) a) (harmonicPrefix Q L k)) j))
      (fraction (pw (Q+k) a*(Q+k)*gainNumeratorAt f Q k) (pw Q a*Q*gainDenominatorAt f Q k)) := by
  have hQ' : Γ.map Fm.shift ⊢[PRAAx] le one (Syn.shift Q) := by
    simpa only [Fm.shift,subst_le,Syn.shift,ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero]
      using hQ.shift
  have all : Γ ⊢[PRAAx] .all
      (prefixLawAt f (Syn.shift Q) (Syn.shift L) (Syn.shift a) (Syn.shift j) (var 0)) := by
    ipra_qfind (⟨le_QF _ _,le_QF _ _⟩) [subst_prefixLawAt]
    · exact .impI (telescope_base f Q L a j hQ.wk)
    · refine .impI (telescope_step f _ _ _ _ _ hQ'.wk.wk Prf.hyp0 ?_)
      exact Prf.hyp0.wk.impE (le_trans
        (le_congr (.eqRefl _) (add_succ _ _).eqSymm (le_succ_self _)) Prf.hyp0)
  have law : Γ ⊢[PRAAx] prefixLawAt f Q L a j k := by
    ipra_simpa_inst [subst_prefixLawAt] using Prf.allE k all
  exact law.impE hL

def gainNumerator (Q k : PTm n) : PTm n := strideProduct (num 128*Q) k

def gainDenominator (Q k : PTm n) : PTm n := strideProduct (num 128*Q+one) k

ipra_subst gainNumerator
ipra_subst gainDenominator

theorem prefix_scaled_scalar_sum_order (Q L a j k : PTm n) (hQ : Γ ⊢[PRAAx] le one Q)
    (hL : Γ ⊢[PRAAx] le (Q+k) L) : Γ ⊢[PRAAx]
    rationalLE (fstT (scalarSum (qmul (outerScale a) (harmonicPrefix Q L k)) j))
      (fraction (pw (Q+k) a*(Q+k)*gainNumerator Q k) (pw Q a*Q*gainDenominator Q k)) :=
  prefix_scaled_scalar_sum_order_at 127 Q L a j k hQ hL

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.NonprincipalOuterExponentialTelescope
