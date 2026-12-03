import IPRADerivations.AnalyticNumberTheory.GRH.NonprincipalOuterExponentialStep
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
open NonprincipalOuterExponentialStep (harmonicIncrement outerScale scaled_increment_order)
open RationalArgmin (rationalLE rationalLE_congr reflexive transitive)
open RationalArithmetic (multiply)
open RationalCubeMidpoint (fraction fraction_negative_zero fraction_represents)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Natural product with initial value A and stride 128. -/
abbrev strideStep : PTm 3 := var 1 * (var 2+num 128*var 0)
abbrev strideF : PR 2 := rec2 one strideStep
def strideProduct (A k : PTm n) : PTm n := ap2 strideF k A

ipra_subst strideProduct [subst_ap2]

theorem stride_zero (A : PTm n) : Γ ⊢[PRAAx] strideProduct A zero ≐ one := by
  simpa only [strideProduct,ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero] using rec2_zero (Γ := Γ) one strideStep A

theorem stride_succ (A k : PTm n) : Γ ⊢[PRAAx]
    strideProduct A (succ k) ≐ strideProduct A k*(A+num 128*k) := by
  have h := rec2_succ (Γ := Γ) one strideStep k A
  simpa [strideProduct] using h

theorem stride_positive (A k : PTm n) (hA : Γ ⊢[PRAAx] le one A) :
    Γ ⊢[PRAAx] le one (strideProduct A k) := by
  have hA' : Γ.map Fm.shift ⊢[PRAAx] le one (Syn.shift A) := by
    simpa only [Fm.shift,Syn.shift,subst_le,ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero]
      using hA.shift
  have all : Γ ⊢[PRAAx] .all (le one (strideProduct (Syn.shift A) (var 0))) := by
    ipra_qfind (le_QF _ _) [subst_le,subst_strideProduct,ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero]
    · exact le_congr (.eqRefl _) (stride_zero A).eqSymm (le_refl one)
    · exact le_congr (.eqRefl _) (stride_succ _ _).eqSymm
        (positive_product _ _ Prf.hyp0 (le_trans hA'.wk (le_add_right _ _)))
  ipra_simpa_inst [subst_strideProduct,subst_le,ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero] using Prf.allE k all

/-- Numerator of the product of the strict local fractional gains. -/
def gainNumerator (Q k : PTm n) : PTm n := strideProduct (num 128*Q) k

/-- Denominator of the product of the strict local fractional gains. -/
def gainDenominator (Q k : PTm n) : PTm n := strideProduct (num 128*Q+one) k

private def budgetNumerator (Q a k : PTm n) : PTm n :=
  pw (Q+k) a*(Q+k)*gainNumerator Q k

private def budgetDenominator (Q a k : PTm n) : PTm n :=
  pw Q a*Q*gainDenominator Q k

private def scaledPrefix (Q L a k : PTm n) : PTm n :=
  qmul (outerScale a) (harmonicPrefix Q L k)

ipra_subst gainNumerator
ipra_subst gainDenominator
ipra_subst budgetNumerator
ipra_subst budgetDenominator
ipra_subst scaledPrefix [NonprincipalOuterExponentialStep.outerScale,
  GaussianHarmonicIntervalStep.subst_harmonicPrefix]

private def prefixOrder (Q L a j k : PTm n) : Fm PTm n :=
  rationalLE (fstT (scalarSum (scaledPrefix Q L a k) j))
    (fraction (budgetNumerator Q a k) (budgetDenominator Q a k))

private def prefixLaw (Q L a j k : PTm n) : Fm PTm n :=
  le (Q+k) L ⟶ prefixOrder Q L a j k

ipra_subst prefixOrder
ipra_subst prefixLaw

private theorem budget_positive (Q a k : PTm n) (hQ : Γ ⊢[PRAAx] le one Q) :
    Γ ⊢[PRAAx] le one (budgetDenominator Q a k) :=
  positive_product _ _ (positive_product _ _ (GaussianFactorBudget.power_positive Q a hQ) hQ)
    (stride_positive _ _ (le_add_left one _))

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

private theorem outer_positive (a : PTm n) : Γ ⊢[PRAAx] positive (outerScale a) :=
  positive_embed _ (fraction_sign _ _)

private theorem step_num (Q a k : PTm n) : Γ ⊢[PRAAx]
    budgetNumerator Q a (succ k) ≐
      pw (succ (Q+k)) a * succ (Q+k) * (gainNumerator Q k*(num 128*(Q+k))) := by
  have e : Γ ⊢[PRAAx] gainNumerator Q (succ k) ≐ gainNumerator Q k*(num 128*(Q+k)) :=
    (stride_succ _ _).eqTrans (congrMul (.eqRefl _) (by ipra_ring))
  exact congrMul (congrMul (congrAp2 powF (.eqRefl a) (add_succ Q k)) (add_succ Q k)) e

private theorem step_den (Q a k : PTm n) : Γ ⊢[PRAAx]
    budgetDenominator Q a (succ k) ≐
      pw Q a*Q*(gainDenominator Q k*(num 128*(Q+k)+one)) := by
  have e : Γ ⊢[PRAAx] gainDenominator Q (succ k) ≐ gainDenominator Q k*(num 128*(Q+k)+one) :=
    (stride_succ _ _).eqTrans (congrMul (.eqRefl _) (by ipra_ring))
  exact congrMul (.eqRefl _) e

private theorem budget_step (Q a k : PTm n) (hQ : Γ ⊢[PRAAx] le one Q) :
    let r := Q+k
    Γ ⊢[PRAAx] multiply (fraction (budgetNumerator Q a k) (budgetDenominator Q a k))
      (fraction (pw (succ r) a*(num 128*succ r)) (pw r a*(num 128*r+one))) ≐
      fraction (budgetNumerator Q a (succ k)) (budgetDenominator Q a (succ k)) := by
  let r := Q+k
  let A := budgetNumerator Q a k
  let B := budgetDenominator Q a k
  let C := pw (succ r) a*(num 128*succ r)
  let D := pw r a*(num 128*r+one)
  have hB := budget_positive Q a k hQ
  have hD : Γ ⊢[PRAAx] le one D := positive_product _ _
    (GaussianFactorBudget.power_positive _ _ (le_trans hQ (le_add_right Q k))) (le_add_left one _)
  have hBD := positive_product _ _ hB hD
  have hNext := budget_positive Q a (succ k) hQ
  refine (RationalNonnegativePowers.fraction_multiply A B C D hB hD).eqTrans ?_
  apply RationalFiniteSum.canonical_equal _ _ _ _ _ _
    (RationalNormalForm.normalize_well_formed _ _ hBD)
    (RationalNormalForm.normalize_well_formed _ _ hNext)
    (fraction_represents _ _ hBD) (fraction_represents _ _ hNext) hBD hNext
  apply ZT.derive
  simp only [ZT.toZ_mul,ZT.toZ_ofNat]
  rw [natEq (step_num (Γ := Γ) Q a k),natEq (step_den (Γ := Γ) Q a k)]
  dsimp only [A,B,C,D,budgetNumerator,budgetDenominator,r]
  ipra_simps
  ring

private theorem telescope_base (Q L a j : PTm n) (hQ : Γ ⊢[PRAAx] le one Q) :
    Γ ⊢[PRAAx] prefixOrder Q L a j zero := by
  have e : Γ ⊢[PRAAx] scaledPrefix Q L a zero ≐ GaussianRationalHorner.qzero :=
    (qmul_congr (.eqRefl _) (prefix_zero Q L)).eqTrans (qmul_zero_right _)
  have left : Γ ⊢[PRAAx] fstT (scalarSum (scaledPrefix Q L a zero) j) ≐ fraction one one :=
    (scalar_congr j (e.eqTrans GaussianRationalNaturalScale.natural_point_zero.eqSymm)).eqTrans
      (GaussianPositiveExponentialMajorant.value_at_zero j)
  have bn : Γ ⊢[PRAAx] budgetNumerator Q a zero ≐ pw Q a*Q :=
    (congrMul (congrMul (congrAp2 powF (.eqRefl a) (add_zero Q)) (add_zero Q)) (stride_zero _)).eqTrans
      (Common.mul_one_right _)
  have bd : Γ ⊢[PRAAx] budgetDenominator Q a zero ≐ pw Q a*Q :=
    (congrMul (.eqRefl _) (stride_zero _)).eqTrans (Common.mul_one_right _)
  have right := (RationalNonnegativePowers.fraction_congr bn bd).eqTrans
    (fraction_diag _ (positive_product _ _ (GaussianFactorBudget.power_positive Q a hQ) hQ))
  exact rationalLE_congr left.eqSymm right.eqSymm (reflexive _)

private theorem telescope_step (Q L a j k : PTm n) (hQ : Γ ⊢[PRAAx] le one Q)
    (hL : Γ ⊢[PRAAx] le (Q+succ k) L) (ih : Γ ⊢[PRAAx] prefixOrder Q L a j k) :
    Γ ⊢[PRAAx] prefixOrder Q L a j (succ k) := by
  let r := Q+k
  let w := outerScale a
  let u := harmonicPrefix Q L k
  let v := harmonicIncrement r
  have hw := outer_positive (Γ := Γ) a
  have hv : Γ ⊢[PRAAx] positive v := positive_embed _ (fraction_sign _ _)
  have eq : Γ ⊢[PRAAx] scaledPrefix Q L a (succ k) ≐ qadd (scaledPrefix Q L a k) (qmul w v) :=
    (qmul_congr (.eqRefl w) (prefix_succ Q L k (le_congr (add_succ Q k) (.eqRefl _) hL))).eqTrans
      (GaussianRationalCoefficientScaling.qmul_add w u v)
  have right := positive_scalar_sum (qmul w v) j (positive_multiply _ _ hw hv)
  have hsum := rationalLE_congr (scalar_congr j eq).eqSymm (.eqRefl _)
    (scalar_sum_submultiplicative _ _ j (positive_multiply _ _ hw (prefix_positive Q L k))
      (positive_multiply _ _ hw hv))
  have hb := RationalAlgebra.multiply_monotone₂ _ _ _ _ right.andE₂ (fraction_sign _ _) ih
    (scaled_increment_order a r j (le_trans hQ (le_add_right Q k)))
  exact transitive hsum (rationalLE_congr (.eqRefl _) (budget_step Q a k hQ) hb)

/-- The literal fixed-horizon harmonic prefix has a finite exponential
bound with the full product of strict local fractional gains. -/
theorem prefix_scaled_scalar_sum_order (Q L a j k : PTm n) (hQ : Γ ⊢[PRAAx] le one Q)
    (hL : Γ ⊢[PRAAx] le (Q+k) L) : Γ ⊢[PRAAx]
    rationalLE (fstT (scalarSum (qmul (outerScale a) (harmonicPrefix Q L k)) j))
      (fraction (pw (Q+k) a*(Q+k)*gainNumerator Q k) (pw Q a*Q*gainDenominator Q k)) := by
  have hQ' : Γ.map Fm.shift ⊢[PRAAx] le one (Syn.shift Q) := by
    simpa only [Fm.shift,subst_le,Syn.shift,ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero]
      using hQ.shift
  have all : Γ ⊢[PRAAx] .all
      (prefixLaw (Syn.shift Q) (Syn.shift L) (Syn.shift a) (Syn.shift j) (var 0)) := by
    ipra_qfind (⟨le_QF _ _,le_QF _ _⟩) [subst_prefixLaw]
    · exact .impI (telescope_base Q L a j hQ.wk)
    · refine .impI (telescope_step _ _ _ _ _ hQ'.wk.wk Prf.hyp0 ?_)
      exact Prf.hyp0.wk.impE (le_trans
        (le_congr (.eqRefl _) (add_succ _ _).eqSymm (le_succ_self _)) Prf.hyp0)
  have law : Γ ⊢[PRAAx] prefixLaw Q L a j k := by
    ipra_simpa_inst [subst_prefixLaw] using Prf.allE k all
  exact law.impE hL

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.NonprincipalOuterExponentialTelescope
