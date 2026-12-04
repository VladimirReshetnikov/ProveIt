import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.Taylor.QuarticTaylorCoefficientReading
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.Taylor.QuarticTaylorComputedApproximation

/-!
# Primitive-recursive quartic Taylor budgets

The existing finite binary-length search computes the strict dyadic
exponents in the Taylor degree and shared coefficient precision formulas.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.QuarticTaylorBudgets

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms naturalTerms_sound)
open GaussianRootSchedule (binaryLength binary_length_correct binary_length_minimal)
open StandardArithmetic (eval_add eval_mul eval_monus eval_succ eval_zero eval_two eval_pw holds_le holds_lt)
open StandardGaussianFiniteFolds (eval_numeral)
open QuarticTaylorCoefficientProgram (anchor)
open QuarticTaylorCoefficientReading (eval_anchor)
open QuarticCharacterReading (eval_qchP)
open scoped Fm

variable {n : ℕ}

/-- The first positive exponent whose power of two strictly exceeds the input. -/
def strictBinaryLength (x : PTm n) : PTm n :=
  binaryLength (two+monus x (succ zero))

/-- The report degree with the modulus supplied directly. -/
def termCountFor (q J k : PTm n) : PTm n :=
  let a := anchor J
  let M := pw two (num 11)*succ q*pw (succ a) two
  let ν := pw two (num 7)*a
  ν*(k+strictBinaryLength (two*M*ν))

/-- A common coefficient precision for the same explicit modulus. -/
def coefficientPrecisionFor (q J k : PTm n) : PTm n :=
  let N := termCountFor q J k
  succ k+strictBinaryLength (succ N*pw (succ (anchor J)) N)

def termCount (m J k : PTm n) : PTm n := termCountFor (qchP m) J k

def coefficientPrecision (m J k : PTm n) : PTm n := coefficientPrecisionFor (qchP m) J k

ipra_subst strictBinaryLength [GaussianRootSchedule.subst_binaryLength]
ipra_subst termCountFor [LeanProofs.IPRA.PTm.subst_num,QuarticTaylorCoefficientProgram.subst_anchor]
ipra_subst coefficientPrecisionFor [QuarticTaylorCoefficientProgram.subst_anchor]
ipra_subst termCount [qchP]
ipra_subst coefficientPrecision [qchP]

section ObjectPositivity

variable {Γ : List (Fm PTm n)}

/-- Every successful strict binary-length search has a positive exponent. -/
theorem strictBinaryLength_positive (x : PTm n) : Γ ⊢[PRAAx] le one (strictBinaryLength x) := by
  let b := strictBinaryLength x
  have hpow : Γ ⊢[PRAAx] le two (pw two b) :=
    le_trans (le_add_right two (monus x (succ zero)))
      (Prf.andE₁ (binary_length_correct (two+monus x (succ zero))))
  refine .orE (lt_or_eq_of_le (zero_le b)) Prf.hyp0 ?_
  have hb : (zero ≐ b) :: Γ ⊢[PRAAx] b ≐ zero := Prf.hyp0.eqSymm
  have hval := (congrAp2 powF hb (.eqRefl two)).eqTrans (pw_zero two)
  exact not_succ_le_self one _ (le_congr (.eqRefl _) hval hpow.wk)

/-- The squared form of the integer anchor used by the disk estimates. -/
theorem anchor_eq_square (J : PTm n) :
    Γ ⊢[PRAAx] anchor J ≐ num 1024*((J+num 12)*(J+num 12)) :=
  congrMul (pw_numeral 2 10) (Common.pw_two _)

/-- The literal anchor is at least its constant factor. -/
theorem anchor_at_least_1024 (J : PTm n) : Γ ⊢[PRAAx] le (num 1024) (anchor J) := by
  have hbase : Γ ⊢[PRAAx] le one (J+num 12) :=
    le_trans (Common.one_le_succ (num 11)) (le_add_left _ J)
  exact le_congr (Common.mul_one_right _) (anchor_eq_square J).eqSymm
    (mul_le_mul_left (num 1024) (Common.one_le_mul _ _ hbase hbase))

/-- The literal integer anchor is positive in iPRA. -/
theorem anchor_positive (J : PTm n) : Γ ⊢[PRAAx] le one (anchor J) :=
  le_trans (Common.one_le_succ (num 1023)) (anchor_at_least_1024 J)

/-- The scheduled Taylor table always has at least one retained term. -/
theorem termCountFor_positive (q J k : PTm n) : Γ ⊢[PRAAx] le one (termCountFor q J k) := by
  unfold termCountFor
  exact Common.one_le_mul _ _
    (Common.one_le_mul _ _
      (GaussianFactorBudget.power_positive two (num 7) Common.one_le_two) (anchor_positive J))
    (le_trans (strictBinaryLength_positive _) (le_add_left _ k))

theorem termCount_positive (m J k : PTm n) : Γ ⊢[PRAAx] le one (termCount m J k) :=
  termCountFor_positive (qchP m) J k

end ObjectPositivity

private theorem read_binaryLength_success (x : PTm n) (e : Fin n → ℕ) :
    termValue x e ≤ 2^termValue (binaryLength x) e := by
  have h := naturalTerms_sound
    (Prf.andE₁ (binary_length_correct (Γ := ([] : List (Fm PTm n))) x)) e (by simp)
  simpa only [holds_le,eval_pw,eval_two] using h

private theorem read_binaryLength_minimal (x : PTm n) (e : Fin n → ℕ)
    {i : ℕ} (hi : i < termValue (binaryLength x) e) :
    ¬ termValue x e ≤ 2^i := by
  let u : PTm n := num i
  have hu : naturalTerms.Holds (lt u (binaryLength x)) e := by
    rw [holds_lt,show termValue u e = i from eval_numeral i e]
    exact hi
  have proof : [lt u (binaryLength x)] ⊢[PRAAx] neg (le x (pw two u)) :=
    binary_length_minimal x u Prf.hyp0
  have h := naturalTerms_sound proof e (by simpa using hu)
  change (naturalTerms.Holds (le x (pw two u)) e → False) at h
  rw [holds_le,eval_pw,eval_two,show termValue u e = i from eval_numeral i e] at h
  exact h

/-- The bounded binary search reads back the ceiling of the base-two logarithm. -/
theorem read_binaryLength (x : PTm n) (e : Fin n → ℕ) :
    termValue (binaryLength x) e = Nat.clog 2 (termValue x e) := by
  have htwo : 1 < (2 : ℕ) := by decide
  apply Nat.le_antisymm
  · by_contra! h
    exact read_binaryLength_minimal x e h (Nat.le_pow_clog htwo _)
  · exact (Nat.clog_le_iff_le_pow htwo).2 (read_binaryLength_success x e)

/-- Exact readback of the bounded binary search at every natural input. -/
theorem read_strictBinaryLength (x : PTm n) (e : Fin n → ℕ) :
    termValue (strictBinaryLength x) e = (Nat.log 2 (termValue x e)).succ := by
  unfold strictBinaryLength
  rw [read_binaryLength,eval_add,eval_two,eval_monus,eval_succ,eval_zero]
  let a := termValue x e
  change Nat.clog 2 (2+(a-1)) = (Nat.log 2 a).succ
  have htwo : 1 < (2 : ℕ) := by decide
  by_cases ha : a = 0
  · rw [ha,Nat.log_zero_right]
    simpa using (Nat.clog_pow 2 1 htwo)
  · have hshape : 2+(a-1) = a+1 := by omega
    rw [hshape]
    apply Nat.le_antisymm
    · exact (Nat.clog_le_iff_le_pow htwo).2 (Nat.lt_pow_succ_log_self htwo a)
    · exact (Nat.log_lt_iff_lt_pow htwo ha).2 (Nat.le_pow_clog htwo (a+1))

/-- The compiled term count reads at the same report height and modulus. -/
theorem read_termCountFor (q J k : PTm n) (e : Fin n → ℕ) :
    termValue (termCountFor q J k) e =
      QuarticTaylorApproximation.terms (termValue q e) (termValue J e) (termValue k e) := by
  unfold termCountFor QuarticTaylorApproximation.terms QuarticTaylorApproximation.magnitude
    CauchyDegreeBudget.terms
  simp only [eval_add,eval_mul,eval_succ,eval_zero,eval_pw,eval_numeral,eval_anchor,read_strictBinaryLength]
  norm_num

theorem read_coefficientPrecisionFor (q J k : PTm n) (e : Fin n → ℕ) :
    termValue (coefficientPrecisionFor q J k) e =
      QuarticTaylorComputedApproximation.coefficientPrecision
        (termValue q e) (termValue J e) (termValue k e) := by
  unfold coefficientPrecisionFor QuarticTaylorComputedApproximation.coefficientPrecision
  simp only [eval_succ,eval_pw,eval_mul,eval_add,eval_anchor,read_termCountFor,read_strictBinaryLength]

theorem read_termCount (m J k : PTm n) (e : Fin n → ℕ) :
    termValue (termCount m J k) e =
      QuarticTaylorApproximation.terms (4*termValue m e+1) (termValue J e) (termValue k e) := by
  rw [termCount,read_termCountFor,eval_qchP]

theorem read_coefficientPrecision (m J k : PTm n) (e : Fin n → ℕ) :
    termValue (coefficientPrecision m J k) e =
      QuarticTaylorComputedApproximation.coefficientPrecision
        (4*termValue m e+1) (termValue J e) (termValue k e) := by
  rw [coefficientPrecision,read_coefficientPrecisionFor,eval_qchP]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.QuarticTaylorBudgets
