import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.ComplexQuarticEvaluator
import IPRADerivations.Analysis.Polynomials.RootFinding.Adequacy.GaussianRootSchedule

/-!
# Primitive-recursive quartic Taylor head coefficients

At a positive integer anchor the unrounded power of the summation index
has a natural denominator. Each Taylor coefficient is a finite sum of
class codes multiplied by a power of the existing logarithm observation
and divided by that denominator and the exact factorial.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.QuarticTaylorCoefficientProgram

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (code)
open ComplexQuarticEvaluator (classCode)
open GaussianRationalHorner (ofGaussian qmul canonical)
open GaussianRationalReciprocal (power)
open GaussianRationalFiniteSum (sum)

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- The report's integer anchor, computed in the object language. -/
def anchor (J : PTm k) : PTm k := pw two (num 10)*pw (J+num 12) two

/-- The negative logarithm observation used in the exponential expansion. -/
def negativeLog (p n : PTm k) : PTm k :=
  qmul (ofGaussian (code ⟨zero,one⟩ (ZT.ofNat zero)) one) (ComplexPhase.logSample p n)

/-- The literal retained contribution of a positive index to one shifted
coefficient. A single natural denominator includes the factorial. -/
def summand (p m a j n : PTm k) : PTm k :=
  qmul (ofGaussian (classCode m n) (pw n a * Products.fact j)) (power (negativeLog p n) j)

def data (p m a j : PTm k) : PTm k := pairT (pairT p m) (pairT a j)

def body : PTm 2 :=
  let x := fstT (var 1)
  let y := sndT (var 1)
  summand (fstT x) (sndT x) (fstT y) (sndT y) (succ (var 0))

def coefficient (N p m a j : PTm k) : PTm k := sum body N (data p m a j)

/-- Primitive-recursive code for the coefficient of index j at the report anchor. -/
def coefficientF : PR 5 :=
  PTm.toPR (coefficient (var 0) (var 1) (var 2) (anchor (var 3)) (var 4) : PTm 5)

ipra_subst anchor [num]
ipra_subst negativeLog [ComplexLogarithmRemainder.subst_code,ZT.subst,ZT.ofNat]
ipra_subst summand [ComplexQuarticEvaluator.subst_classCode, Products.fact]
ipra_subst data
ipra_subst coefficient [GaussianRationalFiniteSum.subst_sum]

theorem body_at (i p m a j : PTm k) : Γ ⊢[PRAAx]
    inst2 body i (data p m a j) ≐ summand p m a j (succ i) := by
  let x := pairT p m
  let y := pairT a j
  have hx : Γ ⊢[PRAAx] fstT (data p m a j) ≐ x := fst_pair x y
  have hy : Γ ⊢[PRAAx] sndT (data p m a j) ≐ y := snd_pair x y
  simp only [inst2,body,subst_summand,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,ConciseIPRA.PTm.subst_succ]
  ipra_congr (summand (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [(congrFst hx).eqTrans (fst_pair p m), (congrSnd hx).eqTrans (snd_pair p m),
      (congrFst hy).eqTrans (fst_pair a j), (congrSnd hy).eqTrans (snd_pair a j), .eqRefl _]

/-- The PR application returns the literal sum of the retained coefficients. -/
theorem coefficient_at (N p m J j : PTm k) : Γ ⊢[PRAAx]
    ConciseIPRA.PTm.app coefficientF ![N,p,m,J,j] ≐ coefficient N p m (anchor J) j := by
  unfold coefficientF
  refine (toPR_eq (Γ := Γ)
    (coefficient (var 0) (var 1) (var 2) (anchor (var 3)) (var 4) : PTm 5) ![N,p,m,J,j]).eqTrans ?_
  rw [subst_coefficient,subst_anchor]
  simp only [Syn.subst_var]
  exact .eqRefl _

theorem coefficient_canonical (N p m a j : PTm k) :
    Γ ⊢[PRAAx] canonical (coefficient N p m a j) :=
  GaussianRationalFiniteSum.sum_canonical body N _

/-- Whole-period cutoff for one half of the requested coefficient error. -/
def cutoff (m J s : PTm k) : PTm k := qchP m*((anchor J+one)*pw two (succ s))

/-- Natural numerator of the finite logarithm-substitution cost. -/
def logCost (N j : PTm k) : PTm k := N*j*pw N j

/-- The already verified bounded binary search pays the log-substitution cost. -/
def logStage (N j s : PTm k) : PTm k := s+GaussianRootSchedule.binaryLength (logCost N j)

def scheduledCoefficient (m J s j : PTm k) : PTm k :=
  let N := cutoff m J s
  coefficient N (logStage N j s) m (anchor J) j

/-- Primitive-recursive evaluator with both cutoffs computed internally. -/
def scheduledCoefficientF : PR 4 :=
  PTm.toPR (scheduledCoefficient (var 0) (var 1) (var 2) (var 3) : PTm 4)

ipra_subst cutoff [qchP]
ipra_subst logCost
ipra_subst logStage
ipra_subst scheduledCoefficient

theorem log_stage_budget (N j s : PTm k) : Γ ⊢[PRAAx]
    le (pw two s*logCost N j) (pw two (logStage N j s)) := by
  unfold logStage
  exact le_congr (.eqRefl _) (pw_add two s _).eqSymm
    (mul_le_mul_left (pw two s) (GaussianRootSchedule.binary_length_correct _).andE₁)

theorem scheduled_coefficient_at (m J s j : PTm k) : Γ ⊢[PRAAx]
    ConciseIPRA.PTm.app scheduledCoefficientF ![m,J,s,j] ≐ scheduledCoefficient m J s j := by
  unfold scheduledCoefficientF
  refine (toPR_eq (Γ := Γ) (scheduledCoefficient (var 0) (var 1) (var 2) (var 3) : PTm 4)
    ![m,J,s,j]).eqTrans ?_
  rw [subst_scheduledCoefficient]
  simp only [Syn.subst_var]
  exact .eqRefl _

theorem scheduled_coefficient_canonical (m J s j : PTm k) : Γ ⊢[PRAAx]
    canonical (scheduledCoefficient m J s j) := coefficient_canonical _ _ _ _ _

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.QuarticTaylorCoefficientProgram
