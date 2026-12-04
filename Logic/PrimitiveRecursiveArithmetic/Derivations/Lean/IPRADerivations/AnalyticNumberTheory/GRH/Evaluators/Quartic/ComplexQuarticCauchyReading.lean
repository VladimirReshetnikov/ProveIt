import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.ComplexQuarticCauchyName
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.ComplexQuarticContinuedReading
import Mathlib.Data.Nat.Log

/-!
# The standard-model value of the complex quartic Cauchy name

The compiled clock reads as a natural binary logarithm followed by an
additive shift. The literal Gaussian observations therefore use the
dyadic cutoffs and precisions of the existing quantitative comparison
with the continued Dirichlet L-function.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ComplexQuarticCauchyReading

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms naturalTerms_sound)
open StandardArithmetic
open StandardGaussian (readGaussian readGaussian_congr readGaussian_subst)
open QuarticCharacterReading (character eval_qchP)
open ComplexQuarticTableReading (standardPrefix periodCutoff realArgument argument dyadicPrefix_LFunction_error)
open GaussianCoefficientNameBounds (unit)
open Filter

variable {k : Nat}

/-- The original object-language guards, read on natural inputs. -/
def Valid (m a b tpos tneg den R : Nat) : Prop :=
  Nat.Prime (4*m+1) ∧ 0 < b ∧ b ≤ 2*a ∧ 0 < den ∧ (tpos-tneg)+(tneg-tpos) ≤ R*den

private theorem eval_num (n : Nat) (e : Fin k → Nat) : termValue (num n) e = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [num, eval_succ, ih]

private theorem eval_prime (p : PTm k) (e : Fin k → Nat) :
    naturalTerms.Holds (Primes.prime p) e ↔ Nat.Prime (termValue p e) := by
  refine ⟨fun h => Nat.prime_def_lt'.2 ⟨(holds_le _ _ e).1 h.1, ?_⟩, holds_prime_of_prime p e⟩
  intro d hd hlt hdiv
  apply h.2 d
  · apply (holds_le two (var 0) (Fin.cases d e)).2
    rw [eval_two, eval_var]
    exact hd
  · apply (holds_lt _ _ (Fin.cases d e)).2
    rwa [eval_shift, eval_var]
  · change termValue (rem (Syn.shift p) (var 0)) (Fin.cases d e) = 0
    have hpos : 0 < termValue (var 0 : PTm (k+1)) (Fin.cases d e) := by change 0 < d; omega
    rw [eval_rem _ _ _ hpos, eval_shift, eval_var]
    exact Nat.mod_eq_zero_of_dvd hdiv

/-- The guards of the actual arithmetic source read exactly as `Valid`. -/
theorem eval_source (m a b tpos tneg den R : PTm k) (e : Fin k → Nat) :
    naturalTerms.Holds (ComplexQuarticCauchyName.source m a b tpos tneg den R) e ↔
      Valid (termValue m e) (termValue a e) (termValue b e) (termValue tpos e) (termValue tneg e)
        (termValue den e) (termValue R e) := by
  change (naturalTerms.Holds (Primes.prime (qchP m)) e ∧ naturalTerms.Holds (le one b) e ∧
    naturalTerms.Holds (le b (two*a)) e ∧ naturalTerms.Holds (le one den) e ∧
    naturalTerms.Holds (le (Foundations.GapDecision.zabs (⟨tpos,tneg⟩ : ZT k)) (R*den)) e) ↔ _
  rw [eval_prime, eval_qchP]
  have eval_one : termValue (one : PTm k) e = 1 := rfl
  simp only [Valid, holds_le, eval_mul, eval_two, Foundations.GapDecision.zabs, Probability.Variance.ad,
    eval_add, eval_monus, eval_one]; rfl

/-- The error constant before the clock's normalization shift. -/
def standardCost (m R : Nat) : Nat :=
  let q := 4*m+1
  4*q*(3+(3*q)*(9*R+2))

/-- The exact natural readback of the compiled observation clock. -/
def standardClock (s m R : Nat) : Nat :=
  s + (Nat.log2 (R+(2*standardCost m R+4*(4*m+1))+1)+1)

private theorem eval_cost (m R : PTm k) (e : Fin k → Nat) :
    termValue (ComplexQuarticDyadicTail.cost m R) e = standardCost (termValue m e) (termValue R e) := by
  simp only [ComplexQuarticDyadicTail.cost, standardCost, eval_add, eval_mul, eval_num, eval_two, eval_qchP]

/-- Read the error constant of the finite stage in the standard model. -/
theorem eval_errorConstant (m R : PTm k) (e : Fin k → Nat) :
    termValue (ComplexQuarticCauchyName.errorConstant m R) e =
    2*standardCost (termValue m e) (termValue R e)+4*(4*termValue m e+1) := by
  simp only [ComplexQuarticCauchyName.errorConstant, eval_add, eval_mul, eval_two, eval_num, eval_qchP, eval_cost]

private theorem eval_blog_succ (x : PTm k) (e : Fin k → Nat) :
    termValue (blog (succ x)) e = Nat.log2 (termValue x e+1) := by
  have h := naturalTerms_sound (blog_spec (Γ := []) x) e (by simp)
  have hlo := (holds_le _ _ e).1 h.1
  have hhi := (holds_lt _ _ e).1 h.2
  simp only [eval_pw,eval_num,eval_succ] at hlo hhi
  rw [Nat.log2_eq_log_two]
  exact (Nat.log_eq_of_pow_le_of_lt_pow hlo hhi).symm

/-- The original arithmetic clock evaluates to the exact natural clock. -/
theorem eval_clock (s m R : PTm k) (e : Fin k → Nat) :
    termValue (ComplexQuarticCauchyName.clock s m R) e = standardClock (termValue s e) (termValue m e) (termValue R e) := by
  change termValue (s+succ (blog (succ (R+ComplexQuarticCauchyName.errorConstant m R)))) e = _
  simp only [eval_add, eval_succ, eval_blog_succ, eval_errorConstant, standardClock]

private theorem eval_unit (t : PTm k) (e : Fin k → Nat) : termValue (unit t) e = 2^termValue t e := by
  simp only [GaussianCoefficientNameBounds.unit, eval_pw, eval_two]

private theorem read_finiteValue (N K p m a b tpos tneg den : PTm k) (e : Fin k → Nat) :
    readGaussian (ComplexQuarticEvaluator.finiteValue N K p m a b tpos tneg den) e =
      standardPrefix (termValue N e) (termValue K e) (termValue p e) (termValue m e) (termValue a e)
        (termValue b e) (termValue tpos e) (termValue tneg e) (termValue den e) := by
  let σ : Fin 9 → PTm k := ![N,K,p,m,a,b,tpos,tneg,den]
  let f : PTm 9 := ComplexQuarticEvaluator.finiteValue (var 0) (var 1) (var 2) (var 3) (var 4)
    (var 5) (var 6) (var 7) (var 8)
  have he : Syn.subst σ f = ComplexQuarticEvaluator.finiteValue N K p m a b tpos tneg den := by
    simp only [f,ComplexQuarticEvaluator.subst_finiteValue,Syn.subst_var,σ]
    rfl
  let E : Fin 9 → Nat := ![termValue N e,termValue K e,termValue p e,termValue m e,termValue a e,
    termValue b e,termValue tpos e,termValue tneg e,termValue den e]
  have hE : (fun j => termValue (σ j) e) = E := by
    funext j
    fin_cases j <;> rfl
  unfold standardPrefix
  change readGaussian (ComplexQuarticEvaluator.finiteValue N K p m a b tpos tneg den) e = _
  rw [← he, readGaussian_subst, hE]
  exact (readGaussian_congr E (ComplexQuarticEvaluator.prefix_at _ _ _ _ _ _ _ _ _)).symm

/-- The literal Gaussian value returned by the primitive-recursive name. -/
noncomputable def standardSample (s m a b tpos tneg den R : Nat) : ℂ :=
  readGaussian (ap2 ComplexQuarticCauchyName.nameF (var 0 : PTm 8)
    (ComplexQuarticCauchyName.data (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7)))
    ![s,m,a,b,tpos,tneg,den,R]

/-- Read the literal finite stage before adding the clock reserve. -/
theorem read_stageValue (t m a b tpos tneg den : PTm k) (e : Fin k → Nat) :
    let s := termValue t e
    readGaussian (ComplexQuarticCauchyName.stageValue t m a b tpos tneg den) e =
      standardPrefix (periodCutoff (4*termValue m e+1) s) (s+s+s) (s+s+s)
        (termValue m e) (termValue a e) (termValue b e) (termValue tpos e)
        (termValue tneg e) (termValue den e) := by
  dsimp only
  unfold ComplexQuarticCauchyName.stageValue
  rw [read_finiteValue]
  simp only [ComplexQuarticCauchyName.precision, eval_mul, eval_num, eval_two, eval_qchP, eval_unit]
  let s := termValue t e
  have power : 2^(2*s) = (2^s)^2 := by rw [Nat.mul_comm, pow_mul]
  have prec : 3*s = s+s+s := by omega
  rw [power, prec, periodCutoff]

/-- Exact standard readback through the original evaluator at the scheduled cutoff and precisions. -/
theorem standardSample_eq_dyadicPrefix (s m a b tpos tneg den R : Nat) :
    let t := standardClock s m R
    standardSample s m a b tpos tneg den R =
      standardPrefix (periodCutoff (4*m+1) t) (t+t+t) (t+t+t) m a b tpos tneg den := by
  dsimp only
  let E : Fin 8 → Nat := ![s,m,a,b,tpos,tneg,den,R]
  unfold standardSample
  rw [readGaussian_congr E (ComplexQuarticCauchyName.sample_at _ _ _ _ _ _ _ _)]
  unfold ComplexQuarticCauchyName.sample
  rw [read_stageValue]
  simp only [eval_clock,eval_var,E,Matrix.cons_val_zero,Matrix.cons_val_one]
  rfl

private theorem real_half {m a b tpos tneg den R : Nat} (h : Valid m a b tpos tneg den R) :
    1/2 ≤ realArgument a b := by
  unfold realArgument
  have hb : 0 < (b : ℝ) := by exact_mod_cast h.2.1
  have hba : (b : ℝ) ≤ 2*(a : ℝ) := by exact_mod_cast h.2.2.1
  apply (le_div_iff₀ hb).2
  linarith

/-- The standard reading of the actual arithmetic name has the existing dyadic L-function error. -/
theorem standardSample_LFunction_error (s m a b tpos tneg den R : Nat) {B : ℝ}
    (h : Valid m a b tpos tneg den R) (hB : ‖argument a b tpos tneg den‖ ≤ B) :
    ‖(character m h.1).LFunction (argument a b tpos tneg den) - standardSample s m a b tpos tneg den R‖ ≤
      2*(4*m+1 : Nat)*(B+1)/(2 : ℝ)^(standardClock s m R) := by
  rw [standardSample_eq_dyadicPrefix]
  exact dyadicPrefix_LFunction_error (standardClock s m R) m a b tpos tneg den
    h.1 h.2.1 h.2.2.2.1 (real_half h) hB

/-- In the standard model the actual arithmetic name converges to the continued Dirichlet L-function. -/
theorem standardSample_tendsto_LFunction (m a b tpos tneg den R : Nat) (h : Valid m a b tpos tneg den R) :
    Tendsto (fun s => standardSample s m a b tpos tneg den R) atTop
      (nhds ((character m h.1).LFunction (argument a b tpos tneg den))) := by
  let z := argument a b tpos tneg den
  let value := (character m h.1).LFunction z
  let C : ℝ := 2*(4*m+1 : Nat)*(‖z‖+1)
  have hClock : Tendsto (fun s => standardClock s m R) atTop atTop :=
    tendsto_atTop_mono (fun s => Nat.le_add_right s _) tendsto_id
  have hDecay : Tendsto (fun t : Nat => C/(2 : ℝ)^t) atTop (nhds 0) := by
    have hPow := tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ (2 : ℝ)⁻¹ by positivity) (by norm_num)
    simpa [div_eq_mul_inv, inv_pow] using Tendsto.const_mul C hPow
  have hErr : Tendsto (fun s => value - standardSample s m a b tpos tneg den R) atTop (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
      (fun s => standardSample_LFunction_error s m a b tpos tneg den R h (_root_.le_refl ‖z‖)) (hDecay.comp hClock))
  have hConst : Tendsto (fun _ : Nat => value) atTop (nhds value) := tendsto_const_nhds
  simpa only [sub_sub_cancel, sub_zero] using hConst.sub hErr

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ComplexQuarticCauchyReading
