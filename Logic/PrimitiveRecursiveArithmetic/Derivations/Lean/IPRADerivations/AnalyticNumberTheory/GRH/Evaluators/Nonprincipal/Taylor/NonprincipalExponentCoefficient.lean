import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.CharacterRootObservation
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.StandardEuclideanReading
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Nonprincipal.Taylor.NonprincipalTaylorCoefficientError

/-!
# Scheduled Taylor coefficients from exact character exponents

Each residue row stores zero at a vanishing value or one plus the
exponent of that value. A primitive-recursive fold computes the
rational observations at the precision required by the actual Taylor
coefficient program.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.NonprincipalExponentCoefficient

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_decode sequence_length subst_entry subst_sequence)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue)
open StandardArithmetic
open StandardEuclideanReading (eval_eqb)
open StandardGaussian (readGaussian readGaussian_congr)
open StandardGaussianFiniteFolds (naturalPoint read_naturalPoint read_eq_of_value_eq eval_numeral)
open ComplexPhaseReading (read_qmul)
open GaussianRationalHorner (qmul canonical)
open CharacterRootObservation (rootSample rootValue rootSample_error)
open NonprincipalTaylorCoefficientProgram (valuePrecision scheduledCoefficient scheduledCoefficientF
  scheduled_coefficient_at scheduled_coefficient_canonical)
open NonprincipalTaylorCoefficientError (scheduled_coefficient_error)
open DirichletCharacter
open scoped Fm

variable {k : ℕ} {Γ : List (Fm PTm k)}

def valueRow (C h p i : PTm k) : PTm k :=
  let t := entry C i
  qmul (naturalPoint (monus one (eqb t zero))) (rootSample p h (monus t one))

def data (C h p : PTm k) : PTm k := pairT C (pairT h p)

def body : PTm 2 :=
  valueRow (fstT (var 1)) (fstT (sndT (var 1))) (sndT (sndT (var 1))) (var 0)

def valueTable (C q h p : PTm k) : PTm k := sequence body q (data C h p)

/-- The given order is normally `φ(q)` and is a separate natural input. -/
def scheduledExponentCoefficient (C q h J s j : PTm k) : PTm k :=
  scheduledCoefficient (valueTable C q h (valuePrecision q J s j)) q J s j

def scheduledExponentCoefficientF : PR 6 := PTm.toPR
  (scheduledExponentCoefficient (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)

ipra_subst naturalPoint [ComplexLogarithmRemainder.subst_code,ZT.subst,ZT.ofNat]
ipra_subst valueRow [subst_entry,subst_eqb,CharacterRootObservation.subst_rootSample]
ipra_subst data
ipra_subst valueTable [subst_sequence]
ipra_subst scheduledExponentCoefficient [NonprincipalTaylorCoefficientProgram.subst_scheduledCoefficient,
  NonprincipalTaylorCoefficientProgram.subst_valuePrecision]

private theorem body_at (C h p i : PTm k) : Γ ⊢[PRAAx] inst2 body i (data C h p) ≐ valueRow C h p i := by
  have hC : Γ ⊢[PRAAx] fstT (data C h p) ≐ C := fst_pair _ _
  have hp : Γ ⊢[PRAAx] sndT (data C h p) ≐ pairT h p := snd_pair _ _
  simp only [inst2,body,subst_valueRow,subst_fstT,subst_sndT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_congr (valueRow (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [hC,(congrFst hp).eqTrans (fst_pair _ _),(congrSnd hp).eqTrans (snd_pair _ _),.eqRefl _]

theorem valueTable_length (C q h p : PTm k) : Γ ⊢[PRAAx] length (valueTable C q h p) ≐ q :=
  sequence_length _ _ _

theorem valueTable_entry (C q h p i : PTm k) (hi : Γ ⊢[PRAAx] lt i q) :
    Γ ⊢[PRAAx] entry (valueTable C q h p) i ≐ valueRow C h p i :=
  (sequence_decode body hi).eqTrans (body_at C h p i)

theorem scheduledExponentCoefficient_at (C q h J s j : PTm k) : Γ ⊢[PRAAx]
    ConciseIPRA.PTm.app scheduledExponentCoefficientF ![C,q,h,J,s,j] ≐
      scheduledExponentCoefficient C q h J s j := by
  unfold scheduledExponentCoefficientF
  refine (toPR_eq (Γ := Γ)
    (scheduledExponentCoefficient (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6) ![C,q,h,J,s,j]).eqTrans ?_
  rw [subst_scheduledExponentCoefficient]
  simp only [Syn.subst_var]
  exact .eqRefl _

theorem scheduledExponentCoefficient_canonical (C q h J s j : PTm k) :
    Γ ⊢[PRAAx] canonical (scheduledExponentCoefficient C q h J s j) :=
  scheduled_coefficient_canonical _ _ _ _ _

/-- Exact standard meaning of an exponent table. Zero encodes zero, and
an entry `i+1` encodes the root with exponent `i` at the given order. -/
def TableMatches (C q h : PTm k) (e : Fin k → ℕ)
    (χ : DirichletCharacter ℂ (termValue q e)) : Prop :=
  ∀ i < termValue q e,
    let t := termValue (entry C (num i)) e
    (t = 0 ∧ χ (i : ℕ) = 0) ∨
      (0 < t ∧ t ≤ termValue h e ∧ χ (i : ℕ) = rootValue (termValue h e) (t-1))

theorem read_valueTable_error (C q h p : PTm k) (e : Fin k → ℕ)
    (χ : DirichletCharacter ℂ (termValue q e)) (hh : 0 < termValue h e)
    (hc : TableMatches C q h e χ) (i : ℕ) (hi : i < termValue q e) :
    ‖readGaussian (entry (valueTable C q h p) (num i)) e-χ (i : ℕ)‖ ≤
      (1/2 : ℝ)^(termValue p e) := by
  let I : PTm k := num i
  let t := entry C I
  have hI : LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA.naturalTerms.Holds (lt I q) e :=
    (holds_lt I q e).2 (by simpa only [I,eval_numeral] using hi)
  have hrow := valueTable_entry (Γ := [lt I q]) C q h p I Prf.hyp0
  have hr := read_eq_of_value_eq e (eval_eq_single (A := lt I q) e hI hrow)
  rw [show (num i : PTm k) = I from rfl,hr,valueRow,read_qmul,read_naturalPoint]
  have hOne : termValue (one : PTm k) e = 1 := rfl
  rw [eval_monus,eval_eqb,hOne,eval_zero]
  rcases hc i hi with ⟨hzero,hχ⟩ | ⟨ht,ht',hχ⟩
  · change termValue t e = 0 at hzero
    rw [hzero,if_pos rfl,hχ]
    norm_num
  · change 0 < termValue t e at ht
    change termValue t e ≤ termValue h e at ht'
    change χ (i : ℕ) = rootValue (termValue h e) (termValue t e-1) at hχ
    rw [if_neg ht.ne',Nat.sub_zero,Nat.cast_one,_root_.one_mul,hχ]
    have hb : termValue (monus t one) e < termValue h e := by rw [eval_monus,hOne]; omega
    have h := rootSample_error p h (monus t one) e hh hb
    rwa [eval_monus,hOne] at h

/-- The compiled coefficient uses the exact exponent table directly. -/
theorem scheduledExponentCoefficient_error (C q h J s j : PTm k) (e : Fin k → ℕ)
    [NeZero (termValue q e)] (χ : DirichletCharacter ℂ (termValue q e)) (hχ : χ ≠ 1)
    (hh : 0 < termValue h e) (hc : TableMatches C q h e χ) :
    ‖readGaussian (ConciseIPRA.PTm.app scheduledExponentCoefficientF ![C,q,h,J,s,j]) e-
      FiniteCauchyApproximation.coefficient χ.LFunction
        (QuarticTaylorApproximation.anchor (termValue J e) : ℂ)
        (QuarticTaylorApproximation.outerRadius (termValue J e)) (termValue j e)‖ ≤
      1/(2 : ℝ)^(termValue s e) := by
  rw [readGaussian_congr e (scheduledExponentCoefficient_at C q h J s j),scheduledExponentCoefficient,
    ← readGaussian_congr e (scheduled_coefficient_at _ _ _ _ _)]
  refine scheduled_coefficient_error _ q J s j e χ hχ ?_
  intro i hi
  simpa only [one_div,inv_pow] using read_valueTable_error C q h (valuePrecision q J s j) e χ hh hc i hi

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.NonprincipalExponentCoefficient
