import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.Taylor.QuarticTaylorCoefficientTable
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.Taylor.QuarticTaylorTableReading

/-!
# Descending Gaussian rows for a scheduled coefficient evaluator

The fold uses the evaluator as a compile-time PR function. The ordinary
reading assigns each returned index its original polynomial degree.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.GaussianTaylorRows

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence entry sequence_decode sequence_length)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue)
open GaussianRationalHorner (canonical canonical_congr evaluate)
open GaussianRationalSyntheticDivision (canonicalCoefficients)
open StandardArithmetic (eval_eq eval_eq_single holds_lt eval_monus eval_succ)
open StandardGaussian (readGaussian readGaussian_subst)
open StandardGaussianFiniteFolds (bufferPolynomial prefix_coefficient_inside prefix_coefficient_outside
  read_eq_of_value_eq read_evaluate eval_numeral)
open GaussianGridRootBudget (coeff_shifted_zero)
open FiniteCauchyApproximation (shifted)
open QuarticTaylorCoefficientTable (data)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The row of degree (N-1-i), evaluated by the supplied PR code. -/
def row (F : PR 4) (N q J s i : PTm n) : PTm n :=
  ConciseIPRA.PTm.app F ![q,J,s,monus N (succ i)]

def body (F : PR 4) : PTm 2 :=
  let x := fstT (var 1)
  let y := sndT (var 1)
  row F (fstT x) (sndT x) (fstT y) (sndT y) (var 0)

def table (F : PR 4) (N q J s : PTm n) : PTm n := sequence (body F) N (data N q J s)

@[simp] theorem subst_row {r : ℕ} (σ : Fin n → PTm r) (F : PR 4) (N q J s i : PTm n) :
    Syn.subst σ (row F N q J s i) =
      row F (Syn.subst σ N) (Syn.subst σ q) (Syn.subst σ J) (Syn.subst σ s) (Syn.subst σ i) := by
  unfold row
  simp only [ConciseIPRA.PTm.subst_app]
  congr 1
  funext j
  fin_cases j
  · rfl
  · rfl
  · rfl
  · change Syn.subst σ (monus N (succ i)) = monus (Syn.subst σ N) (succ (Syn.subst σ i))
    rw [PTm.subst_monus,ConciseIPRA.PTm.subst_succ]

ipra_subst table [QuarticTaylorCoefficientTable.subst_data]

theorem body_at (F : PR 4) (N q J s i : PTm n) : Γ ⊢[PRAAx]
    inst2 (body F) i (data N q J s) ≐ row F N q J s i := by
  have hx : Γ ⊢[PRAAx] fstT (data N q J s) ≐ pairT N q := fst_pair _ _
  have hy : Γ ⊢[PRAAx] sndT (data N q J s) ≐ pairT J s := snd_pair _ _
  simp only [inst2,body,subst_row,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_congr (row F (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [(congrFst hx).eqTrans (fst_pair N q), (congrSnd hx).eqTrans (snd_pair N q),
      (congrFst hy).eqTrans (fst_pair J s), (congrSnd hy).eqTrans (snd_pair J s), .eqRefl _]

theorem table_length (F : PR 4) (N q J s : PTm n) : Γ ⊢[PRAAx] length (table F N q J s) ≐ N :=
  sequence_length _ _ _

theorem lookup (F : PR 4) (N q J s i : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] entry (table F N q J s) i ≐ row F N q J s i :=
  (sequence_decode (body F) hi).eqTrans (body_at F N q J s i)

/-- The encoder supplies canonical entries for every application of its PR function. -/
def canonicalEvaluator (F : PR 4) : Prop :=
  ∀ {d : ℕ} {Δ : List (Fm PTm d)} (q J s j : PTm d),
    Δ ⊢[PRAAx] canonical (ConciseIPRA.PTm.app F ![q,J,s,j])

theorem table_canonical (F : PR 4) (hF : canonicalEvaluator F) (N q J s : PTm n) :
    Γ ⊢[PRAAx] canonicalCoefficients (table F N q J s) := by
  refine .allI (.impI ?_)
  let Δ := lt (var 0) (length (Syn.shift (table F N q J s))) :: Γ.map Fm.shift
  have h : Δ ⊢[PRAAx] lt (var 0) (length (Syn.shift (table F N q J s))) := Prf.hyp0
  have hi : Δ ⊢[PRAAx] lt (var 0) (Syn.shift N) :=
    lt_congr (.eqRefl _) (table_length F (Syn.shift N) (Syn.shift q) (Syn.shift J) (Syn.shift s))
      (by simpa only [Syn.shift,subst_table] using h)
  have hc := canonical_congr (lookup F (Syn.shift N) (Syn.shift q) (Syn.shift J) (Syn.shift s) (var 0) hi)
    (hF (Δ := Δ) (Syn.shift q) (Syn.shift J) (Syn.shift s) (monus (Syn.shift N) (succ (var 0))))
  simpa only [Δ,Syn.shift,subst_table] using hc

/-- Ordinary complex value of a scheduled coefficient code. -/
noncomputable def readCoefficient (F : PR 4) (q J s j : ℕ) : ℂ :=
  readGaussian (ConciseIPRA.PTm.app F ![var 0,var 1,var 2,var 3]) ![q,J,s,j]

theorem read_row (F : PR 4) (N q J s i : PTm n) (e : Fin n → ℕ) :
    readGaussian (row F N q J s i) e =
      readCoefficient F (termValue q e) (termValue J e) (termValue s e)
        (termValue N e-(termValue i e+1)) := by
  let v : PTm 4 := ConciseIPRA.PTm.app F ![var 0,var 1,var 2,var 3]
  let σ : Fin 4 → PTm n := ![q,J,s,monus N (succ i)]
  have hv : Syn.subst σ v = row F N q J s i := by
    unfold v row
    simp only [ConciseIPRA.PTm.subst_app]
    congr 1
    funext j
    fin_cases j <;> change Syn.subst σ (var _) = _ <;> rw [Syn.subst_var] <;> rfl
  rw [← hv,readGaussian_subst]
  unfold readCoefficient
  change readGaussian v _ = readGaussian v _
  congr 1
  funext t
  fin_cases t <;> simp [σ,eval_monus,eval_succ]

theorem read_entry (F : PR 4) (N q J s i : PTm n) (e : Fin n → ℕ) (hi : termValue i e < termValue N e) :
    readGaussian (entry (table F N q J s) i) e =
      readCoefficient F (termValue q e) (termValue J e) (termValue s e)
        (termValue N e-(termValue i e+1)) := by
  have h := eval_eq_single e ((holds_lt _ _ e).2 hi) (lookup F N q J s i Prf.hyp0)
  rw [read_eq_of_value_eq e h,read_row]

/-- Polynomial represented by the actual descending buffer. -/
theorem bufferPolynomial_eq (F : PR 4) (N q J s : PTm n) (e : Fin n → ℕ) :
    bufferPolynomial (table F N q J s) e =
      shifted (readCoefficient F (termValue q e) (termValue J e) (termValue s e))
        0 (termValue N e) := by
  ext j
  unfold bufferPolynomial
  rw [StandardArithmetic.eval_eq e (table_length F N q J s),coeff_shifted_zero]
  by_cases hj : j < termValue N e
  · rw [if_pos hj,prefix_coefficient_inside _ _ _ _ hj]
    have hindex : termValue (num (termValue N e-1-j)) e < termValue N e := by
      rw [eval_numeral]
      omega
    rw [read_entry _ _ _ _ _ _ e hindex,eval_numeral]
    congr 1
    omega
  · rw [if_neg hj,prefix_coefficient_outside _ _ _ _ (Nat.le_of_not_gt hj)]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.GaussianTaylorRows
