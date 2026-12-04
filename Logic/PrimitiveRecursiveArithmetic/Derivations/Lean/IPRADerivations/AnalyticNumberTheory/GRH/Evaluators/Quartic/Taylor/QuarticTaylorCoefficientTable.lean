import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.Taylor.QuarticTaylorCoefficientProgram
import IPRADerivations.Analysis.Polynomials.Division.GaussianRationalSyntheticDivision

/-!
# The compiled finite quartic Taylor coefficient table

The table is the original length-and-stack sequence code. The entry
at storage index i is the scheduled Gaussian-rational coefficient of
degree N-1-i. This is the order consumed by the polynomial Horner and
deflation programs.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.QuarticTaylorCoefficientTable

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence entry sequence_decode sequence_length)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianRationalHorner (canonical canonical_congr)
open GaussianRationalSyntheticDivision (canonicalCoefficients)
open QuarticTaylorCoefficientProgram (scheduledCoefficient scheduledCoefficientF
  scheduled_coefficient_at scheduled_coefficient_canonical)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def data (N m J s : PTm n) : PTm n := pairT (pairT N m) (pairT J s)

def row (N m J s i : PTm n) : PTm n :=
  ConciseIPRA.PTm.app scheduledCoefficientF ![m,J,s,monus N (succ i)]

def body : PTm 2 :=
  let x := fstT (var 1)
  let y := sndT (var 1)
  row (fstT x) (sndT x) (fstT y) (sndT y) (var 0)

/-- Exactly N rows, with degrees decreasing from N-1 to zero. -/
def table (N m J s : PTm n) : PTm n := sequence body N (data N m J s)

def tableF : PR 4 :=
  PTm.toPR (table (var 0) (var 1) (var 2) (var 3) : PTm 4)

ipra_subst data
@[simp] theorem subst_row {r : ℕ} (σ : Fin n → PTm r) (N m J s i : PTm n) :
    Syn.subst σ (row N m J s i) =
      row (Syn.subst σ N) (Syn.subst σ m) (Syn.subst σ J) (Syn.subst σ s) (Syn.subst σ i) := by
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

ipra_subst table

theorem body_at (N m J s i : PTm n) : Γ ⊢[PRAAx]
    inst2 body i (data N m J s) ≐ row N m J s i := by
  have hx : Γ ⊢[PRAAx] fstT (data N m J s) ≐ pairT N m := fst_pair _ _
  have hy : Γ ⊢[PRAAx] sndT (data N m J s) ≐ pairT J s := snd_pair _ _
  simp only [inst2,body,subst_row,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_congr (row (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [(congrFst hx).eqTrans (fst_pair N m), (congrSnd hx).eqTrans (snd_pair N m),
      (congrFst hy).eqTrans (fst_pair J s), (congrSnd hy).eqTrans (snd_pair J s), .eqRefl _]

theorem table_at (N m J s : PTm n) : Γ ⊢[PRAAx]
    ConciseIPRA.PTm.app tableF ![N,m,J,s] ≐ table N m J s := by
  unfold tableF
  refine (toPR_eq (Γ := Γ) (table (var 0) (var 1) (var 2) (var 3) : PTm 4)
    ![N,m,J,s]).eqTrans ?_
  rw [subst_table]
  simp only [Syn.subst_var]
  exact .eqRefl _

theorem table_length (N m J s : PTm n) : Γ ⊢[PRAAx] length (table N m J s) ≐ N :=
  sequence_length _ _ _

/-- The stored row is the literal application of the previously compiled
coefficient program. -/
theorem lookup (N m J s i : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] entry (table N m J s) i ≐ row N m J s i :=
  (sequence_decode body hi).eqTrans (body_at N m J s i)

/-- The same lookup specifies the coefficient of a given retained degree. -/
theorem lookup_degree (N m J s j : PTm n) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] entry (table N m J s) (monus N (succ j)) ≐
      scheduledCoefficient m J s j := by
  let i := monus N (succ j)
  have hs : Γ ⊢[PRAAx] succ i+j ≐ N :=
    (AnalyticNumberTheory.Totatives.split_lt hj).eqSymm
  have hi : Γ ⊢[PRAAx] lt i N :=
    le_congr (.eqRefl _) hs (le_add_right (succ i) j)
  have he : Γ ⊢[PRAAx] monus N (succ i) ≐ j :=
    (congrMonus hs.eqSymm (.eqRefl _)).eqTrans (add_monus' _ _)
  exact (lookup N m J s i hi).eqTrans
    ((scheduled_coefficient_at m J s (monus N (succ i))).eqTrans
      (by ipra_congr (scheduledCoefficient (var 0) (var 1) (var 2) (var 3) : PTm 4)
        with [.eqRefl _,.eqRefl _,.eqRefl _,he]))

theorem entry_canonical (N m J s i : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] canonical (entry (table N m J s) i) :=
  canonical_congr ((lookup N m J s i hi).eqTrans
    (scheduled_coefficient_at m J s (monus N (succ i))))
    (scheduled_coefficient_canonical m J s (monus N (succ i)))

theorem table_canonical (N m J s : PTm n) : Γ ⊢[PRAAx] canonicalCoefficients (table N m J s) := by
  refine .allI (.impI ?_)
  let Δ := lt (var 0) (length (Syn.shift (table N m J s))) :: Γ.map Fm.shift
  have h : Δ ⊢[PRAAx] lt (var 0) (length (Syn.shift (table N m J s))) := Prf.hyp0
  have hi : Δ ⊢[PRAAx] lt (var 0) (Syn.shift N) :=
    lt_congr (.eqRefl _) (table_length (Syn.shift N) (Syn.shift m) (Syn.shift J) (Syn.shift s))
      (by simpa only [Syn.shift,subst_table] using h)
  simpa only [Δ,Syn.shift,subst_table] using
    (entry_canonical (Syn.shift N) (Syn.shift m) (Syn.shift J) (Syn.shift s) (var 0) hi)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.QuarticTaylorCoefficientTable
