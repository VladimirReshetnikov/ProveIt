import IPRADerivations.AnalyticNumberTheory.GRH.Euler.PrimePowers.LocalEulerExponentialRetiming
import IPRADerivations.Foundations.FiniteQueryDemand

/-!
# A common precision for the unchanged Euler table

Take the bounded maximum of the harmonic query budgets through the
table's inclusive horizon. An independent floor can pay the character
precision without changing any sample program.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.LocalEulerTableClock

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BoundedFormulas (at1 at1_subst)
open LeanProofs.IPRA.Foundations.BoundedSyntax (pack projections projections_pack subst_pack)
open LeanProofs.IPRA.Foundations.FiniteQueryDemand (finiteMaximum finiteMaximum_at subst_finiteMaximum)
open LocalEulerExponentialRetiming (observationClock vertexCode query)
open LocalEulerObservation (vertexRadius)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem subst_clock {m : ℕ} (σ : Fin n → PTm m) (p N S H i j : PTm n) :
    Syn.subst σ (observationClock p N S H i j) = observationClock
      (Syn.subst σ p) (Syn.subst σ N) (Syn.subst σ S) (Syn.subst σ H) (Syn.subst σ i) (Syn.subst σ j) := by
  simp only [observationClock,query,GaussianFastValueCut.subst_exponent,
    GaussianNameArithmetic.subst_multiplyModulus,GaussianRationalMetric.subst_qnegative,
    GaussianRationalHorner.subst_ofGaussian,GaussianRadiusExponentialName.subst_inputPrecision,
    LocalEulerExponentialRetiming.subst_vertexCode,vertexRadius,PTm.subst_mul,PTm.subst_add,PTm.subst_num]

private def clockBody : PTm 2 :=
  let a (i : Fin 5) := at1 (projections 5 i) (var 1)
  observationClock (a 0) (var 0) (a 1) (a 2) (a 3) (a 4)

private theorem clockBody_at (p N S H i j : PTm n) :
    Γ ⊢[PRAAx] inst2 clockBody N (pack ![p,S,H,i,j]) ≐ observationClock p N S H i j := by
  simp only [clockBody,inst2,subst_clock,at1_subst,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  let row : Fin 5 → PTm n := ![p,S,H,i,j]
  have p0 : Γ ⊢[PRAAx] at1 (projections 5 0) (pack row) ≐ p := projections_pack row 0
  have p1 : Γ ⊢[PRAAx] at1 (projections 5 1) (pack row) ≐ S := projections_pack row 1
  have p2 : Γ ⊢[PRAAx] at1 (projections 5 2) (pack row) ≐ H := projections_pack row 2
  have p3 : Γ ⊢[PRAAx] at1 (projections 5 3) (pack row) ≐ i := projections_pack row 3
  have p4 : Γ ⊢[PRAAx] at1 (projections 5 4) (pack row) ≐ j := projections_pack row 4
  ipra_congr (observationClock (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
    with [p0,.eqRefl _,p1,p2,p3,p4] using [subst_clock,row]

/-- The literal table clock with enough precision at every slot and
with an independent supplied character floor. -/
def tableClock (p Q S H i j F : PTm n) : PTm n :=
  finiteMaximum clockBody (succ Q) (pack ![p,S,H,i,j])+F

theorem subst_tableClock {m : ℕ} (σ : Fin n → PTm m) (p Q S H i j F : PTm n) :
    Syn.subst σ (tableClock p Q S H i j F) =
      tableClock (Syn.subst σ p) (Syn.subst σ Q) (Syn.subst σ S) (Syn.subst σ H)
        (Syn.subst σ i) (Syn.subst σ j) (Syn.subst σ F) := by
  simp only [tableClock,PTm.subst_add,subst_finiteMaximum,subst_pack,ConciseIPRA.PTm.subst_succ]
  have row : (fun a => Syn.subst σ ((![p,S,H,i,j] : Fin 5 → PTm n) a)) =
      ![Syn.subst σ p,Syn.subst σ S,Syn.subst σ H,Syn.subst σ i,Syn.subst σ j] := by
    funext a
    fin_cases a <;> rfl
  rw [row]

theorem clock_at (p Q S H i j F N : PTm n) (hN : Γ ⊢[PRAAx] lt N (succ Q)) :
    Γ ⊢[PRAAx] le (observationClock p N S H i j) (tableClock p Q S H i j F) :=
  le_trans (le_congr (clockBody_at p N S H i j) (.eqRefl _) (finiteMaximum_at clockBody hN))
    (le_add_right _ _)

theorem floor_le (p Q S H i j F : PTm n) :
    Γ ⊢[PRAAx] le F (tableClock p Q S H i j F) :=
  le_add_left _ _

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.LocalEulerTableClock
