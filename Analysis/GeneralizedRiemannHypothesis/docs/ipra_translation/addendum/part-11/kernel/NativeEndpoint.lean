import DegreeSpectrum
import IPRADerivations.AnalyticNumberTheory.GRH.ResidueWord

namespace GRHPort.NativeEndpoint
open_ipra exports
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (fact_pos)
open LeanProofs.IPRA.Foundations.NegativeTranslation (CPRAAx qf_conservative)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann PacketLanguage PacketPolynomial
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open GRHPort.DegreeSpectrum
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false
variable {n : Nat} {Γ : List (Fm PTm n)}

private abbrev scan (p j m : PTm n) := app factorSum (four p j m (monus p one))
private theorem scanSub {k : Nat} (σ : Fin n → PTm k) (p j m : PTm n) :
    Syn.subst σ (scan p j m) = scan (Syn.subst σ p) (Syn.subst σ j) (Syn.subst σ m) := by
  change app _ _ = app _ _; congr 1; funext i; fin_cases i <;> try rfl
  change Syn.subst σ (monus p one) = monus (Syn.subst σ p) one
  simp [one]

private theorem factSub {k : Nat} (σ : Fin n → PTm k) (m : PTm n) :
    Syn.subst σ (fact m) = fact (Syn.subst σ m) := by simp [fact,subst_ap2]

abbrev saturated (p m : PTm n) : Fm PTm n :=
  le one (ap1 primeCode p) ⟶ le two p ⟶ le one m ⟶ le (scan p (fact m) m) m
abbrev saturatedBound : Fm PTm 2 := saturated (var 0) (var 1)

private theorem satAt (h : ([] : List (Fm PTm 2)) ⊢[PRAAx] saturatedBound) (p m : PTm n) :
    Γ ⊢[PRAAx] saturated p m := by
  have eq := inst (Γ:=Γ) h (![p,m] : Fin 2 → PTm n)
  simpa only [saturatedBound,saturated,Fm.subst_imp,subst_le,scanSub,factSub,subst_ap1,
    one,two,PTm.subst_succ,PTm.subst_zero,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one] using eq

/-- At the literal X^m-1 lower word, one test at m! suffices, uniformly in p and m. -/
theorem wordFromSaturated (h : ([] : List (Fm PTm 2)) ⊢[PRAAx] saturatedBound) :
    ([] : List (Fm PTm 3)) ⊢[PRAAx] factorWordBound := by
  apply Prf.impI; apply Prf.impI; apply Prf.impI; apply Prf.impI
  let p : PTm 3 := var 1; let m : PTm 3 := var 2; let j : PTm 3 := var 0
  let Δ := [le one m,le one j,le two p,le one (ap1 primeCode p)]
  have cap : Δ ⊢[PRAAx] le (scan p (fact m) m) m :=
    (((satAt h p m).impE Prf.hyp0.wk.wk.wk).impE Prf.hyp0.wk.wk).impE Prf.hyp0
  exact le_trans (factorialCeiling _ _ _ _) cap

theorem saturatedFromWord (h : ([] : List (Fm PTm 3)) ⊢[PRAAx] factorWordBound) :
    ([] : List (Fm PTm 2)) ⊢[PRAAx] saturatedBound := by
  let p : PTm 2 := var 0; let m : PTm 2 := var 1
  apply Prf.impI; apply Prf.impI; apply Prf.impI
  let Δ := [le one m, le two p, le one (ap1 primeCode p)]
  have h' : ([] : List (Fm PTm 3)) ⊢[PRAAx]
    le one (ap1 primeCode (var 1)) ⟶ le two (var 1) ⟶ le one (var 0) ⟶ le one (var 2) ⟶
      le (scan (var 1) (var 0) (var 2)) (var 2) := h
  have atM := inst (Γ:=Δ) h' (![fact m,p,m] : Fin 3 → PTm 2)
  have row : Δ ⊢[PRAAx] le one (ap1 primeCode p) ⟶ le two p ⟶ le one (fact m) ⟶ le one m ⟶
      le (scan p (fact m) m) m := by
    simpa only [Fm.subst_imp,subst_le,scanSub,subst_ap1,one,two,PTm.subst_succ,PTm.subst_zero,
      Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons] using atM
  exact (((row.impE Prf.hyp0.wk.wk).impE Prf.hyp1).impE (Order.zero_lt_of_eq_succ (fact_pos m))).impE Prf.hyp0

/-- Native arithmetic endpoint applied to the new equivalent two-input bound. -/
theorem grhFromSaturated
    (h : ([] : List (Fm PTm 2)) ⊢[PRAAx] saturatedBound)
    (forward : ([] : List (Fm PTm 2)) ⊢[PRAAx] largeRange ⟶ ratioForward)
    (backward : ([] : List (Fm PTm 2)) ⊢[PRAAx] largeRange ⟶ ratioBackward) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] RiemannIPRA.GRH :=
  grh_of_word_and_ratio_bounds_wide (wordFromSaturated h) forward backward

theorem grhFromClassicalSaturated
    (h : ([] : List (Fm PTm 2)) ⊢[CPRAAx] saturatedBound)
    (forward : ([] : List (Fm PTm 2)) ⊢[CPRAAx] largeRange ⟶ ratioForward)
    (backward : ([] : List (Fm PTm 2)) ⊢[CPRAAx] largeRange ⟶ ratioBackward) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] RiemannIPRA.GRH :=
  grhFromSaturated (qf_conservative ⟨le_QF _ _,le_QF _ _,le_QF _ _,le_QF _ _⟩ h)
    (qf_conservative ⟨lt_QF _ _,le_QF _ _⟩ forward)
    (qf_conservative ⟨lt_QF _ _,le_QF _ _⟩ backward)

#print axioms wordFromSaturated
#print axioms saturatedFromWord
#print axioms grhFromSaturated
#print axioms grhFromClassicalSaturated
#check grhFromSaturated
#check grhFromClassicalSaturated
end GRHPort.NativeEndpoint
