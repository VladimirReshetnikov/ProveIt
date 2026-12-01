import FactorScan
import IPRADerivations.Core.BoundedSums

namespace GRHPort.GuardedBudget
open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann PacketLanguage PacketPolynomial
open GRHPort.Scan
set_option maxRecDepth 14000
variable {n : Nat} {Γ : List (Fm PTm n)}

abbrev env4 (p k d w : PTm n) : Env 4 n := ![p,k,d,w]
abbrev row (t p k d w : PTm n) := app (program _ layer) (push t (env4 p k d w))
abbrev leftOver (R : PR 5) (t p k d w : PTm n) := app R (push t (env4 p k d w))
abbrev scanPrefix (t p k d w : PTm n) := sumPrefix (program _ layer) t (env4 p k d w)
abbrev primeMask (p : PTm n) := app primeCode (fun _ => p)

private theorem subFive {l : Nat} (σ : Fin n → PTm l) (R : PR 5) (t p k d w : PTm n) :
    Syn.subst σ (leftOver R t p k d w) =
      leftOver R (Syn.subst σ t) (Syn.subst σ p) (Syn.subst σ k) (Syn.subst σ d) (Syn.subst σ w) := by
  change app _ _ = app _ _
  congr 1; funext j; fin_cases j <;> rfl

/-- The caller need only pay for a factor row at a prime and within the literal
outer loop. R receives (scanPrefix index, p, k, d, w). -/
theorem factorBoundGuarded (R : PR 5)
    (init : ∀ {l : Nat} {Δ : List (Fm PTm l)} (p k d w : PTm l),
      Prf PRAAx Δ (primeMask p ≐ one) → Prf PRAAx Δ (leftOver R zero p k d w ≐ d))
    (consume : ∀ {l : Nat} {Δ : List (Fm PTm l)} (t p k d w : PTm l),
      Prf PRAAx Δ (primeMask p ≐ one) → Prf PRAAx Δ (lt t d) →
      Prf PRAAx Δ (row t p k d w + leftOver R (succ t) p k d w ≐ leftOver R t p k d w))
    (p k d w : PTm n) (hp : Γ ⊢[PRAAx] primeMask p ≐ one) :
    Γ ⊢[PRAAx] le (app factorSum (env4 p k d w)) d := by
  let P : Fm PTm (n+1) := scanPrefix (var 0) (Syn.shift p) (Syn.shift k) (Syn.shift d) (Syn.shift w) +
    leftOver R (var 0) (Syn.shift p) (Syn.shift k) (Syn.shift d) (Syn.shift w) ≐ Syn.shift d
  have result : Γ ⊢[PRAAx] P.subst (Syn.inst d) := by
    apply qfIndUpTo d (P := P) trivial
    · simp only [P,Fm.subst_eq,PTm.subst_add,subFive,Syn.subst_var,
        Syn.inst_zero,Syn.subst_inst_shift]
      exact (congrAdd (sumZero _ (env4 p k d w)) (.eqRefl _)).eqTrans ((LeanProofs.IPRA.zero_add _).eqTrans (init _ _ _ _ hp))
    · simp only [P,Fm.subst_eq,PTm.subst_add,subFive,Syn.subst_var,Syn.repl_zero,subst_repl_shift]
      apply Prf.impI
      let Δ := lt (var 0) (Syn.shift d) :: P :: Γ.map Fm.shift
      have hp' : Δ ⊢[PRAAx] primeMask (Syn.shift p) ≐ one := by
        simpa [primeMask, Syn.shift] using (Order.shift_eq hp).wk.wk
      have pay := consume (Δ := Δ) (var 0) (Syn.shift p) (Syn.shift k) (Syn.shift d)
        (Syn.shift w) hp' Prf.hyp0
      exact (congrAdd (sumNext _ _ _) (.eqRefl _)).eqTrans ((add_assoc _ _ _).eqTrans
        ((congrAdd (.eqRefl _) pay).eqTrans Prf.hyp1))
  simp only [P,Fm.subst_eq,PTm.subst_add,subFive,Syn.subst_var,
    Syn.inst_zero,Syn.subst_inst_shift] at result
  exact le_of_eq_add (result.eqSymm.eqTrans (congrAdd (factorRead (env4 p k d w)).eqSymm (.eqRefl _)))

#print axioms factorBoundGuarded
end GRHPort.GuardedBudget
