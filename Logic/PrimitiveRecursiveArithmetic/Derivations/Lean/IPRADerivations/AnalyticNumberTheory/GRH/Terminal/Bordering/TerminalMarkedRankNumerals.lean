import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Filling.TerminalFillingRankReading
import IPRADerivations.Core.Evaluation

/-!
# Closed numeral instances of the marked rank formula

The standard-model evaluator and the evaluator used by the object
numeral proofs agree on each PR term. This permits a numeral instance
of the marked rank formula to be proved by finite computation.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalMarkedRankNumerals

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.PacketLanguage (value)
open LeanProofs.ConciseIPRA.PTm (succ)
open GaussianRationalRowIndependence (transpose)
open GaussianRationalRankNullityCriterion (rank)
open TerminalFillingPolynomialRows (coefficientTable commonHorizon)
open TerminalFillingDiagramRows (diagramPolynomials)
open TerminalFillingDiagramGrid (increasingPolynomials markedFullRank)
open TerminalFillingProductAction (retainedFillingCount)

open scoped Fm

set_option autoImplicit false

variable {k : ℕ}

private theorem program_value_eq_ev (p : PR k) : ∀ e : Fin k → ℕ, value p e = PR.ev p e := by
  induction p with
  | zero => exact fun _ => rfl
  | succ => exact fun _ => rfl
  | proj i => exact fun _ => rfl
  | comp f gs hf hg =>
      intro e
      simp only [value, PR.ev, hf, hg]
  | prec f g hf hg =>
      intro e
      let params := Fin.tail e
      let left : ℕ → ℕ := Nat.rec (value f params)
        (fun j a => value g (Fin.cases j (Fin.cases a params)))
      let right : ℕ → ℕ := Nat.rec (PR.ev f (Fin.tail e))
        (fun j a => PR.ev g (Fin.cons j (Fin.cons a (Fin.tail e))))
      have agrees (fuel : ℕ) : left fuel = right fuel := by
        induction fuel with
        | zero => exact hf params
        | succ i ih =>
            change value g (Fin.cases i (Fin.cases (left i) params)) =
              PR.ev g (Fin.cons i (Fin.cons (right i) (Fin.tail e)))
            rw [ih, hg]
            apply congrArg (PR.ev g)
            funext j
            refine Fin.cases rfl (fun j => Fin.cases rfl (fun _ => rfl) j) j
      exact agrees (e 0)

theorem term_value_eq_ev (t : PTm k) (e : Fin k → ℕ) : termValue t e = PTm.ev e t := by
  induction t with
  | var i => rfl
  | app p ts ih => simp only [termValue, PTm.ev, program_value_eq_ev, ih]

/-- Equality at a fixed valuation gives an object derivation of the
closed substitution by those numerals. -/
theorem prove_eq_at_numerals (s t : PTm k) (e : Fin k → ℕ) (h : termValue s e = termValue t e) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Syn.subst (fun i => num (e i)) s ≐ Syn.subst (fun i => num (e i)) t :=
  LeanProofs.IPRA.eval_eq e s t (by simpa only [term_value_eq_ev] using h)

theorem prove_marked_full_rank_at_numerals (D P b d count : PTm k) (e : Fin k → ℕ)
    (h : naturalTerms.Holds (markedFullRank D P b d count) e) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] (markedFullRank D P b d count).subst (fun i => num (e i)) := by
  let F := diagramPolynomials D P d count
  let H := commonHorizon (increasingPolynomials D d) F b d (retainedFillingCount D d) count
  let R := rank (transpose (coefficientTable F b d count H) count (succ H)) (succ H) count
  change termValue R e = termValue count e at h
  change ([] : List (Fm PTm 0)) ⊢[PRAAx] Syn.subst (fun i => num (e i)) R ≐ Syn.subst (fun i => num (e i)) count
  exact prove_eq_at_numerals R count e h

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalMarkedRankNumerals
