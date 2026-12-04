import IPRADerivations.AnalyticNumberTheory.GRH.Certificates.Reports.WiderBoxCountedMargin
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.Taylor.QuarticTaylorBudgets

/-!
# Primitive-recursive precision for the literal contour grids

The production term for the Jensen resolution uses two bounded binary
searches and a power of two. The readback holds for every assignment.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedGridResolutionTerm

open_ipra
open LeanProofs.IPRA.Analysis.GaussianRootSchedule (binaryLength)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue)
open QuarticTaylorBudgets (read_binaryLength)
open StandardArithmetic (eval_add eval_mul eval_succ eval_zero eval_two eval_pw)
open StandardGaussianFiniteFolds (eval_numeral)
open WiderBoxMargin (majorant)
open WiderBoxCountedMargin (precisionExponent resolution)

variable {n : ℕ}

/-- The report's magnitude majorant as an object term. -/
def majorantT (q H : PTm n) : PTm n := num 256*succ q*pw (H+num 8) two

/-- The sharp precision exponent as an object term. -/
def precisionExponentT (q L H : PTm n) : PTm n :=
  binaryLength (two*majorantT q H)*(num 13+num 11*binaryLength (num 128*L))

/-- The explicit mesh resolution used in the sharper report receiver. -/
def resolutionT (q L H : PTm n) : PTm n := pw two (succ (precisionExponentT q L H))

theorem read_majorantT (q H : PTm n) (e : Fin n → ℕ) :
    termValue (majorantT q H) e = majorant (termValue q e) (termValue H e) := by
  simp only [majorantT,majorant,eval_mul,eval_add,eval_pw,eval_numeral,eval_succ,eval_zero,Nat.reduceAdd]

theorem read_precisionExponentT (q L H : PTm n) (e : Fin n → ℕ) :
    termValue (precisionExponentT q L H) e =
      precisionExponent (termValue q e) (termValue L e) (termValue H e) := by
  simp only [precisionExponentT,precisionExponent,read_binaryLength,read_majorantT,
    eval_mul,eval_add,eval_two,eval_numeral]

theorem read_resolutionT (q L H : PTm n) (e : Fin n → ℕ) :
    termValue (resolutionT q L H) e = resolution (termValue q e) (termValue L e) (termValue H e) := by
  simp only [resolutionT,resolution,read_precisionExponentT,eval_pw,eval_succ,eval_zero,Nat.reduceAdd]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedGridResolutionTerm
