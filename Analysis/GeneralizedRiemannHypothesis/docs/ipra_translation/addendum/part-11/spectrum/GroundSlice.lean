import DegreeSpectrum
import FactorWitness
import IPRADerivations.Core.Evaluation

namespace GRHPort.GroundSlice
open_ipra exports
open LeanProofs.IPRA.Analysis.Products (fact)
open GRHPort.DegreeSpectrum
set_option maxRecDepth 200000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
variable {n : Nat} {Γ : List (Fm PTm n)}

/-- The finite calculation uses the literal saturation layer once.
Its output bounds all exponents in a single object proof. -/
theorem fromGround (d H u b s bound : Nat)
    (ok : LeanProofs.ConciseIPRA.PTm.ev Fin.elim0
      (monus (literal (num d) (num H) (num u) (num b) (succ (succ (num s))) (fact (num d))) (num bound)) = 0)
    (j : PTm n) :
    Γ ⊢[PRAAx] le (literal (num d) (num H) (num u) (num b) (succ (succ (num s))) (succ j)) (num bound) := by
  apply le_trans (rootMaximum _ _ _ _ _ _)
  have e := eval_ground (n := n) (Γ := Γ) _ 0 ok
  convert e using 1
  simp only [le,PTm.subst_monus,literal,PTm.subst_app,PTm.subst_num,
    PTm.subst_succ,fact,subst_ap2,PTm.subst_zero]
  congr 1
  apply congrArg (fun x => monus x (num bound))
  congr 1; funext i; fin_cases i <;> simp [GRHPort.Scan.six,GRHPort.Scan.push,
    PTm.subst_num,PTm.subst_succ, fact,subst_ap2]

/-- X²−1 over F₂ has only the one distinct degree-one factor at every layer. -/
theorem binarySquare (j : PTm n) :
    Γ ⊢[PRAAx] le (literal (num 2) zero zero one two (succ j)) one := by
  apply fromGround 2 0 0 1 0 1
  decide

theorem binarySquareClosed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 1
    (le (literal (num 2) zero zero one two (succ (var 0))) one) :=
  closeUniv 1 (binarySquare (var 0))

/-- Multiplicity two in the dividend never creates a second root. -/
theorem binarySquareExactClosed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 1
    (literal (num 2) zero zero one two (succ (var 0)) ≐ one) :=
  closeUniv 1 (le_antisymm (binarySquare (var 0))
    (GRHPort.FactorWitness.positiveCycloAll zero one (succ (var 0))))

#print axioms binarySquareExactClosed
#print axioms binarySquareClosed
#print axioms fromGround
end GRHPort.GroundSlice
