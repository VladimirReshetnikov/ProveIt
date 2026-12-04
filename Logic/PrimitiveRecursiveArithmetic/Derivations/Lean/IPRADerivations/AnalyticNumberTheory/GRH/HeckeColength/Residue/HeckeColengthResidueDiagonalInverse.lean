import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueInverseSearch

/-! Invert diagonal cells in reverse address order and multiply their
actual packed inverse vectors. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueDiagonalInverse

open_ipra exports
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open HeckeColengthPackedMinor (modulus width unitWord)
open HeckeColengthPackedProducts (productTable subst_productTable)
open HeckeColengthPivotMatrix (unitVector)
open HeckeColengthResidueAlgebra (productVector subst_productVector)
open HeckeColengthResidueInverseSearch (residueInverse subst_residueInverse)
open HeckeColengthSelectedDeterminant (residueWordVector)
open TerminalRowMultiplicity (subst_digitRows)

set_option autoImplicit false
set_option maxHeartbeats 620000

variable {k : ℕ} {Γ : List (Fm PTm k)}

private def retreat (P C A i V : PTm k) : PTm k :=
  productVector (modulus P) (productTable P C) (width P) V (residueInverse P C (cell A i i))

ipra_subst retreat [subst_productVector, subst_productTable, subst_residueInverse, subst_cell,
  modulus, width, subst_fstT, subst_sndT]

private def args (P C A n : PTm k) : PTm k := pairT (pairT P C) (pairT A n)

ipra_subst args [subst_pairT]

private def inverseBase : PTm 1 := unitVector (fstT (fstT (var 0)))

private def inverseStep : PTm 3 :=
  let x := var 2
  let pc := fstT x
  let an := sndT x
  retreat (fstT pc) (sndT pc) (fstT an) (monus (sndT an) (succ (var 0))) (var 1)

/-- The product of the searched diagonal inverses of the last `s`
rows, ordered for inverting their determinant. -/
def residueDiagonalInverse (P C A n s : PTm k) : PTm k :=
  ap2 (rec2 inverseBase inverseStep) s (args P C A n)

ipra_subst residueDiagonalInverse [subst_ap2, subst_args]

theorem residue_diagonal_inverse_zero (P C A n : PTm k) :
    Γ ⊢[PRAAx] residueDiagonalInverse P C A n zero ≐ unitVector P := by
  refine (rec2_zero inverseBase inverseStep (args P C A n)).eqTrans ?_
  simp only [inverseBase, unitVector, modulus, width, unitWord, residueWordVector, subst_digitRows,
    subst_fstT, subst_sndT, Syn.subst_var]
  have x := fst_pair (Γ := Γ) (pairT P C) (pairT A n)
  have p := x.fstE
  unfold args
  ipra_congr (unitVector (var 0) : PTm 1) with [p]

/-- The next backward step appends the inverse at the literal original
address `n − (s+1)`. -/
theorem residue_diagonal_inverse_succ (P C A n s : PTm k) :
    let i := monus n (succ s)
    Γ ⊢[PRAAx] residueDiagonalInverse P C A n (succ s) ≐
      productVector (modulus P) (productTable P C) (width P)
        (residueDiagonalInverse P C A n s) (residueInverse P C (cell A i i)) := by
  intro i
  refine (rec2_succ inverseBase inverseStep s (args P C A n)).eqTrans ?_
  simp only [inverseStep, subst_retreat, PTm.subst_monus, ConciseIPRA.PTm.subst_succ, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  let x := args P C A n
  let pc := fstT x
  let an := sndT x
  let V := residueDiagonalInverse P C A n s
  change Γ ⊢[PRAAx] retreat (fstT pc) (sndT pc) (fstT an) (monus (sndT an) (succ s)) V ≐
    retreat P C A (monus n (succ s)) V
  have p := fst_pair (Γ := Γ) (pairT P C) (pairT A n)
  have a := snd_pair (Γ := Γ) (pairT P C) (pairT A n)
  unfold pc an x args
  ipra_congr (retreat (var 0) (var 1) (var 2) (monus (var 3) (succ (var 4))) (var 5) : PTm 6)
    with [p.fstE, p.sndE, a.fstE, a.sndE, .eqRefl s, .eqRefl V]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueDiagonalInverse
