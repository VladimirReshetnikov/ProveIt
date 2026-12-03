import IPRADerivations.Analysis.Exponential.FiniteSeries.Products.GaussianScalarExponentialDiagonal
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianRationalMatrixFiniteSums

/-! Exactly remove the constant and linear increment terms from an
original finite factorial coefficient. The remaining sum starts at
increment degree two and retains every coefficient from the diagonal. -/

set_option autoImplicit false
set_option maxHeartbeats 170000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalTaylorIncrementDiagonal

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qadd qmul)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr)
open GaussianReciprocalHorner (qmul_one_right)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalNaturalScale (natScale_one_canonical)
open GaussianRationalFiniteSum (sum)
open GaussianScalarExponentialDiagonal
  (coefficient coefficient_zero coefficient_succ_weighted coefficient_canonical diagonal_at_sum
    termBody term_at data)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def highPart (h x e : PTm n) : PTm n := sum (offB termBody) e (pairT two (data h x (succ e)))

private theorem coefficient_one (h : PTm n) (hc : Γ ⊢[PRAAx] GaussianRationalHorner.canonical h) :
    Γ ⊢[PRAAx] coefficient h one ≐ h :=
  (natScale_one_canonical _ (coefficient_canonical h one)).eqSymm.eqTrans
    ((coefficient_succ_weighted h zero).eqTrans
      ((qmul_congr (.eqRefl _) (coefficient_zero h)).eqTrans (qmul_one_right _ hc)))

private theorem constant_term (h x e : PTm n) :
    Γ ⊢[PRAAx] inst2 termBody zero (data h x (succ e)) ≐ coefficient x (succ e) := by
  have index : Γ ⊢[PRAAx] monus (succ e) zero ≐ succ e := monus_zero _
  have read : Γ ⊢[PRAAx] coefficient x (monus (succ e) zero) ≐ coefficient x (succ e) := by
    ipra_congr (coefficient (var 0) (var 1) : PTm 2) with [.eqRefl x,index]
  exact (term_at h x (succ e) zero).eqTrans ((qmul_congr (coefficient_zero h) read).eqTrans
    ((qmul_commutative _ _).eqTrans (qmul_one_right _ (coefficient_canonical _ _))))

private theorem linear_term (h x e : PTm n) (hc : Γ ⊢[PRAAx] GaussianRationalHorner.canonical h) :
    Γ ⊢[PRAAx] inst2 termBody one (data h x (succ e)) ≐ qmul h (coefficient x e) := by
  have index : Γ ⊢[PRAAx] monus (succ e) one ≐ e := (succ_monus_succ e zero).eqTrans (monus_zero _)
  have read : Γ ⊢[PRAAx] coefficient x (monus (succ e) one) ≐ coefficient x e := by
    ipra_congr (coefficient (var 0) (var 1) : PTm 2) with [.eqRefl x,index]
  exact (term_at h x (succ e) one).eqTrans (qmul_congr (coefficient_one h hc) read)

/-- The actual coefficient of the sum has the exact first-order
part and a finite remainder divisible termwise by the square of the
increment. -/
theorem increment_split (h x e : PTm n) (hc : Γ ⊢[PRAAx] GaussianRationalHorner.canonical h) :
    Γ ⊢[PRAAx] coefficient (qadd h x) (succ e) ≐
      qadd (qadd (coefficient x (succ e)) (qmul h (coefficient x e))) (highPart h x e) := by
  let y := data h x (succ e)
  have first : Γ ⊢[PRAAx] sum termBody one y ≐ coefficient x (succ e) :=
    GaussianRationalFiniteSum.sum_singleton termBody y (constant_term h x e) (coefficient_canonical x (succ e))
  have second : Γ ⊢[PRAAx] sum termBody two y ≐ qadd (coefficient x (succ e)) (qmul h (coefficient x e)) :=
    (GaussianRationalFiniteSum.sum_succ termBody one y).eqTrans (qadd_congr first (linear_term h x e hc))
  have count : Γ ⊢[PRAAx] succ (succ e) ≐ two+e := by ipra_ring
  have split : Γ ⊢[PRAAx] sum termBody (two+e) y ≐ qadd (sum termBody two y) (highPart h x e) :=
    GaussianRationalMatrixFiniteSums.sum_split termBody two e y
  exact (diagonal_at_sum h x (succ e)).eqSymm.eqTrans
    ((GaussianRationalFiniteSum.sum_index_congr termBody count (.eqRefl y)).eqTrans
      (split.eqTrans (qadd_congr second (.eqRefl _))))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalTaylorIncrementDiagonal
