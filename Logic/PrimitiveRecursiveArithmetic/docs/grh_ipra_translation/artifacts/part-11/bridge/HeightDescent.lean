import IPRADerivations.Core.CommonLemmas
import IPRADerivations.Core.Tactic

/-! Arithmetic inside the iPRA object calculus for the maximum-rank minimizer argument.
    The hypotheses are the cleared positive rational costs of a sum and intersection. -/

namespace GRHPort.HeightDescent
open_ipra
variable {n : Nat} {Γ : List (Fm PTm n)}

theorem rigidFactors {a b x y : PTm n}
    (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b)
    (hx : Γ ⊢[PRAAx] le a x) (hy : Γ ⊢[PRAAx] le b y)
    (hxy : Γ ⊢[PRAAx] le (x*y) (a*b)) :
    Γ ⊢[PRAAx] ((x ≐ a) ⋏ (y ≐ b)) := by
  have hxb : Γ ⊢[PRAAx] le (x*b) (a*b) := le_trans (mul_le_mul_left x hy) hxy
  have hax : Γ ⊢[PRAAx] le x a := Common.mul_cancel_le hb
    (le_congr (mul_comm _ _) (mul_comm _ _) hxb)
  have hay : Γ ⊢[PRAAx] le (a*y) (a*b) := le_trans (mul_le_mul_right y hx) hxy
  exact .andI (le_antisymm hax hx) (le_antisymm (Common.mul_cancel_le ha hay) hy)

abbrev hypotheses (a b x y : PTm n) : Fm PTm n :=
  ((le one a ⋏ le one b) ⋏ (le a x ⋏ le b y)) ⋏ le (x*y) (a*b)

private theorem factors {a b x y : PTm n} (h : Γ ⊢[PRAAx] hypotheses a b x y) :
    Γ ⊢[PRAAx] ((x ≐ a) ⋏ (y ≐ b)) :=
  rigidFactors h.andE₁.andE₁.andE₁ h.andE₁.andE₁.andE₂
    h.andE₁.andE₂.andE₁ h.andE₁.andE₂.andE₂ h.andE₂

abbrev statement : Fm PTm 6 :=
  let a := var 0; let b := var 1; let x := var 2; let y := var 3
  let r := var 4; let s := var 5
  hypotheses a b x y ⟶ (le r s ⋏ ((x ≐ a) ⟶ le s r)) ⟶
    (((x ≐ a) ⋏ (y ≐ b)) ⋏ (s ≐ r))

/-- Equal least normalized costs force equal costs of the sum and intersection.
    If the first minimizing plane had greatest rank, taking that sum preserves its rank. -/
theorem maximalMinimizerClosed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 6 statement := by
  apply closeUniv
  apply Prf.impI
  apply Prf.impI
  refine .andI (factors Prf.hyp1) ?_
  exact le_antisymm (.impE (Prf.andE₂ Prf.hyp0) (factors Prf.hyp1).andE₁)
    (Prf.andE₁ Prf.hyp0)

#print axioms maximalMinimizerClosed
#check maximalMinimizerClosed
end GRHPort.HeightDescent
