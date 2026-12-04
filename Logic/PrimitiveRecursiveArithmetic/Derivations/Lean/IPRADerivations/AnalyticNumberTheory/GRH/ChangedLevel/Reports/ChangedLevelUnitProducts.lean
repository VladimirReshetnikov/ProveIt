import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.CoprimeModulus
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Convolution.Multiplicative

/-!
# Unit products under reduction to a divisor modulus

For the changed-level character evaluator, units are preserved by
multiplication and reduction. A product modulo the larger modulus reduces to
the product of the projected residues modulo the smaller modulus.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ChangedLevelUnitProducts

open_ipra exports
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (eq_of_dvd')
open LeanProofs.IPRA.DiophantineNumberTheory.QuarticStep (congrGcd)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- A reduced product is a unit exactly when both factors are units. -/
theorem unit_rem_product (r s : PTm n) {Q : PTm n}
    (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q)) :
    Γ ⊢[PRAAx] ((gcd (rem (r * s) Q) Q ≐ one) ⟶ ((gcd r Q ≐ one) ⋏ (gcd s Q ≐ one))) ⋏
      (((gcd r Q ≐ one) ⋏ (gcd s Q ≐ one)) ⟶ (gcd (rem (r * s) Q) Q ≐ one)) := by
  have hg := Multiplicative.gcd_rem hQ (r * s)
  refine .andI (.impI ?_) (.impI ?_)
  · have hu : (gcd (rem (r * s) Q) Q ≐ one) :: Γ ⊢[PRAAx] gcd (r * s) Q ≐ one :=
      hg.wk.eqSymm.eqTrans Prf.hyp0
    have hv := (congrGcd (mul_comm s r) (.eqRefl Q)).eqTrans hu
    exact .andI (CoprimeModulus.cop_of_mul hQ.wk hv) (CoprimeModulus.cop_of_mul hQ.wk hu)
  · exact hg.wk.eqTrans
      (CoprimeModulus.cop_mul hQ.wk (.andE₁ Prf.hyp0) (.andE₂ Prf.hyp0))

/-- Reduction to a divisor modulus preserves multiplication of residue classes. -/
theorem remainder_product_down {r s q Q : PTm n}
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q))
    (hqQ : Γ ⊢[PRAAx] dvd q Q) :
    Γ ⊢[PRAAx] rem (rem (r * s) Q) q ≐ rem (rem r q * rem s q) q :=
  (Division.rem_rem_of_mul hq hQ (eq_of_dvd' hq hqQ)).eqTrans
    (Foundations.ChineseRemainder.rem_mul_congr_both hq
      (Division.rem_idempotent hq).eqSymm (Division.rem_idempotent hq).eqSymm)

/-- A unit modulo a multiple projects to a unit modulo the divisor. -/
theorem unit_project {r q Q : PTm n}
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hqQ : Γ ⊢[PRAAx] dvd q Q)
    (hu : Γ ⊢[PRAAx] gcd r Q ≐ one) :
    Γ ⊢[PRAAx] gcd (rem r q) q ≐ one :=
  (Multiplicative.gcd_rem hq r).eqTrans (Multiplicative.cop_left hq
    ((congrGcd (.eqRefl r) (eq_of_dvd' hq hqQ).eqSymm).eqTrans hu))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ChangedLevelUnitProducts
