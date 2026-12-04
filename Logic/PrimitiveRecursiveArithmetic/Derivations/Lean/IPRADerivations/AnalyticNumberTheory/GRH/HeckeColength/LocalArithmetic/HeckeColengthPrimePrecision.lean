import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.LocalArithmetic.HeckeColengthPrimeInverse
import IPRADerivations.Foundations.RuntimeWordAppend

/-!
# Reduce the actual tensor product at the residue prime

The prime word action reads precisely the tensor contraction
directly at the lower modulus. It keeps the same table entries and
basis vectors as the lifted prime-power packet.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthPrimePrecision

open_ipra exports
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit)
open LeanProofs.IPRA.Foundations.RuntimeWordAppend (divide_spec)
open HeckeColengthMonicResidueRepack (pack_residue_vector_at)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable)
open HeckeColengthPrimeInverse (primeWordAction)
open HeckeColengthResidueAlgebra (productVector product_vector_at)
open HeckeColengthSelectedDeterminant (residueWordVector)
open TerminalJetResidueProducts (productCoordinate)

set_option autoImplicit false
set_option maxHeartbeats 410000

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- Reducing first modulo a positive multiple of p gives the
same remainder modulo p. -/
theorem rem_of_multiple_precision (q p c x : PTm k)
    (hq : Γ ⊢[PRAAx] le one q) (hp : Γ ⊢[PRAAx] le one p) (multiple : Γ ⊢[PRAAx] q ≐ p*c) :
    Γ ⊢[PRAAx] rem (rem x q) p ≐ rem x p := by
  have division := (divide_spec q x hq).andE₁
  have split : Γ ⊢[PRAAx] x ≐ rem x q + p*(c*quo x q) :=
    division.eqTrans ((add_comm _ _).eqTrans
      (congrAdd (.eqRefl (rem x q)) ((congrMul multiple (.eqRefl (quo x q))).eqTrans (mul_assoc _ _ _))))
  exact ((congrAp2 remF split (.eqRefl p)).eqTrans (rem_add_mul' (Common.pos_of_one_le hp))).eqSymm

/-- A live higher-precision product coordinate reduces to the
product computed directly at the prime using the original tensor. -/
theorem product_vector_prime_precision_at (q p c T D A B l : PTm k)
    (hq : Γ ⊢[PRAAx] le one q) (hp : Γ ⊢[PRAAx] le one p) (multiple : Γ ⊢[PRAAx] q ≐ p*c)
    (hl : Γ ⊢[PRAAx] lt l D) :
    Γ ⊢[PRAAx] rem (entry (productVector q T D A B) l) p ≐ entry (productVector p T D A B) l := by
  refine (congrAp2 remF (product_vector_at q T D A B l hl) (.eqRefl p)).eqTrans ?_
  refine (?_ : Γ ⊢[PRAAx] rem (productCoordinate q T D A B l) p ≐ productCoordinate p T D A B l).eqTrans
    (product_vector_at p T D A B l hl).eqSymm
  unfold productCoordinate
  exact rem_of_multiple_precision q p c _ hq hp multiple

/-- The actual prime word action has the live digits of the exact
contraction over the lower modulus and same tensor. -/
theorem prime_word_action_reduce_precision_at (P C p c A W l : PTm k)
    (hq : Γ ⊢[PRAAx] le one (modulus P)) (hp : Γ ⊢[PRAAx] le one p)
    (multiple : Γ ⊢[PRAAx] modulus P ≐ p*c)
    (hl : Γ ⊢[PRAAx] lt l (width P)) :
    Γ ⊢[PRAAx] digit p (primeWordAction P C p A W) l ≐
      entry (productVector p (productTable P C) (width P) A (residueWordVector p (width P) W)) l := by
  let d := width P
  let T := productTable P C
  let B := residueWordVector p d W
  exact (pack_residue_vector_at p d (productVector (modulus P) T d A B) l hp hl).eqTrans
    (product_vector_prime_precision_at (modulus P) p c T d A B l hq hp multiple hl)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthPrimePrecision
