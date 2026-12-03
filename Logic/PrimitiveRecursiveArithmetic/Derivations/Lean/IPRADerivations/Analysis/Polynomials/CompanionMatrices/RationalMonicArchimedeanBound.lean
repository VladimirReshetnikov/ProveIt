import IPRADerivations.Analysis.Polynomials.RootFinding.Characteristic.GaussianCharacteristicDeterminantProduct
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicScalarNorm
import IPRADerivations.Analysis.RationalArithmetic.Powers.RationalScalarPowerGaussianEmbedding

/-!
# Archimedean bounds for the actual rational monic norm

The computed root products approximate the embedding of the original
rational determinant. Their cofinal bounds yield a cleared inequality
for the actual power of that norm.
-/

namespace LeanProofs.IPRA.Analysis.RationalMonicArchimedeanBound

open_ipra
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_sq)
open GaussianCharacteristicDeterminantProduct (rootProduct rootProductBounds tolerance)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalReciprocal (bound_congr bounded_power)
open RationalMonicScalarNorm (norm norm_embedding embeddedMatrix)
open RationalGaussianEmbedding (embed embed_represents native)
open RationalScalarPowerGaussianEmbedding (power power_embedding)
open RationalSupMetric (numeratorOf denominatorOf)
open ComplexLogarithmRemainder (normSq normSq_eval)

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem norm_root_product (F G m t : PTm n) (hm : Γ ⊢[PRAAx] le one m) : Γ ⊢[PRAAx]
    distanceBounded (embed (norm F G m)) (rootProduct (embeddedMatrix F G m) m t)
      one (tolerance (embeddedMatrix F G m) m t) :=
  distance_congr (norm_embedding F G m).eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (GaussianCharacteristicDeterminantProduct.determinant_product _ _ _ hm)

private theorem cleared_bound (q U V : PTm n) (hv : Γ ⊢[PRAAx] le one V)
    (h : Γ ⊢[PRAAx] bounded (embed q) U V) : Γ ⊢[PRAAx]
    le (V*zabs (numeratorOf q)) (U*denominatorOf q) := by
  have e : Γ ⊢[PRAAx] normSq (native (numeratorOf q)) ≐ zabs (numeratorOf q)*zabs (numeratorOf q) := by
    apply deriveNat
    rw [normSq_eval,zabs_sq]
    simp only [native,ComplexLogarithmRemainder.eval_re_code,ComplexLogarithmRemainder.eval_im_code,
      ZT.toZ_ofNat,Q.mk_zero,map_zero]
    ring
  have hs := GaussianRationalMetric.bounded_to_cleared _ _ _ _ _ (RationalArgmin.denominator_positive q)
    hv (embed_represents q) h
  have lhs : Γ ⊢[PRAAx] (V*V)*normSq (native (numeratorOf q)) ≐
      (V*zabs (numeratorOf q))*(V*zabs (numeratorOf q)) :=
    (congrMul (.eqRefl _) e).eqTrans (by ipra_ring)
  exact Common.le_of_sq_le (le_congr lhs (by ipra_ring) hs)

theorem norm_power_bound (F G m S U V K : PTm n) (hm : Γ ⊢[PRAAx] le one m) (hv : Γ ⊢[PRAAx] le one V)
    (h : Γ ⊢[PRAAx] rootProductBounds (embeddedMatrix F G m) m U V K) : Γ ⊢[PRAAx]
    le (pw V S*zabs (numeratorOf (power (norm F G m) S))) (pw U S*denominatorOf (power (norm F G m) S)) := by
  have rootBound := GaussianCharacteristicDeterminantProduct.determinant_bound _ _ _ _ _ hm hv h
  have normBound := bound_congr (norm_embedding F G m).eqSymm (.eqRefl _) (.eqRefl _) rootBound
  have powerBound := bounded_power _ _ _ S hv normBound
  exact cleared_bound _ _ _ (GaussianFactorBudget.power_positive _ _ hv)
    (bound_congr (power_embedding (norm F G m) S).eqSymm (.eqRefl _) (.eqRefl _) powerBound)

theorem actual_norm_root_product_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 4
    (le one (var 2) ⟶ distanceBounded (embed (norm (var 0) (var 1) (var 2)))
      (rootProduct (embeddedMatrix (var 0) (var 1) (var 2)) (var 2) (var 3))
      one (tolerance (embeddedMatrix (var 0) (var 1) (var 2)) (var 2) (var 3))) :=
  closeUniv 4 (.impI (norm_root_product _ _ _ _ Prf.hyp0))

theorem actual_norm_power_bound_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 7
    (le one (var 2) ⟶ le one (var 5) ⟶
      rootProductBounds (embeddedMatrix (var 0) (var 1) (var 2)) (var 2) (var 4) (var 5) (var 6) ⟶
      le (pw (var 5) (var 3)*zabs (numeratorOf (power (norm (var 0) (var 1) (var 2)) (var 3))))
        (pw (var 4) (var 3)*denominatorOf (power (norm (var 0) (var 1) (var 2)) (var 3)))) :=
  closeUniv 7 (.impI (.impI (.impI (norm_power_bound _ _ _ _ _ _ _ hyp2 Prf.hyp1 Prf.hyp0))))

end LeanProofs.IPRA.Analysis.RationalMonicArchimedeanBound
