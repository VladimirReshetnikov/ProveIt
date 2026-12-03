import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianPositiveRealArithmetic
import IPRADerivations.Analysis.RationalArithmetic.Distances.GaussianRationalMetric
import IPRADerivations.Analysis.RationalArithmetic.Grids.RationalCubeMidpoint

/-! # Norm bounds and scalar order on the nonnegative Gaussian axis -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianPositiveAxisBound

open_ipra
open GaussianPositiveRealArithmetic (positive numerator natural_representation)
open GaussianRationalHorner (canonical represents)
open GaussianRationalMetric (bounded bounded_to_cleared bounded_of_cleared comparison_to_cleared comparison_of_cleared)
open RationalGaussianEmbedding (native canonical_axis_roundtrip embed_from_representation)
open RationalSupMetric (denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- On the canonical nonnegative real axis, the finite norm comparison
is the ordinary rational order comparison with the same radius. -/
theorem bounded_iff_scalar_le (x A B : PTm n)
    (hc : Γ ⊢[PRAAx] canonical x) (hx : Γ ⊢[PRAAx] positive x)
    (hB : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] Fm.iff (bounded x A B)
      (RationalArgmin.rationalLE (fstT x) (RationalCubeMidpoint.fraction A B)) := by
  let r := fstT x
  let N := numerator r
  let D := denominatorOf r
  let u := native (ZT.ofNat N)
  let target := RationalCubeMidpoint.fraction A B
  have hD : Γ ⊢[PRAAx] le one D := RationalArgmin.denominator_positive r
  have hr := natural_representation r hx.andE₂
  have ht := RationalCubeMidpoint.fraction_represents A B hB
  have rep : Γ ⊢[PRAAx] represents x u D :=
    GaussianRationalHorner.represents_congr (canonical_axis_roundtrip x hc hx.andE₁)
      (GaussianRootAlgebra.equal_of_code (.eqRefl _)) (.eqRefl _)
      (embed_from_representation r (ZT.ofNat N) D hr)
  have hn : Γ ⊢[PRAAx] ComplexLogarithmRemainder.normSq u ≐ N*N := by
    apply deriveNat
    simp only [u, native, ComplexLogarithmRemainder.normSq_code, ZT.toZ_ofNat]
    ipra_simps
    ring
  have left : Γ ⊢[PRAAx] (B*B)*ComplexLogarithmRemainder.normSq u ≐ (B*N)*(B*N) :=
    (congrMul (.eqRefl _) hn).eqTrans (by ipra_ring)
  have right : Γ ⊢[PRAAx] (A*A)*(D*D) ≐ (A*D)*(A*D) := by ipra_ring
  refine .andI (.impI ?_) (.impI ?_)
  · have h := bounded_to_cleared x u D A B hD.wk hB.wk rep.wk Prf.hyp0
    exact comparison_of_cleared r target N A D B hD.wk hB.wk hr.wk ht.wk
      (Common.le_of_sq_le (le_congr left.wk right.wk h))
  · have h := comparison_to_cleared r target N A D B hr.wk ht.wk Prf.hyp0
    exact bounded_of_cleared x u D A B hD.wk hB.wk rep.wk
      (le_congr left.eqSymm.wk right.eqSymm.wk (Common.mul_le_mul h h))

end LeanProofs.IPRA.Analysis.GaussianPositiveAxisBound
