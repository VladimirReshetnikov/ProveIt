import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.FirstLayerPhi
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.LayerSplit

/-!
# GRH in iPRA, step 49: the compiled product over primes in progressions

For the GRH packet `(m, 0, 0, 1)` with `m ≥ 1` and `x ≥ 2`, the compiled prime product is

    A_m(x) = (Π_{r ≤ m, r ∣ m} P(x; r)^{φ(r)}) · H_m(x),

where `P(x; r)` is the product of the primes `p ≤ x` with `p ≡ 1 (mod r)` (`apProd`) and `H_m(x)` collects the
prime powers `p^k ≤ x` with `k ≥ 2` (`higherLayers`). This is the arithmetic form used by the analytic route:
the first layer of `A_m` is a product over the progressions `1 mod r`, `r ∣ m`, with the totient weights
(`prime_product_phi`). It combines `GRH/Evaluators/Shared/LayerSplit.prime_product_split` (the first layer, through
`GRH/Arithmetic/Polynomials/RootCount.root_degree_one`) with `GRH/Evaluators/Shared/FirstLayerPhi.first_layer_phi` (`gcd(m, p − 1) = Σ_{r ∣ m, r ∣ p − 1} φ(r)`).
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open LeanProofs.ConciseIPRA
open LeanProofs.IPRA
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open scoped Fm
open LeanProofs.ConciseIPRA.PTm (app zero succ)
open LeanProofs.IPRA.PTm (monus num pred)

variable {k : Nat} {Γ : List (Fm PTm k)}

/-- The two pinned first-layer products agree. -/
theorem firstLayer_eq (m x : PTm k) : Γ ⊢[PRAAx] firstLayer' m x ≐ firstLayer m x := .eqRefl _

/-- `A_m(x) = (Π_{r ∣ m} P(x; r)^{φ(r)}) · H_m(x)` for `m ≥ 1` and `x ≥ 2`. -/
theorem prime_product_phi (m x : PTm k) (hm : Γ ⊢[PRAAx] le (succ zero) m) (hx : Γ ⊢[PRAAx] le (num 2) x) :
    Γ ⊢[PRAAx] app RiemannIPRA.primeProduct (five m zero zero (succ zero) x) ≐ phiProd m x * higherLayers m x :=
  (prime_product_split m x hm hx).eqTrans
    (congrMul ((firstLayer_eq m x).eqTrans (first_layer_phi m x hm)) (.eqRefl _))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
