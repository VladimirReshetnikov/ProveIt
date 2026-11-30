# Object proofs for the first-power scan

Run `python3 replay.py` with Lean 4.32.0 on PATH, or specify its executable via the environment variable `LEAN`. Only Python's standard library and Lean's bundled Std library are used. Everything except the toolchain is included. The runner creates and removes a temporary build directory.

## Theorems

* `GRHPort.Scan.rootOne` gives a `Prf PRAAx Γ` proof of the equality of the literal `rootDegree(d,H,u,v,p,1)` and the compiled sum of `divides(p,1,a,d,residueWord(d,H,u,v,p))` over all a less than p, for terms d=S i and p=S(S j).
* `residueCyclo` proves the actual specialized `residueWord(d,0,0,1,p)=p−1` for d=S i and p=S(S l). `cycloFirst` composes this with `rootOne`, giving exactly the scan of `divides(p,1,a,d,p−1)` over words a<p.
* `factorOne` removes all higher-degree rows in the original `factorSum` at k=1. `irredOne` collapses the irreducibility test at degree one.
* `firstPowerBound` derives the unconditional estimate `rootDegree(d,H,u,v,p,1) ≤ p`, with the same successor inputs as above. It checks that each word contributes at most one and inducts on the scan length.
* `factorBound` produces the unguarded degree upper bound for a given PR residual whose initial and local conservation equations have empty-context object proofs. `residual` applies to an arbitrary compiled sum and budget. These are conditional rules.
* `primeFactorBound` carries the actual hypothesis `primeCode(p)=1` through the quantifier-free induction. Its two local residual equations need only be proved under that hypothesis.
* `sumRead`, `sumZero`, `sumNext`, `prodRead`, `prodZero` and `prodNext` expose the exact compiled aggregate recursions.

## Sources

All upstream modules below were read at ProveIt commit `b668b4bd86d087cd626d830b10af32cc8ad18b09`. The sources directory holds comparison inputs used to verify that the complete packet and polynomial namespaces match. The upstream license is included.

| File | Repository path | Git blob |
|---|---|---|
| ClosedAdapter.lean | Analysis/GeneralizedRiemannHypothesis/docs/ipra_translation/formal/lean/ClosedAdapter.lean | d3f9ed74dbfe94f3e3386fdd38ca70256a005d02 |
| ObjectEndpoint.lean | Analysis/GeneralizedRiemannHypothesis/docs/ipra_translation/formal/lean/ObjectEndpoint.lean | 74f0bd1f9f93b563cb6d0b325989088386d2e8cd |
| PacketEndpoint.lean | Analysis/GeneralizedRiemannHypothesis/docs/ipra_translation/formal/lean/PacketEndpoint.lean | b9db0b367c30d50d30127eb8373393726ab04472 |
| OptionalRoot.lean | Analysis/GeneralizedRiemannHypothesis/docs/ipra_translation/formal/lean/OptionalRoot.lean | 3b0f7e31ec81e5b5af92c34f3a4dde348faa4050 |
| sources/PacketLanguage.lean | Logic/PrimitiveRecursiveArithmetic/Derivations/Lean/IPRADerivations/AnalyticNumberTheory/Riemann/PacketLanguage.lean | 82e6f80b4082841dce9bde3a16ee79558b97670c |
| sources/PolynomialCode.lean | Logic/PrimitiveRecursiveArithmetic/Derivations/Lean/IPRADerivations/AnalyticNumberTheory/Riemann/PolynomialCode.lean | 2febb1407f6ac1d2355e8cb9803ea824dd618306 |

The new Lean modules are FactorScan, UnitMask, FirstLayer, LinearDivisors, GuardedBudget, CountBudget, QuotientEdge, and ResidueWord. The unmodified OptionalRoot imports PacketEndpoint and contains the inherited two-premise signed receiver `packet_from_signed_bounds`. The full Lean build audit appears in replay.txt. The analytic bridge and the final closed GRH judgment remain open.
