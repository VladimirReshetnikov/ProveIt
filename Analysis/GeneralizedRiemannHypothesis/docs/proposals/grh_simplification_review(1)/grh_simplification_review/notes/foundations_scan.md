# Supporting-foundations scan

Snapshot: cb598e155abe988e665222b7865f30f2c10bebef. No verified substantial new contraction emerged in the sampled foundations. This is a record of useful negative checks, not a claim that none exists.

## All-rank Galois representations

Temptation: the final rank r is odd (r is a power of 3), so bypass `Lib/GaloisRep/Main/AllRanks.lean` (798 lines) and its theta-lift cancellation, calling `sphericalCompat_of_odd`.

Obstacle: the congruence construction genuinely uses auxiliary definite spaces of rank r+t=6r, which is even because t=5r. `New/Congruences/GaloisRepresentations/SelmerHypotheses.lean:558` requires `Odd (card r) ∧ Odd O.rankDiff`. `AttachedRepresentations.lean:89` verifies exactly these parities for descent pairs, and its `isRepOfType_of_hasProductLabel` uses all-rank compatibility at spherical places around lines 682--685. Changing t to even changes a parity hypothesis of the Selmer argument, not just a coarse numerical bound.

## Grunwald

`Lib/ClassField/Grunwald.lean` (936 lines) proves only prime-exponent Grunwald, not an unnecessarily general cyclic-degree theorem. General prime-degree steps are used in `Lib/GaloisRep/LocalGlobal/IwahoriCompatibility.lean` and `LabelCompatibility.lean` to handle arbitrary tame local characters and unramified characters of prime order. Replacing quadratic steps by square-root weak approximation does not remove this dependency.

## Hecke continuation

`Lib/ClassField/HeckeL/ContinuationAtOne.lean` (957 lines) already proves only continuation near s=1 from real s>=1, plus the prime-density and nonvanishing consequences that are used. It is not a full functional-equation/Tate-thesis formalization that can simply be dropped in favor of a local result.

## Pseudorepresentations

`Lib/GaloisRep/Pseudocharacter/Pseudorepresentations.lean` (615 lines) already assumes all polynomial trace identities, rather than formalizing full Procesi invariant theory. Its core `exists_rep_of_trace_identities` (around 485--561) uses the finite-dimensional quotient by the trace-pairing kernel, absence of square-zero ideals, Newton integrality on idempotents and Wedderburn. A broad suggestion to reconstruct from finite trace coordinates is already largely realized.

## Killing polynomials

`Lib/GaloisRep/KillingPolynomials.lean` (492 lines) proves a sharp generic matrix-pencil lemma `HasNoSmallRelations.inv_scalar_on_blocks` (166--274): the constant term of a small-degree annihilating polynomial must contain every independent diagonal variable, and the coefficient of their squarefree product forces inverse blocks scalar. This is already a concise algebraic argument avoiding a general classification theorem.

## Cohomological scope

The sampled cohomology foundations are also intentionally weakened: `Cohomology/WoodsHole.lean` gives an annihilator implication, not a full holomorphic Lefschetz trace theorem; proper base change is for constant prime-field coefficients over absolutely integrally closed valuation rings; primitive comparison is on the chosen test category and is not first identified with a general etale-cohomology theory. Replacing them with general known theorems would relocate rather than remove formalization obligations.

## Scalar weights

The source coefficient representation is Sym^a (height-one columns) at the distinguished a-places, while theta lifts add about b columns of height k and subsequent heights. The divisibility correction depends on min(a/p^e,b), which yields the prime cutoff x=a/b. A scalar determinant twist factors full-height columns out of the differential polynomial and does not preserve that arithmetic signal. Thus replacing all coefficient representations by scalar or one rectangle is not an established specialization.
