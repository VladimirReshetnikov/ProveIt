# Proof audit and scope

| Critical step | Justification / check |
|---|---|
| Dense positive correlation promise | Orthogonal edge map minus common-ones projection has norm 1; scalar offset exceeds edge amplitude; cycle norm at most 2; exact row sum and spectral norm bound. |
| All proper block spectra fixed | Every proper induced cycle subgraph is a forest of paths; block gauges recursively eliminate edges while fixing ones. No claim about submatrices splitting a block. |
| Holonomy formula | Separate common-ones sector; diagonalize the orthogonal product over C; in each scalar cycle determinant only disjoint edge transpositions and the two full oriented cycles survive. Includes k=3. |
| No cancellation in any high coefficient | At the identity connection, H+H^T−2I has no linear term; the cubic determinant jet is `2 c L D^(q−1) tr(XYZ)`. Both L and D have strictly negative real roots, so every coefficient of the product is strictly positive. |
| Full tensor extraction | Three skew matrices supported on different pairs of internal subspaces yield `tr(XYZ)=tr(B1 B2 B3)`. Contrasts have zero sum. All input mixed jets vanish because the three parameters affect distinct edges. |
| Higher moments | Closed-walk expansion; nonzero winding begins at k; weights positive, and the coefficient of Δ in H^w+H^(−w) is w². |
| Smooth-model rank bound | 8-coordinate square-free jet simulation with finite arity constant; reverse differentiation and bilinear extraction give ordinary rank ≤ 6K_b g. No costly matrix product in the preprocessing of this reduction. |
| Arbitrary relative open domain | A finite comparison tree has a path valid on a nonempty open part of the manifold. Border-rank constraints are polynomial equations; analytic continuation along connected SO(q)^k forces those equations at the identity connection. |
| Matching upper | Classical deterministic Keller–Gehrig characteristic-polynomial tree, repeated squaring for traces, accepted matrix multiplication upper exponent. |

The exact finite checks validate selected instances, not the general proof. The lower bound assumes smooth bounded-arity scalar gates, exact correctness and finite branching; it is not a lower bound in a model permitting arbitrary discontinuous multi-input oracles. For fixed k the ambient dimension and block size are proportional. If k grows, only the finite bound in block size is claimed. Public constants may be tiny; this is an exact arithmetic, not finite-precision, argument. Novelty is not certified by exhaustive literature search.
