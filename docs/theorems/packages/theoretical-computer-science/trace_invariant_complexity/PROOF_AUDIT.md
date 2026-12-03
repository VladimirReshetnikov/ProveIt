# Proof audit (author self-check)

| Issue | Resolution |
|---|---|
| Trace identities at fixed N | Stable independence means each fixed nonzero polynomial survives for N at least its weighted degree; it is not asserted that the whole field of trace variables embeds at one fixed N. |
| Repeated trace factors | Distinct components and squarefree edge variables isolate a unique monomial; factorial and traversal multiplicities are nonzero in characteristic zero. |
| Symmetric matrices | Reversal is identified; reverse traversals give the transpose trace. Two-vertex cycles use two distinct abstract parallel edges, even when they have the same color. |
| Zero diagonal | No length-one trace generators. Every other scalar or block cycle has zero diagonal in the ambient independent coordinates. |
| Rational target | Choose constant-sized background with both the denominator and selected partial derivative nonzero. All proper nonempty squarefree trace increments vanish; in the quotient jet algebra the sole full increment squares to zero. |
| Circuit singularities | Never evaluate the assumed circuit at the special block base. At regular points the jet rank is O(S); relative Zariski closedness of the geometric border-rank locus transfers the inequality to the special base. |
| Smooth comparison model | A fixed path exists on a nonempty open subset by strict-sign continuity or identically equal comparison. C^d finite Taylor rules suffice. Only the rational target's jet is extended, not the algorithm or its primitives. |
| Tensor rank vs border rank | Reverse differentiation and bidegree extraction show exact rank O(S) at each regular point; only the specialized tensor's border rank is needed. The premise is the finite-size geometric border-rank lower bound. |
| Dimension and padding | The background size and word length are constants. n=floor((N-c)/d) gives n=Theta(N) for every sufficiently large N. Zero padding preserves nonempty traces. |
| Lower tiers | Scalar edge/loop tests certify dependence; permutation conjugation propagates it to quadratically/linearly many independent input coordinates. Bounded fan-in gives the lower bounds. |
| Shrinking correlation boxes | For each dimension the open box is nonempty, within the positive-definite domain, and Zariski dense. The lower-bound constant does not depend on its radius. |
| Upper bounds | Fixed number of trace products followed by a fixed rational readout; matrix products can be evaluated by division-free circuits of the same exponent. The final scalar denominator must be nonzero. |

This is an author-side mathematical audit, not external peer review. The tests validate finite coefficient identities, not the Zariski closure theorem, the upstream lower bound or the asymptotic performance. Positive characteristic, growing word length, bit complexity and approximation are intentionally outside the claimed classification.
