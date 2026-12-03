# Proof audit and limitations

The paper's proofs are mathematical arguments; the verification script is a finite algebraic regression test, not a substitute for them.

| Proof obligation | Resolution in paper |
|---|---|
| Input constraints exact, not merely tangent | Normalize perturbed frames by inverse square roots of their column Gram matrices. Projector paths are constructed from such frames. All paths are actual analytic curves on the promised manifolds. |
| No hidden expensive product in an input coefficient | In the frame gadget the two directions for one frame occupy orthogonal row spaces. Their Gram correction has only parameter squares. In the projector gadget the two directions for Q use disjoint coordinate blocks. All mixed input coefficients vanish in the squarefree jet ring. |
| Output derivative is a full matrix multiplication tensor | Frame identity: 2 f'(lambda) tr(A^T B C^T). Projector identity: 2 a b (b^2-a^2) f''(lambda) tr(X Y Z) via the symmetric triangle. Unequal mixing weights prevent cancellation. |
| Rational functions of moments, including cancellations | Extra d independent scalar angles give a full-rank Vandermonde Jacobian. A nonzero formal essential derivative gives a nonzero rational combination at some attainable base point. The triangle restriction removes every proper squarefree output coefficient. |
| Smooth gates rather than polynomial gates | At an actual execution point take Taylor jets of each bounded-arity C^3 gate. Constant number of ordinary multiplications per gate; reverse differentiation and bidegree extraction give tensor rank O(s). |
| Redundant coordinates and non-open ambient input | Use connected SO(N) × SO(N) actions, transitive separately on frames or projectors. Transport an entire admissible jet, preserving absence of mixed input terms. |
| Arbitrary nonempty relatively open domain and comparisons | There is a nonempty relatively open region with one execution branch. Border-rank polynomial equations then hold on a nonempty open subset of the connected group, so analytic continuation reaches the original witness. For rational functions clear the denominator before applying the identity theorem. |
| From complex border rank to numerical exponent | Self-contained symmetric-power spanning argument gives asymptotic rank ≤ geometric border rank. Apply the assumed finite-size rectangular formula; upper bounds use the real exponent. |
| Padding and boundary ranks | Frame active dimensions remain constant fractions of N,p,q; the case p=q=1 has a separate bilinear proof. Projector witness requires ranks and coranks proportional to N. Rational moment theorem reserves d angles and requires p≥d+2 in the frame model. |
| Fast exact upper bounds | Form cross Gram or use supplied projectors; fixed powers and rational expressions. Symmetric definite denominator matrices admit fast recursive inversion. Log-shift statistic uses one scalar log after determinant. |

## Explicit limitations

- No proof of the catalog's matrix multiplication exponent claims is supplied; they are assumptions for the numerical bounds.
- No claim about approximate computation, bit complexity, numerical stability of fast exact algorithms, uniform constants at the exponent endpoint, or exact commuting/finite domains.
- The arbitrary analytic lower bound has no corresponding general arithmetic upper bound unless the scalar function belongs to the specified computable class.
- No complete rank-adaptive law is established for dense projectors of sublinear rank or corank; the finite witness gives a bound but not necessarily the optimal one. The general rational moment statement for frames does not cover ranks below d+2.
- No Lean checking, peer review, or conclusive worldwide priority search.
