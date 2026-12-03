# Proof audit

| Obligation | Resolution |
| --- | --- |
| Grounded response surjectivity | Imported classical response differential for the specified disk; grounding identifies symmetric zero-row-sum matrices with arbitrary symmetric matrices of order 4r. |
| Signed specialization outside positive promise | All circuits equal the rational target on an open set, hence as a rational-function identity. Signed inputs are proof degenerations only. |
| Cancellation order | Two interior blocks remain invertible; grounding removes the common all-one null vector. Their response sum is tY+O(t^2); cofactor vanishes to order d=4r with coefficient C det Y. |
| Marginal derivative convergence | Introduce a t z perturbation in a single conductance before taking the leading coefficient. Quotients are analytic near Y=I after cancellation; t p_e and t R_e both converge to trace(Y^{-1}J_e). |
| Connected minor with deleted vertices | Extend branch sets to cover every vertex of connected G; contract the union of their spanning trees. Exactly the terms containing every forest edge contribute the leading coefficient. |
| Rational denominators after restriction | Generic constant translations in the original input coordinates avoid all finitely many intermediate poles. At fixed t,u the target is analytic near the required base (for marginals choose the nonzero-determinant neighborhood). Take translation, contraction, and cancellation limits in that order. |
| Free linear lift | Lower bound grants arbitrary affine operations free. No efficient evaluation of this dense map is assumed. |
| Scalar-to-product overhead | Unnormalized reverse gradient costs <=3s nonlinear gates. Its mixed quadratic jet costs <=2 per gate in rank. The cubic coefficient in det of the symmetric three-block matrix is 2 tr(AB C^T). |
| Vector-to-product overhead | Apply free t*ell^T to retained marginals or resistances; the mixed jet of the limiting dense normalized gradient is 2AB. No reverse sweep or coordinatewise division needed. |
| Explicit grid minor | Integer concentric square perimeters and disjoint radial spokes, with the central ring deleted, give a subdivision in a grid of side 6r+3. |
| Matching upper | Positive grounded Laplacian is SPD. Invoke standard bounded-degree planar nested dissection; reverse differentiation gives the vector with constant-factor total arithmetic overhead. |

The complex border rank argument uses closedness under limits of real tensors; this is valid because the complex algebraic border-rank variety is Euclidean closed. The numerical lower bound relies on the stipulated web result, not on finite tests. The tests cover r=1,2 and grid paths r=1,...,8, plus small algebraic identities. They do not verify the response theorem for all r, the upper-bound algorithm, or actual asymptotic ranks. No claim is made about one single edge marginal, unweighted graphs, bit complexity, approximate inference, or formal proof-assistant certification.
