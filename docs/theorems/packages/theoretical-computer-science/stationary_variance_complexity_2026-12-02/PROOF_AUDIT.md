# Mathematical proof audit

This audit records checks performed while deriving the result, not an independent referee report.

| Item | Check and status |
|---|---|
| Dependency | Input (M): geometric border rank of square T_n at least n^(9/4), and square multiplication upper exponent 9/4. Both explicitly stated in family 379.6. No rectangular, ETH, or permanent claim is needed. |
| Scalar target | Kronecker inverse formulas use symmetric A and fixed u. Both targets are rational in the independent off-diagonal entries and regular on their stated stability domains. |
| Fixed diagonal | Power-of-four normalized Hadamard realizes the distinct clock eigenvalues while making the physical clock diagonal their mean. The first physical clock coordinate maps to a vector with all equal nonzero coordinates. The other blocks are scalar, and all perturbation directions are off-block. Padding handles general N. |
| Continuous kernel | Cubic closed walk must stay on one tensor factor; a 2+1 distribution has a single step from clock to nonclock and cannot return. Exactly two orientations and two tensor factors contribute, giving -4. Cauchy kernel positive definite by exponentials and Vandermonde. |
| Discrete kernel | The t^2 term E⊗E combined with a t term also has a 2+1 split and vanishes. All 3 steps on one factor contribute d_l^3. Cauchy kernel positive definite by geometric series, but the central weights may be negative; invertibility suffices. Mean-zero nonzero eigenvalues work at rho=0. |
| Mixed coefficient | All contributing cubic walks use one P, one Q, one R, so the t^3 coefficient equals the xyz coefficient with independent tags; no factorial. |
| Jet size | 27 products for multiplication; 19 for reciprocal plus 27 for division; then reverse differentiation at most threefold including the original forward computation; bilinearization at most twice. 46*3*2=276. Linear operations free. C^3 Taylor replacement has constant overhead at bounded arity. |
| Domain/branches | A rational circuit has a generic pole-free open set. A finite smooth tree has an open path by successive continuous sign tests. Border-rank variety pulls back via rational mixed derivative; polynomial vanishing on relative open set extends identically, so special base point need not belong to the path. This also handles positive off-diagonal promises. |
| Tensor identification | K invertible implies P -> P K and Q -> Q^T are invertible factor transformations, so trace(R^T P K Q^T) is isomorphic to matrix multiplication trilinear tensor. |
| All-input upper | Krylov sequence first dependency determines invariant span and minimal polynomial. Positive self-adjoint restriction has no opposite roots, so gcd(p(x),p(-x))=1. Quotient inverse (x+y)^(-1) via Bezout identity and recurrence gives O(r^2) companion solve. Fast Schur recursion tests PSD prefix rank and finds coefficients, including noncyclic cases. |
| Discrete upper | Cayley transform exact algebra, symmetric B positive definite for stable symmetric A, forcing rank one. Measurement remains u, not transformed forcing. |
| Approximation | Uniform spectral norm bound controls Neumann series tails. Complexity is an exact-real-arithmetic upper bound for truncated expressions; no rounding analysis and no approximation lower bound. |
| Validation | `verification.json` records 253 passing exact rational checks of both cubic identities, vanishing when a direction is removed, invertibility, Hadamard realization, companion solve, independent Kronecker solution, cyclic/noncyclic cases, and truncation bounds. Finite checks are not a proof of the asymptotic premise. |

## Remaining review questions

1. Have the specific collocated SISO H2 norm lower bounds appeared in recent unpublished work or another ProveIt package? Targeted screening found no exact match, but two nearby package README requests failed and the catalog was not read exhaustively.
2. Can an analogous sharp result hold for other scalar statistics, e.g. trace(X) with fixed rank-one forcing? The present argument does not claim this (indeed trace(X) is a resolvent quadratic form).
3. Can a meaningful lower bound be proved under finite precision? The clock kernel may be poorly conditioned; the proof uses exact algebraic identities and does not yield a practical precision threshold.
4. No proof assistant formalization was attempted. The conditional result should receive independent mathematical review before publication.
