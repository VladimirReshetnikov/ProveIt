# Independent proof audit: planar fixed-mass determinant reduction

Date: 2026-12-02. Auditor: independent counting/frontier subagent.

## Verdict

The final fixed-unit-mass proposal is mathematically coherent. I found no
remaining gap in its lower-bound reduction after the changes below. The
strongest clean proof uses normalized reverse derivatives of a **single**
determinant oracle. It does not need a quotient of two determinant values,
an infinite boundary mass, literal evaluation of the circuit at a singular
specialization, or a general theorem that differentiation commutes with
arbitrary border circuits.

The claim that needs to be stated is a lower bound for real rational
arithmetic circuits that compute the determinant as a function of all
conductances on a nonempty open subset of the positive input box. It is not
a lower bound for arbitrary Boolean algorithms, approximate numerical
methods, or one individually fixed numerical matrix.

The paper should acknowledge the closely related June 2026 planar perfect
matching result of Curticapean and Wang. The new result is the uniformly
well-conditioned, fixed-unit-mass, positive Laplacian/Gaussian/rooted-forest
subclass, not the first planar problem with an omega/2 arithmetic exponent.

## 1. Graph and classical electrical input

Take b=4r+1, r>=1. One disk consists of r concentric b-cycles, their radial
edges between corresponding vertices in successive cycles, and b outer
pendant terminals. It has h=rb interior vertices, b terminals, and 2rb
edges. The largest degree is four, and each terminal has degree one.

Two copies are glued along all corresponding terminals, with reversed
orientation. This is planar: the copies lie in complementary disks of a
sphere. Equivalently, the result is a subgraph of the cylindrical grid
C_b x P_(2r+1), obtained by deleting the circular edges in its middle row.
Thus it is a simple connected planar graph with

    N=(2r+1)(4r+1)=8r^2+6r+1,
    E=4r(4r+1)=16r^2+4r,
    maximum degree four.

No degree-reduction gadget is needed. In particular there is no risk of
losing planarity or increasing N to order r^3 or r^4.

Primary electrical source:

- Edward B. Curtis and James A. Morrow, *Inverse Problems for Electrical
  Networks*, https://sites.math.washington.edu/~curtis/book.pdf . Section
  2.5, printed pp.20-21, gives this G_(4r+1) construction. Proposition 2.3
  states its criticality and well-connectedness. Section 4.6, Theorem 4.6
  and Corollary 4.7, printed pp.80-81, assert that the conductance-to-response
  differential is injective. Domain and target both have dimension
  b(b-1)/2=2rb, hence it is an isomorphism.
- Curtis, Ingerman, Morrow, “Circular planar graphs and resistor networks,”
  *Linear Algebra and its Applications* 283 (1998), 115-150,
  https://sites.math.washington.edu/~curtis/cim.pdf . Theorem 4, p.118,
  gives the response-map diffeomorphism for any critical circular planar
  graph, and Proposition 7.3, p.133, supplies standard well-connected
  critical graphs with b(b-1)/2 edges. This independently corroborates the
  differential input, although the book is more convenient for the bounded
  degree explicit graph.

Source typo: the book's printed node-count sentence for G_(4r+1) says
(r-1)(4r+1), whereas the immediately preceding definition has r+1 layers.
The correct total is (r+1)(4r+1), obtained directly from the definition.
The construction and edge count, not that typo, should control the paper.

## 2. Exact block formulas with fixed masses

Order a disk's terminals before its h interior vertices, and write its
Laplacian as

    L(c) = [ A(c)  C(c) ; C(c)^T  D(c) ].

At c0=1, D0 is positive definite: a vector of interior voltages with zero
boundary extension has strictly positive energy unless zero. Therefore
all the following functions are analytic in a neighborhood of c0:

    Lambda(c) = A(c)-C(c)D(c)^(-1)C(c)^T,
    P(c)      = -D(c)^(-1)C(c)^T.

The response map has values in symmetric matrices with zero row sums. Let
d=b-1 and let U be the b by d matrix with first d rows I_d and last row
(-1,...,-1). The map Y -> UYU^T identifies Sym_d with that response space.
Use the electrical differential theorem to define the unique rational
linear map ell:Sym_d -> R^E_disk satisfying

    D Lambda(c0)[ell(Y)] = UYU^T.

It is rational because D Lambda(c0) has rational entries and is invertible.
The lower-bound model allows these fixed coefficients and arbitrary affine
operations for free; no algorithm for evaluating this dense linear map is
being claimed to have low total arithmetic cost.

For any fixed eta>0 put Q(c)=I_N+eta L_double(c). For t nonzero assign

    c_plus(t,Y)  = [t^(-1)c0 + ell(Y)]/eta,
    c_minus(t,Y) = -t^(-1)c0/eta.

The input dependence on Y is affine, and its linear part does not depend
on t. This is useful for the regular-center argument later.

Define the massive disk response

    Lambda_epsilon(c)
       = A(c)-C(c)(D(c)+epsilon I_h)^(-1)C(c)^T.

Direct Schur complementation of the two interior blocks gives

    S_t(Y) = I_b + [Lambda_t(c0+t ell(Y))-Lambda_(-t)(c0)]/t.

This equality is exact. The two interior blocks are

    t^(-1)[D(c0+t ell(Y))+t I_h],
    -t^(-1)[D0-t I_h].

Since the derivative of Lambda_epsilon with respect to epsilon at zero
equals C D^(-2) C^T=P^TP, the Schur complement has the analytic limit

    S_0(Y)=B0+UYU^T,   B0=I_b+2 P0^T P0.

The sign of the second P0^TP0 is **positive**. The negative conductance in
the mirror copy cancels its large massless response, but its fixed mass
correction has the same sign. Dropping this correction would give an
incorrect center and an incorrect inverse limit.

All expressions have joint analytic extensions near t=0 and bounded Y:
both denominators D0 are invertible, and the numerator of the displayed
divided difference vanishes identically in Y at t=0. Hence convergence of
S_t and each of its fixed-order Y derivatives is justified, not merely
pointwise convergence.

## 3. Removing B0 and the divergent interior determinant

B0 is positive definite. Set

    G=U^T B0^(-1) U,
    Y=Z-G^(-1).

Then G is positive definite and rational, and the determinant lemma gives

    det(B0+UYU^T)=det(B0) det(G) det(Z).

On a neighborhood of Z=I_d this is nonzero. Equivalently,

    U^T(B0+UYU^T)^(-1)U = (G^(-1)+Y)^(-1)=Z^(-1).

The original determinant contains a divergent scalar interior factor:

    det Q_t(Y)
       = (-1)^h t^(-2h)
         det[D(c0+t ell(Y))+t I_h]
         det[D0-t I_h] det S_t(Y).

Do not attempt to take a finite limit of this determinant itself. Instead
take the normalized derivative in Z. Its interior contribution is t times
an analytic function of (t,Z), because the only Z dependence in the
interior factor is through c0+t ell(Y). That contribution and all its
fixed-order Z derivatives tend to zero. Therefore

    (partial_Z det Q_t)/(det Q_t)
       -> partial_Z det Z / det Z

with every fixed-order derivative on a sufficiently small neighborhood
of Z=I_d. In symmetric coordinates, the limit for an off-diagonal
coordinate Z_ij is 2(Z^(-1))_ij. No analytic logarithm need be defined:
all quantities are rational normalized derivatives. Writing log is only
shorthand for this rational expression.

## 4. Matrix multiplication in one mixed coefficient

Choose three disjoint coordinate sets A,B,C of size m with 3m<=d. For
instance m=floor(4r/3), or the simpler m=r, is valid. For arbitrary m by m
matrices X,Y, let E_X have AB block X, BA block X^T, and other blocks zero.
Let E_Y have BC block Y, CB block Y^T, and other blocks zero.

For Z=I_d+uE_X+vE_Y,

    [uv] (Z^(-1))_(A,C) = XY.

Indeed the uv term in the inverse series is E_X E_Y+E_Y E_X; only the
first product has a nonzero AC block. Taking the off-diagonal AC
coordinates of the normalized gradient therefore gives exactly 2XY in
the limit. There is no missing 1/2 factor: Z_ij is a symmetric coordinate
that changes entries (i,j) and (j,i) simultaneously.

## 5. Circuit cost, free affine operations and intermediate poles

Let a real rational circuit of nonlinear cost s compute f(c)=det Q(c) on a
nonempty real open subset of (1,2)^E. Nonlinear cost counts nonscalar
multiplications and divisions by nonconstant denominators. This implies
the rational-function identity f=det Q after clearing denominators.

Normalized reverse differentiation computes all (partial_e f)/f with
nonlinear cost <=3s+1: retain the forward computation, seed the final
adjoint with 1/f, and propagate two nonlinear updates per multiplication
or division. Constant-linear nodes remain free. Applying ell^T/eta and
selecting the AC coordinate derivatives is affine, so it costs zero in
this model.

At a regular center any vector-valued rational circuit of nonlinear cost
q has mixed-coefficient tensor rank at most 2q. Work modulo u^2=v^2=0;
each multiplication or division introduces at most two new products of
an X-linear and a Y-linear form. A single common list works for all
outputs, so no factor proportional to the number of AC entries occurs.

It is **not** legitimate to assume the given circuit is defined on the
signed affine family above. Its intermediate divisions could have poles
there even when the final determinant is nonzero. The repair is as
follows. For every sufficiently small positive t, the target function
f and its normalized gradient are analytic at the full conductance vector
p_t obtained from Z=I_d. The circuit's valid locus, intersected with
f!=0, is a dense Zariski-open set. Choose q_t in this locus sufficiently
close to p_t that all mixed coefficient tensors under the fixed affine
directions differ by at most t. This is possible by ordinary continuity
of the target derivatives. At q_t, the circuit gives a tensor of rank at
most 2(3s+1). These tensors converge to 2 MM_m. Hence

    border_rank_C(MM_m) <= 6s+2.

Combining this with the stipulated catalogued lower bound m^(9/4) gives

    s >= ceil((m^(9/4)-2)/6) = Omega(N^(9/8)).

This argument takes limits of explicitly bounded-rank tensors at regular
centers. It never assumes a general closure property for arbitrary
rational border circuits, and it never charges the dense linear lift as
free in an upper-bound algorithm.

The signed weights and large magnitudes are proof devices outside the
original promise. The nonempty open positive promise already supplies a
rational identity, which extends there. This does not claim that the
simulated signed matrices themselves are well-conditioned or positive.

## 6. Promise and matching upper bound

For actual promised inputs c_e in (1,2), weighted degree is less than
eight, because the maximum graph degree is four. The elementary Laplacian
bound L<=2(max weighted degree)I gives

    I <= Q(c) <= (1+16 eta) I.

Thus any prescribed fixed spectral neighborhood [1,1+delta] is obtained
by eta=delta/16. Every row has at most five nonzero entries. The number
of edge parameters is Theta(N), while the requested determinant is one
scalar. This is a genuine superlinear exact arithmetic lower bound beyond
input/output size under the catalogued premise.

The graph's cylindrical-grid description also supplies an explicit upper
bound. Remove one radial column to obtain a rectangle, then recursively
bisect rectangles in their longer dimension. Fronts have O(sqrt(n'))
vertices for a region of n' vertices, including inherited boundary
vertices. Schur complements preserve positive definiteness on promised
inputs, so no pivoting difficulty occurs. If dense multiplication takes
O(q^(9/4+theta)), front processing takes
O((n')^(9/8+theta/2)). The geometric sum over levels converges because
9/8+theta/2>1. Consequently the total is O_epsilon(N^(9/8+epsilon)).

The paper should give this front-size justification, or cite an applicable
fast nested-dissection theorem, rather than merely asserting that the
existence of small graph separators automatically bounds all fill fronts.

## 7. Independent finite check

`verify_planar_fixed_mass.py` performs exact rational computations for
r=1: b=5 terminals, 5 interior vertices per disk, 15 vertices and 20 edges
after doubling. It constructs the response differential, verifies rank
10 (the full possible rank), constructs ell, B0 and G, and checks the
fixed-mass affine specialization directly in the full 15 by 15 Q matrix.

The exact mixed normalized derivative corresponding to one scalar
matrix-multiplication product is approximately

    t=1/1000:   2.1160428574321513,
    t=1/10000:  2.0104719048553124,
    t=1/100000: 2.001036028502726.

The proven target is 2. The matching Schur-complement errors decrease
from about 5.88e-3 to 5.89e-5. Exact rational values and auxiliary data are
recorded in `planar_fixed_mass_checks.json`. These checks validate signs,
coordinate conventions and formulas on a finite instance; they are not
a proof of the asymptotic theorem.

## 8. Novelty boundary and closest prior result

Radu Curticapean and Jiaheng Wang, “Planar Perfect Matching Counting is as
Hard as Determinants,” arXiv:2606.03975 (2 June 2026),
https://borowiecki.dev/pdf/2606.03975, proves in Theorem 3 that det(X) is
the perfect-matching polynomial of a 3m by 5m weighted grid, with weights
in {-1,0,1,1-x_ij}. Their Theorem 1 derives the omega/2 arithmetic barrier
for planar perfect matching counting. This is a direct and important
predecessor and must be cited.

That result alone does not state the present positive Laplacian, fixed
unit-mass, uniform spectral conditioning theorem. Its Kasteleyn matrix
need not be positive definite or a graph Laplacian plus I. The distinction
is mathematically substantive; the mirror electrical construction is
what preserves the restrictive function family while producing the dense
inverse jet. A targeted search did not find this exact transfer, but an
absolute priority claim would exceed the evidence.

The existing repository package `sparse_gaussian_9_8` already contains the
same exponent for a nonplanar bounded-degree graph family and the same
normalized-differentiation / mixed-tensor / regular-center lemmas. Those
lemmas should be credited as reused. The new contribution is the planar
construction and its analytic affine transfer, with fixed masses and the
matching planar upper bound.

## 9. Approximation companion: verified

Let actual conductances lie in (1,2), eta>0 be fixed, and set

    a=1+8 eta,
    R=I-Q/a,
    rho=1-1/a.

The diagonal entry of R at v is eta(8-d_c(v))/a>=0, and an edge entry is
eta c_e/a>0. Thus R is entrywise nonnegative and symmetric. Every row sums
to rho, because Q has row sum one. Consequently ||R||_2<=rho<1. The
truncated covariance

    C_K=(1/a) sum_(k=0)^K R^k

satisfies ||Q^(-1)-C_K||_2<=rho^(K+1), since a(1-rho)=1. Therefore every
requested entry has absolute error at most rho^(K+1). For any original
edge uv, the quadratic edge-difference variance satisfies the sharper
bound

    |(e_u-e_v)^T(Q^(-1)-C_K)(e_u-e_v)| <= 2 rho^(K+1).

This bound applies to the edge variance reconstructed from the same
truncated entries; a separate vector solve is not necessary. The weaker
entrywise triangle bound would give 4 rho^(K+1), but is avoidable. If K is
odd, the Neumann remainder is positive semidefinite, so every such
quadratic form is also a lower approximation. Positivity is optional for
the error theorem.

For the normalized log determinant, define

    F=(1/N) log det Q,
    F_K=log a - sum_(k=1)^K tr(R^k)/(N k).

The spectral series for log(I-R) converges absolutely and gives

    |F-F_K| <= a rho^(K+1)/(K+1).

In fact 0<=F_K-F, because every R^k has nonnegative diagonal. Thus one
gets an explicit certified interval for F. This is additive accuracy for
normalized log determinant, not relative accuracy for det Q.

At each vertex the radius-K graph ball has at most (2K+1)^2 vertices:
use integer row coordinate in [-r,r] and angular coordinate modulo b.
Wraparound can only decrease the number of distinct angular coordinates.
For each source v, compute R^k e_v successively in a local rectangular
window containing the radius-K ball. That window has O(K^2) entries and
each has at most five contributing entries per multiply, including the
diagonal. K multiplies cost O(K^3). Explicit local arrays avoid any hidden
balanced-dictionary logarithm and have deterministic indexing in the
arithmetic/RAM model. Powers through K are unaffected by truncating the
window because no walk of length <=K from v leaves the window. Keep the
original diagonal coefficients; do not replace them by the diagonal of a
new induced-subgraph Laplacian.

Accumulating diagonal entries produces every trace R^k, and accumulating
the at most four adjacent entries gives all original-edge covariances.
Running over all N sources costs O(NK^3) arithmetic operations and
O(min(N,K^2)) temporary scalar storage in addition to O(N) input/output.
K=O_eta(1+log(1/epsilon)) suffices simultaneously for all bounds, giving

    O_eta(N (1+log(1/epsilon))^3)

deterministic arithmetic work. For fixed accuracy this is linear in N and
matches the scale of the input and local covariance output.

If an approximate rational output for F is required, one must not silently
allow an exact log gate. For rational fixed eta, the fixed number log a can
be approximated independently by

    log a = 2 sum_(j>=0) z^(2j+1)/(2j+1),
    z=(a-1)/(a+1) in (0,1).

After M terms its absolute tail is at most
2 z^(2M+3)/((2M+3)(1-z^2)). Taking M=O_eta(1+log(1/epsilon)) supplies a
rational approximation using ordinary arithmetic and does not change the
stated total complexity. If arbitrary real constants are allowed, log a
is simply a fixed constant of the algorithm.
