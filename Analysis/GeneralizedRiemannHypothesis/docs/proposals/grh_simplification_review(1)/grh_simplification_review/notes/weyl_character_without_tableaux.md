# A characteristic-zero character route for the integral minor-span proposal

Status: mathematical derivation and source-dependency review, **not Lean checked**.
Source pin: `cb598e155abe988e665222b7865f30f2c10bebef`.

This note supports the investigated architecture proposal to replace a universal
tableau basis by an arbitrary integral basis of the span of products of flag
minors. It addresses the principal residual obligation: the character formula.

## 1. What the current source does

`Lib/DiscreteSeries/Character/WeylCharacterFormula.lean` imports
`Lib.GLn.SchurModule.SchurOrthogonality` and states explicitly in its literature
paragraph that its compact character formula is deduced from the Schur-module
diagonal character formula. Thus this later file **cannot** be cited to remove
the character component of `MinorBasis.lean` without a replacement proof.

Targeted searches of all `src/Lib` for compact Weyl integration, torus integrals,
and Weyl Jacobians did not identify an independent compact Weyl integration
theorem. This is a new formalization obligation, not an existing lemma.

## 2. A short character theorem

Let K = U(n), T its diagonal torus, and let V be an irreducible polynomial
representation. Assume its lexicographically largest weight is the dominant
integer vector lambda, with multiplicity one. Write

    rho = (n-1,n-2,...,0),
    A_mu(z) = det(z_i^(mu_j)),
    Delta(z) = A_rho(z) = product_(i<j)(z_i-z_j).

Then

    chi_V(z) Delta(z) = A_(lambda+rho)(z).

### Proof

1. Permutation matrices imply that chi_V is symmetric. Hence chi_V Delta is an
   alternating Laurent polynomial.
2. An alternating Laurent polynomial is a finite linear combination of
   alternants A_mu indexed by strictly decreasing exponent vectors mu. Indeed,
   its coefficients vanish on exponent vectors with a repeated coordinate, and
   the coefficients on every other permutation orbit differ by permutation
   sign. These alternants have disjoint monomial supports.
3. The largest lexicographic exponent of chi_V Delta is lambda+rho, with
   coefficient one. To obtain it, both factors must contribute their respective
   largest exponents; the highest weight occurs once.
4. Schur orthogonality gives integral_K |chi_V|^2 = 1, for normalized Haar
   measure. Compact Weyl integration gives

       integral_T |chi_V Delta|^2 = n!.

5. Distinct torus monomials are orthonormal, so each A_mu has squared norm n!,
   and distinct A_mu are orthogonal. Writing chi_V Delta = sum_mu c_mu A_mu
   therefore gives sum_mu |c_mu|^2 = 1. The coefficient
   c_(lambda+rho)=1 already accounts for the whole norm. All other coefficients
   vanish.

This proves the full character identity, including repeated diagonal values by
polynomial continuation; the quotient formula at distinct values follows by
division. The usual dimension formula follows from the existing limit at 1.

The argument uses neither a tableau enumeration nor a full highest-weight
classification theorem. It is essential that irreducibility and the highest
weight multiplicity have already been established independently.

## 3. Compact Weyl integration without a character formula

The necessary integration theorem is

    integral_K F(k) dk = (1/n!) integral_T F(t) |Delta(t)|^2 dt

for continuous class functions F and normalized Haar measures.

It has an independent geometric proof using the conjugation map

    Phi : (K/T) x T_reg -> K_reg,
          (gT,t) |-> g t g^(-1).

Here T_reg consists of tuples with distinct coordinates.

* Spectral diagonalization of a unitary matrix makes Phi surjective onto
  K_reg. The centralizer of a regular diagonal matrix is T. Permuting its n
  diagonal values accounts for exactly n! preimages.
* At (T,t), after translating the output tangent space by t^(-1), the
  differential on the off-diagonal skew-Hermitian plane indexed by i<j is
  Ad_(t^(-1))-1. Its real determinant is |t_i/t_j-1|^2 = |t_i-t_j|^2.
  The diagonal tangent directions map identically. Thus the Jacobian is
  product_(i<j)|t_i-t_j|^2 = |Delta(t)|^2.
* The Riemannian density for a bi-invariant metric is Haar; the quotient
  density is K-invariant. Therefore local change of variables gives the desired
  formula with a positive constant independent of F.
* The singular domain (K/T) x (T minus T_reg) has measure zero. Its smooth image
  also has measure zero: use finitely many compact coordinate charts, on which
  the map is Lipschitz, and equal real dimensions n^2. Spectral diagonalization
  says that this image contains every nonregular unitary matrix.
* No calculation of the volume of K/T is required. Taking F=1 and expanding
  Delta as an alternant gives integral_T |Delta|^2=n!, fixing the constant to
  1/n!.

The current flag-density proposal's homogeneous quotient measures and QR
infrastructure may help formalize this argument. That reuse must not be
misrepresented as an already implemented Weyl integration theorem. The new
application is the character proof above.

## 4. Irreducibility of the complex minor span

Let N_Z be the integral span of all products of flag minors of fixed column
multiplicities, and N_C=N_Z tensor C. The following points require care.

* The integral orbit of the highest vector need not equal N_Z. The proof must
  use N_Z itself, and only assert complex cyclicity. Repeated factors in the
  generic action introduce multinomial coefficients that are not units over Z.
* Complex cyclicity can be established from the Cauchy--Binet kernel. Write the
  kernel as sum_I p_I(x)p_I(y), with p_I the products of minors and positive
  multiplicities (or use ordered factor indices so that multiplicities are 1).
  In monomial coordinates this kernel has Gram matrix C C^transpose, where the
  columns of C are the integral coefficient vectors of p_I. Over R, its image
  equals the image of C, by positive definiteness on the row span. Hence the
  coefficient span of the generic translate of the highest product is N_C.
  Over the infinite field C the span of polynomial values equals the span of
  coefficients. This gives complex cyclicity.
* The weight lambda=(sum_(h>i) kappa_h)_i occurs once: each h-minor contributes
  a zero-one row-count vector dominated by (1,...,1,0,...,0), with h initial 1s;
  equality at the maximal weight forces every factor to use its initial h
  rows. Consequently that weight line is the highest product.
* Equip N_C with a U(n)-invariant inner product, either by compact averaging or
  as a quotient of the usual tensor product of exterior powers. Any commuting
  operator preserves the highest weight line and is scalar there. Cyclicity
  makes it scalar on all of N_C. An invariant proper subspace would have a
  nontrivial commuting orthogonal projector, which is impossible. Thus N_C is
  irreducible.

If a consumer needs equality with the entire space of right-Borel
semi-invariant polynomials (not merely the minor span), this too requires a
proof. Over C a brief route is complete reducibility plus the open Gauss cell:
any left-highest vector of right weight lambda is determined on B^- B^+ by
its value at the identity; the two diagonal actions force its left weight to
be lambda. Thus the whole semi-invariant space has at most one highest line.
Every nonzero finite-dimensional polynomial subrepresentation has a highest
vector (choose an extreme weight and use the triangular unipotent action).
The nonzero minor span then exhausts the semi-invariant space. This is a
characteristic-zero argument, and does not prove saturated base change over
arbitrary rings.

## 5. Formalization and scope caveats

The character proof itself is small, but the geometric integration lemma may
be larger than the universal basis theorem it replaces unless the existing
Haar/manifold/flag-density infrastructure can be reused efficiently. Therefore
this note is a rigorous candidate proof, **not a claimed measured code saving**.
The main report retains the existing characteristic-zero character
argument as a conservative implementation option if Weyl integration is not
already sufficiently supported.
