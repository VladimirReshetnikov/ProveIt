# Formalization roadmap

**Status: a dependency outline, not a Lean proof.** No Lean source in this
package has been compiled, no arithmetic input has been checked in Lean,
and the Python census checks are not formal verification. Module names
below are proposed names, not claims that existing Mathlib declarations
implement these results.

The cleanest formalization separates finite binary geometry, finite
probability, analytic limits, and the imported arithmetic interface.
The finite geometry can be proved independently of every arithmetic
premise.

## 1. Finite binary geometry

A proposed BinaryQuadratic module would define:

- V_n as an n-dimensional vector space over the two-element field.
- A quadratic Boolean function q with q(0)=0.
- Its alternating polarization B_q(u,v)=q(u+v)+q(u)+q(v).
- The integer Walsh sum S(q,U), summing +1 or -1 over a subspace U.
- The hyperbolic form q_m(x,y)=sum_i x_i y_i.
- The radical of B_q restricted to U and the orthogonal complement U_perp.

First prove character orthogonality, nondegeneracy of the hyperbolic
polarization, even rank of an alternating form, and symplectic
decomposition. Then prove:

1. A nontrivial linear restriction of q to the polar radical forces the
   Walsh sum to vanish, by pairing each point with its translate.
2. A zero restriction to the radical lets q descend to a nondegenerate
   quotient; the Gauss sum has magnitude 2^((k+d)/2).
3. Hyperbolic Fourier self-duality gives the exact complementary-subspace
   identity for normalized sums.

Integer sums should be used until the final normalization. This avoids
unnecessary real-exponent reasoning in the counting layer.

## 2. Exact finite counts

A proposed GrassmannCensus module would establish the Gaussian binomial
count of subspaces and the orders of general linear and symplectic groups
by counting ordered bases. Orbit counting then yields:

- counts of alternating forms with each radical dimension;
- counts of isotropic subspaces of a symplectic space;
- counts of nondegenerate subspaces of the associated quotient;
- counts of totally singular subspaces of a hyperbolic quadratic space;
- counts of plus- and minus-type quadratic refinements.

Combine these bijections to obtain the exact all-subspaces census in the
paper. Prove integrality through the counted finite sets, rather than
treating the rational product formulas as primitive definitions.

Endpoint goals should be included explicitly: ambient dimension zero;
subspace dimension zero or full; zero radical; and zero-dimensional
nondegenerate factors. These are precisely the cases where a negative
quadratic sign has count zero.

A separate GraphEnsemble module should prove the bijection between
matrices and graph subspaces, and show that the coefficient map
M -> [t -> t^T M t] is surjective with all fibers of the same size.
This establishes the exact uniform-quadratic model on the transverse
subfield family.

## 3. Probability and quantitative approximation

Use uniform probability on the relevant finite sets. Define total
variation explicitly as one half the finite sum of absolute probability
differences.

For the quantitative all-subspaces theorem, the dependency chain is:

1. Represent an independent random linear map by a stacked pair of
   binary matrices X,Y.
2. Pair quadratic coefficient vectors with symmetric test matrices C.
3. Compute each Fourier coefficient as 2^(-m rank C).
4. Apply finite Fourier Parseval to identify chi-square divergence.
5. Bound the number of rank-r symmetric matrices by choosing their
   radicals and then forms on the quotient.
6. Sum the resulting geometric bound, apply Cauchy–Schwarz to obtain
   total variation, and bound the cost of conditioning the stacked
   matrix to be injective.
7. Prove that the image of a uniform injective map is a uniform
   subspace.

The probability model must distinguish a uniform graph subspace from a
uniform subspace of the entire Grassmannian. These are different finite
sets; the approximation theorem connects their induced rank laws.

## 4. Limits and all moments

A proposed ParityLimits module would define the convergent infinite
products and the two discrete probability measures explicitly.

The exact census proves pointwise convergence of atom masses. Uniform
radical tails supply tightness and, separately, uniform integrability of
every fixed power of the normalized Walsh sum. **Total variation alone
does not establish convergence of the unbounded moments.**

The remaining analytic lemmas are elementary:

- convergence and positive lower bounds for the infinite products;
- convergence of the Gaussian-in-the-radical-dimension majorant;
- dominated convergence for the atom sums;
- the finite or infinite q-binomial identity used to evaluate moments.

Prove that the two parity measures have all the same integer moments,
but different masses at a singleton. This supplies a direct witness to
moment indeterminacy without invoking a converse to Carleman's
criterion. The no-weak-limit statement follows by comparing the two
subsequences, after proving they converge to different probability
measures.

## 5. Fixed-curve concentration

A proposed QuotientConcentration module takes an arbitrary surjection
pi:V -> H and an arbitrary Boolean function h on H. It should contain
no elliptic curves.

Count subspaces whose image is all of H by:

1. Choosing the intersection W with ker pi.
2. Identifying the quotient complement with the graph of a map
   H -> (ker pi)/W.
3. Cancelling Gaussian binomial factors to obtain the exact product.

A separate union bound over nonzero functionals on H proves the stated
exceptional-probability estimate. Equal fiber cardinalities give exact
proportionality of the sums.

The exact count is for surjectivity; rank proportionality is only
guaranteed on that event. Formalizing this distinction prevents an
incorrect equality of probabilities.

## 6. Arithmetic interface

The arithmetic conclusions can initially be stated with explicit
hypotheses supplied as parameters:

- A realization hypothesis for the accepted patterns, including all
  character constituents and full BSD in every intermediate field.
- A bijection between intermediate fields of degree 2^k and
  k-dimensional character subspaces.
- The rank-sum identity for those fields.
- The fixed-curve factorization through local squareclasses with
  dimension at most 3+2 times the number of odd bad primes.

With these hypotheses, the arithmetic theorems are short deductions
from the finite geometry and probability modules.

The imported hypotheses should remain visibly marked. Replacing them
by opaque axioms and then reporting the entire result as independently
formalized would misstate the scope. A future unconditional arithmetic
formalization would need to supply the complete Goldfeld/BSD and
rank-pattern realization developments, along with number-field and
elliptic-curve infrastructure.

## 7. What the included computations verify

The Python program independently enumerates small subspaces by reduced
row-echelon bases and evaluates their Walsh sums directly. It compares
those histograms with the product-form census, and independently
enumerates small quadratic coefficient spaces.

These checks catch finite-formula errors, including signs and endpoints.
They do not construct the elliptic curves or number fields, certify any
elliptic-curve rank, prove the arithmetic premises, or replace the
general mathematical proof.

