# Proof and novelty notes

## Status

The manuscript proves the stated implications mathematically over every field.
It is not a Lean/Rocq formalization and has not undergone external peer review.
No premise asserting RH, GRH, or an exact matrix-multiplication exponent is used.
The supplied repository's recent claims are not treated as established facts.

## Main conclusions

1. A fully tagged direct sum of arbitrary hypergraph GHZ networks has an exact
   asymptotic subrank given by entropy plus a minimum cut, equivalently by a
   log-sum-exp minimum over the convex hull of cut-incidence vectors.
2. The coordinatewise minimal simultaneous hyperedge-price vectors of global
   spectral points are exactly the minimal points of the cut dominant. Every
   such point is attained by one global spectral point, over every field.
3. Every minimal vector has a laminar cut certificate of at most `2k-3` cuts.
4. The regularized logarithmic capacity can be approximated with a certified
   conditional-gradient algorithm using nonnegative hypergraph minimum cuts.
5. The first finite-copy activation is determined exactly by minimum-size
   connected spanning hyperedge families.
6. Competing optimal cuts yield a strict finite-catalyst endpoint. Complete
   uniform hypergraph libraries have capacity `binom(k,r) q^(r/k)` and, for
   `2 <= r < k`, catalytic subrank `ceil(capacity^s)-1` at every power `s`.

## External mathematical inputs and their exact roles

- **Vrana–Christandl, arXiv:1603.03964v2, Theorem 3:** an integer orthogonal
  representation in general position for the line graph of a hypergraph, in
  dimension `number_of_edges - minimum_cut`. This supplies a large integer
  label fiber and a Laurent-monomial degeneration. The source presents the
  extraction theorem over complex numbers; this manuscript explicitly proves
  its extension to every field rather than silently quoting a stronger theorem.
- **Naslund, arXiv:1701.04475v3, Lemma 11:** the partition rank of a diagonal is
  its diagonal dimension. This supplies the typewise upper bound and the
  finite-catalyst obstruction.
- **Strassen spectral duality**, as recalled by Christandl–Vrana–Zuiddam,
  STOC 2018, Section 1.2: a minimum global spectral evaluation equals
  asymptotic subrank when the exposing source has subrank at least two.
  The integer multiplicities are explicitly enlarged to ensure this condition.
- **Chen–Chitambar–Duan–Ji–Winter, arXiv:1003.3059, Theorem 10:** the
  telescoping power-to-catalyst construction. The construction is fully
  reproduced and credited. Its strict endpoint is proved separately here.
- Ordinary finite-dimensional convexity, rational polyhedra, the central limit
  theorem for finite-support random variables, and rational max-flow algorithms.

## The finite-field step

The proof does not require interpolation at many field elements or passage to
an extension field. If local polynomial maps send `T` to `z^a S + higher terms`,
the coefficient of `z^(an)` after taking `n` copies is a sum of only
`O(n^(k-1))` products of local coefficient maps applied to `T^n`. A global
diagonal tag implements the sum; `O(log n)` extra connected-network copies
supply that tag. The integer exponents in the orthogonal-representation
construction are never reduced modulo the characteristic. The leading
diagonal coefficients are all one. The proof fixes the alphabet dimension
before taking the copy-number limit, then lets the alphabet dimension grow.

## Main proof checks

- The upper bound is partition rank, not merely one fixed flattening rank.
  Different mode types may have different minimizing cuts.
- The lower bound fixes one rational type and only then sends its replication
  count to infinity. No unproved uniform convergence over growing networks is
  needed.
- A minimal point of the cut dominant has a strictly positive normal because
  every coordinate appears in an active inequality. The rational active face
  gives density of rational minimal points.
- The exposing sum has positive integer multiplicities and a strictly convex
  objective. Its optimizer is therefore forced coordinatewise, not merely
  recovered as an unspecified convex combination.
- The algorithm uses all nontrivial cuts. The hypergraph cut oracle is reduced
  explicitly to ordinary directed cuts with two auxiliary vertices per edge.
- The catalyst obstruction proves `B_n / capacity^n -> 0` using a centered,
  positive-variance difference of two active cut profiles. It does not assert
  an unjustified universal half-integer prefactor.
- No exact finite-power formula beyond first activation is asserted on general
  cyclic hypergraphs.

## Prior work and novelty limits

Inspected repository snapshot:
`f97b6ebdf6dc82fee04aee619f87c4768b6f09e0`.

The complete tree formula, tree spectral simplex, and symmetric-tree catalytic
endpoint are already in `tree_tensor_activation`. The terminal-wire capacity
and critical-face prefactors are already in `tensor_dimension_hierarchies` and
the tensor manuscript of `proveit_research_2026-12-01`. These are explicitly
credited, not claimed as new.

Vrana–Zuiddam, arXiv:2611.34664v1, Theorem 6.8 and Corollary 6.15, give recent
complex noncrossing spectral functionals. Laminar uncrossing shows that the
complex graph-case minimal-price attainment is an alternative consequence.
The same complex consequence for hyperedge shares follows by extending their
irreducibility verification with paired diagonal phases and simultaneous
permutations. The paper states this inference explicitly. Thus **the existence
of complex laminar-price realizations alone must not be presented as the new
breakthrough**. The present package's contribution is the full arbitrary-field
description, the independent coefficient-extraction proof, the general tagged
library formula and cut algorithm, and the concrete activation/catalytic laws.

The targeted source and literature audit did not locate this complete combined
package. That is a bounded audit, not a proof of historical priority or a claim
to have settled a previously recognized major open conjecture.

## Verification

`code/verify.py` uses only the Python standard library. It performs 341 checks:

- 11 graph/hypergraph activation families;
- 27 symmetric capacity instances with matching primal/dual values;
- exact rational exposing-normal certificates;
- 24 nonsymmetric conditional-gradient instances compared with an independent
  one-dimensional derivative/bisection solver;
- 20 whole sparse coefficient-extraction checks in characteristics 2, 3, 5, 7.

The code computes finite identities and numerical optimization checks. It does
not implement the unknown large local restriction maps or certify asymptotic
theorems by experiment.
