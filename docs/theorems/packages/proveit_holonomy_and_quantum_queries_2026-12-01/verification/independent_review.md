# Independent mathematical review

Reviewed manuscript: `quantum_permutation_queries.tex`, 1 December 2026.

This is an internal AI-assisted mathematical review using an independent derivation and a second exact computation method. It is not external peer review.

## Scope and outcome

An independent derivation checked the mathematical arguments for the finite-ancilla discrimination frontier, the unrestricted adaptive upper bound, the regular-representation inclusion, the two/three/four-query resource tradeoff, the exceptional degrees four and nine, and the staircase hook asymptotic. No mathematical correction was identified in these arguments. This was a mathematical review and finite exact computation, not a formal proof-assistant verification or a certification of literature priority.

The two universal tensor-square inputs are accepted as stipulated by the research brief. This review does not reprove or independently audit those upstream inputs.

## Discrimination and resource arguments

The orbit-span dimension bound retains each isotypic component's Schmidt support and gives the stated bounded-ancilla upper bound. The proposed input has a maximally mixed group twirl on that support, so the covariant POVM attains the bound uniformly over the group. Mixed inputs cannot improve the average optimum because success is linear in the input for any fixed measurement.

For ordinary causal calls to the given oracle, with operations independent of the unknown group element between calls, each final-state amplitude lies in the coefficient span of the relevant tensor power. Its dimension is the sum of squared dimensions of the appearing irreducibles. This proves the adaptive upper bound; the parallel construction attains it. The manuscript's exclusions of a coherently controlled bypass, postselected conditional success, and a bounded-ancilla adaptive frontier are material to its stated scope. The oracle is the full chosen irreducible representation, not the usual index-permutation oracle.

The full-support-square lemma follows from tensor-Hom adjunction and the maximal irreducible dimension bound. It does not require self-duality. The three-query ancillary estimate uses the same comparison with the chosen irreducible dimension in place of the maximum. The lower bound at two queries is the dimension of the entire queried output space times the unqueried ancillary dimension.

## Independent exceptional-degree certificates

`code/verify_exceptional_characters.py` implements the Frobenius coefficient formula: it multiplies the cycle power sums and extracts the coefficient of the highest-weight monomial after expanding the Vandermonde determinant. This is independent of the primary verifier's Murnaghan--Nakayama recurrence.

The independent computation confirms all entries and complete nonzero supports of both degree-nine tables. It obtains dimensions 70, 42 and 216, weighted row inner products equal to the identity matrix times 9!, the zero character numerator for the missing rectangle in the hook square, and the nonidentity absolute cubic sum 833760. The machine-readable result is `verification/independent_character_checks.json`.

The degree-four identity follows directly from the standard character `number of fixed points minus one`: its cube minus itself is 24 at the identity and zero elsewhere. The degree-nine exclusion of all irreducible squares also uses the exact list of self-conjugate partitions and the removable-corner identity, as stated in the manuscript.

## Barnes asymptotic algebra

Independently expanding the exact hook product gives

\[
H_m=2^n\frac{G(m+3/2)}{G(3/2)\pi^{m/2}},\qquad
p_m=\frac{\Gamma(n+1)G(3/2)^2\pi^m}{4^nG(m+3/2)^2}.
\]

Writing `s=m+1/2` and `n=(s^2-1/4)/2`, the independent substitution of the positive-real Stirling and Barnes expansions gives

\[
\log p_m=-(\log8-2)n-s\log2+\frac{11}{12}\log s
 +\frac14+2\log G(3/2)-2\zeta'(-1)+O(s^{-2}).
\]

Thus the manuscript's constant and subexponential factor agree. As an additional algebra check, retaining the first omitted terms gives coefficient `21/320` for `s^{-2}` in this logarithmic expansion. The manuscript only needs, and only asserts, the weaker `O(s^{-2})` remainder. No numerical fit was used to determine the constant.

## Limits of this review

The exact finite computations do not establish the accepted universal-square theorems at arbitrary degrees. The asymptotic review checks their stated algebraic consequence using the cited classical expansions. Neither this review nor the verification scripts establishes a polynomial-time implementation of the representation oracle, state preparation, or optimal measurement; the manuscript explicitly makes no such claim.
