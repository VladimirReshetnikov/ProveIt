# Proof review record

The manuscript was checked through separate model derivations and two independent model reviews. These are mathematical consistency checks, not external peer review and not formal verification.

## Construction and cost review

Checked the following steps independently:

- literal endpoint blocks for every ordered color pair, with parity handling for internal edges;
- exact integer matchings and within-group tensor-factor permutations;
- source enumeration count and independence from target;
- conditional quantile coupling and the entropy chain rule;
- parallel reversal, stationary corners, and at most two paths per stage edge;
- the normalized grid width and improved reflection length lower bound;
- finite spectral inequality, including its direction and catalyst cancellation;
- the parameter choice t = ceil(log2 r), d >= 4t, q = (2r)^(4d);
- the 1/8 and 4 constants, assistance-cost inequality, and polynomial-arity specialization;
- the intrinsic N,r formula and its restriction to constructed party counts.

## Border and sharpness review

Checked that the polynomial-power argument uses fixed output dimension, works in positive characteristic, and does not use polarization or analytic continuity.

For the exact optimum, checked the coarse direct-sum embeddings, the missing-crossing count, the physical coordinate-displacement bound, the power-sum inequality with exponent W/(2s), and the half-grid-shift equality case. Confirmed that attainment applies to one specified orthant grouping, while the all-r-grouping corollary asserts optimal order for the certificate only.

For library size, checked full local flattening rank of the paired-color targets, invertibility of local maps from a selected component, recovery of edge multiplicities from cut ranks, and the exact number of balanced colorings compatible with one matching.

## Corrections applied before delivery

1. Restored a missing LaTeX backslash in the cut-multiplicity identity.
2. Made the phrase “after grouping” explicit in the equality-construction isomorphism statement.
3. Added the alphabet q = (2r)^(4d) and the source-construction reference to the polynomial-arity corollary, so it is unambiguous when read independently.
4. Made r >= 2 explicit in the component-counting theorem.

No unresolved substantive mathematical issue was identified in these reviews. The accepted Euclidean-price input itself was not independently proved or formally audited here. Global priority remains unverified.
