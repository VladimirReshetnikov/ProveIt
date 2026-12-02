# Formalization outline — not a formal proof

No proof assistant was run. No kernel-checked theorem is supplied.
The manuscript and mathematical review notes constitute the proof
deliverable. The following is a modular plan for a future formalization.

## Priority 1: the critical boundary without slicing

1. Define a summable nonnegative mass sequence and its finite-alphabet
   digit-sum compact set. Prove compactness, constant-digit membership,
   the half-l1 Hausdorff bound, and the first-stick recursion.
2. Construct the independent beta stick environments and their logarithmic
   exponential residual times. Prove the Poisson counting representation
   and measurable stopping-prefix covers.
3. Prove the finite compound-Poisson exponential martingale, bounded
   optional stopping, the first-passage transform, and the running-maximum
   Laplace identity. Derive the inverse-function square-root bound.
4. Formalize the product Hausdorff-null cover using negative centered
   excursions. This needs arbitrary small covers, not a lower-dimension
   contradiction.
5. Prove the restricted first-stick map is Lipschitz and its images of
   Hausdorff-null sets are Lebesgue-null. Set up the product probability
   disintegration so the first fractions remain independent.
6. Exhaust the complement of the finite alphabet by countably many compact
   sets. Deduce the exact intersection identity at and below criticality.

The full-environment conditioning and measurability of random compact
images are likely the most substantial infrastructure work in this part.

## Priority 2: quantitative and finite consequences

Formalize the conditional finite-cover estimate uniformly over rational
scales, the subsequent infimum, and the critical/subcritical probability
bounds. Then formalize the finite paintbox recursion by induction, the
l1 coupling estimate, and the exact Ewens expectation identities.

The exact-arithmetic Python checks can serve as test cases for these
interfaces, but are not proof certificates.

## Priority 3: dimension, gauges, and arithmetic

The positive-dimensional result requires a formal library of Frostman
measures, energy criteria, and generic projection/slicing theorems.
The larger-gauge statement additionally needs the iid LIL and
Hausdorff measures for general gauges.

Positive measure requires the localized small-ball bound and weak L2
compactness, followed by the measurable regenerative tail argument.

For the arithmetic corollary, the prime-predecessor partition theorem
would be an explicitly named assumption unless its source is separately
formalized. All subsequent maps, the finite-coordinate-to-l1 upgrade,
and the Portmanteau packing deduction should then be formalized.

## Expected statement audit

Before any formalization is called complete, check that it proves the
same quantifiers as the manuscript: fixed finite k, arbitrary allowed
alphabets, all stated one-sided neighborhoods, mixed parameters,
the exact equality case, and the stated order of arithmetic limits.
Do not replace any theorem by a finite-prefix simulation.
