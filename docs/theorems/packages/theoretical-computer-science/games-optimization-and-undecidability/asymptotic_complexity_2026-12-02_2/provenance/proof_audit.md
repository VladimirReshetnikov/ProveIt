# Proof audit

## New deductions checked

The tensor proof was reviewed through separate derivations of the local
metric determinant, both area constants, the forward and reverse Gaussian
localizations, the boundary-grid estimates, and the integer realizations.
The rank-weighted rigidity proof and cap-saturation argument were checked
separately. Dimension-cap workloads require unequal multiplicities; the
manuscript supplies a quantitative correction rather than treating unequal
singleton ranks as interchangeable.

The game proof was reviewed for the quantifiers in the structural promise,
the equivalence with universal predecessor layers, history-dependent
hitting-time estimates, optional switching at a target, the discounted span
bound, normalization of the contraction oracle, precision budgets, rational
LP output lengths, and the martingale interpretation of certificates.
The common-reference extension and irrational-value example were also
checked.

## Issue corrected during review

An early note about an effective sequence suggested that verifying a bound
at one cap value could supply a threshold for every larger cap. That does
not follow. The final manuscript keeps the valid iterated-limit argument
and, where effectiveness is discussed, requires fresh current-cap
certificates. No theorem depends on the discarded inference.

## Scope

These are cross-checks within the research session, not external refereeing
or formal proof-assistant verification. The upstream source claims are
accepted as premises at the user's request. Numerical searches are labelled
as diagnostics and are not used to establish universal bounds or optimality.
