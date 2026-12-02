# Gauge, measure, and unequal-alphabet proof review

Review date: December 1, 2026.

## Nature and scope

This is a human-readable mathematical review performed by an AI research
agent. It checks the reasoning, hypotheses, conditioning, limiting
arguments, and stated scope of the three sections below. It is not a
Lean, Rocq, or other proof-assistant verification, and it is not an
independent human referee report. No additional computational testing
was performed for this review.

The gauge and positive-measure sections were reviewed separately from
their writing. The unequal-alphabet section was written and checked by
the same reviewing agent; its principal finite-core formula had also
been independently derived by the coordinating agent.

## Reviewed source versions

Paths are relative to the archive's top-level directory. SHA-256 hashes
identify the exact section sources covered by this record.

| Source | SHA-256 |
| --- | --- |
| `sections/gauges.tex` | `a1fc196dac0b3bacc0923b68ed53535daad9b4762ce44d1617c291dd38a18f39` |
| `sections/heterogeneous.tex` | `eb6be27533df0718652667dce5668cffe29a0100fe2bd3e1fa4c87b6f7ef0b13` |
| `sections/positive_measure.tex` | `b5627a285cd29b65ac2a30480a3c1cf7e8eee8b673494444e7a0229b4e2d2e8d` |

The review also used the manuscript's previously reviewed product-cover,
first-passage, first-stick transversality, and single-set dimension
arguments. Classical probability and measure-theoretic results are used
as identified in the manuscript; this review does not reprove those
external theorems.

## Larger Hausdorff gauges

**Conclusion: the proof is sound under its stated hypotheses.**

- At scale `r = exp(-t)`, the triple-logarithmic gauge factor becomes
  `exp(c sqrt(t log log t))`, as required by the integer-time law of the
  iterated logarithm.
- The centered increments of the pooled rate-Theta Poisson process
  are independent and identically distributed with finite variance
  Theta. The negative LIL constant is consequently
  `-a sqrt(2 Theta)`, matching the displayed threshold.
- The conditional expected number of flagged product cubes is
  bounded by their number times a constant times `r^(k-1)`. Projection
  onto the first coordinate gives actual covers of the exact common
  set, so multiplying by the gauge produces the claimed covering cost.
- The selected sequence of logarithmic scales is measurable with
  respect to the full conditioned environments. The argument therefore
  does not presume independence of the first-stick parameters at an
  improperly selected random scale.
- Hausdorff measure is at most the lower limit of the costs of any
  such covers whose diameters tend to zero. Conditional Fatou's lemma
  has the correct direction and gives zero expected measure.
- Countable exhaustion away from the finite alphabet and comparison
  along a countable increasing sequence of gauge constants justify
  the simultaneous assertion.

The restriction `D > 0` ensures these are valid dimension functions
tending to zero. The manuscript correctly makes no converse claim at
the boundary constant and no claim of an exact Hausdorff gauge.

## Unequal alphabets

**Conclusion: the finite-core formula and quantitative bound are sound.**

- The weighted cover count uses jump sizes `log |A_i|` and independent
  Poisson rates `theta_i`. At the critical boundary its logarithmic
  cost is centered; below the boundary the strong-law drift is negative.
  The compound-Poisson passage lemma applies with the stated variance.
- First-stick transversality away from the union of all alphabets
  excludes every common point outside that finite union almost surely.
- For an active factor, a fixed point outside its alphabet has zero
  membership probability. Its normalized tail has zero Lebesgue
  measure, and the possible first fractions form finitely many
  Lipschitz images of null sets with denominators bounded away from
  zero.
- Applying that fixed-point argument to the finite candidate set
  leaves exactly the intersection of the active alphabets. Constant
  digit sequences provide the converse inclusion, subject precisely
  to membership in the saturated factors.
- The quantitative critical estimate is appropriately restricted
  away from the union of all alphabets, not merely away from the
  smaller active common core.

The formula preserves any remaining randomness from saturated factors;
it does not incorrectly replace their membership conditions by their
alphabets.

## Positive Lebesgue measure

**Conclusion: the square-integrable-density proof and the local
positive-intersection argument are sound.**

- The small-ball estimate is uniform over nonzero digit differences
  and normalized tail differences. A positive minimum digit spacing
  keeps potential zeros away from the singular endpoint of the beta
  density.
- Before averaging over the next stick, the global event controlling
  all residual masses is replaced by a larger prefix-measurable event.
  This preserves independence of the next fraction and avoids an
  invalid conditioning shortcut.
- The geometric series converges because the chosen residual-mass
  exponent is strictly smaller than the digit entropy. It yields a
  uniform localized expectation bound on the squared L2 norms of
  mollifications.
- Fatou's lemma supplies a subsequence with bounded L2 norms for
  almost every environment in each localization event. Weak L2
  compactness and convergence of the mollified measures identify an
  L2 density of the original measure. Cauchy--Schwarz then gives
  positive Lebesgue measure of its support.
- Independent affine images of fixed positive-measure compact sets
  have positive-measure intersection with positive probability:
  integrating shifts, scales, and a central interval of common values
  gives a strictly positive expected overlap.
- Regeneration and the tail zero--one law promote this positive
  probability to positive measure in every permitted one-sided
  neighborhood of each alphabet digit. Reflection uses the reflected
  alphabet and does not assume symmetry of the original alphabet.

The reverse implication follows from the single-set dimension bound
below its entropy threshold and the Poisson covering nullity at the
individual threshold. The single-set mechanism and critical-null
phenomenon have prior precedent; this review makes no novelty claim for
those ingredients.

## Overall assessment

No substantive mathematical correction was identified in the three
reviewed source versions. The conclusions retain their stated scope:
larger-gauge nullity is an upper-size result, the critical avoidance
estimate has no proved matching lower bound, and the unequal-alphabet
intersection can retain saturated-factor randomness. This record
supports the human-readable proof package without representing formal
kernel checking or independent human validation.
