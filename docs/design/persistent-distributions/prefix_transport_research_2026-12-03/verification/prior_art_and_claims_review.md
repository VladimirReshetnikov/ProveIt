# Independent prior-art and claim review

Reviewed `paper.tex`, `references.tex`, `code/prefix_transport.py`, and the
interface documentation on 3 December 2026. This review checked the proof
against the implementation and the previously retrieved primary sources. It
is not an exhaustive publication-priority search or a formal verification.

## Overall assessment

No blocking error was found in the core exact-comparison algorithm, its
frontier bound, the stated point/scale history bound, or the compressed dual
certificate. The implementation matches the paper's core/multiplier
representation and the first two prefix-moment formulas. The prior-art
discussion is appropriately scoped: it acknowledges classical CDF transport,
persistence, incremental KS, ScaleSampleTree, cactus sensitivity, and
RatioBridge, while comparing against an explicit sorted scan rather than
asserting a universal lower bound.

## Recommended clarifications before release

### 1. State the domain of generic polynomial losses explicitly

In the fixed-degree and piecewise-polynomial extension, define the query as

`sum_i g_i f(D_i) = integral_[x_0,x_(n-1)] f(F_a(x)-F_b(x)) dx`.

The existing discrete formula already computes this bounded-domain quantity.
For a generic polynomial, shifted hinge, or piecewise loss with `f(0) != 0`,
the analogous integral over the entire real line is infinite because the CDF
difference is zero outside the support. The usual W1, squared CDF, and Huber
losses have `f(0)=0`, so the main theorem is unaffected. Mention that breakpoint
equalities use a fixed half-open piece convention; monotone searches must not
interpolate through a CDF jump. The degree-zero moment is always `T_0=G`,
including under a zero scaling.

### 2. Complete the pooled-reference moment argument

The proposed `R_j = sum_i w_i S_i^j` moments and their scaling law
`R_j(t I) = t^(j+1) R_j(I)` are correct. Define the claimed statistic precisely,
for example with a prescribed `lambda` in `[0,1]`:

`Q_lambda(f) = sum_i [lambda p_i + (1-lambda) q_i] f(D_i)`.

For a shared terminal with normalized local profiles `p_i=s w_i`,
`q_i=t w_i`, let `alpha=s-t` and `beta=lambda*s+(1-lambda)*t`. Its contribution
is

`beta * sum_{j=0}^d f_j * sum_{h=0}^j binom(j,h) c^(j-h) alpha^h R_h`.

This also handles a one-zero terminal by setting the absent coefficient to
zero and choosing the present side's core. A both-zero terminal contributes
zero. For a leaf with different cores, evaluate directly as

`[lambda p_i + (1-lambda) q_i] * f(c+p_i-q_i)`.

These cases close the gap between the current shared-core explanation and the
actual comparison frontier. Unlike gap moments, the discrete reference moments
include the final atom; there is no artificial zero weight on that atom. No
generic pooled-statistic API is shipped, which should remain explicit.

### 3. Qualify retained storage by the number of initial builds

The statement `O(n + u log(n+1))` retained words is correct for `u` edits from
one initial build. Because independent `build()` roots are also allowed, say
so explicitly, or give `O(r n + u log(n+1))` for `r` independent builds. This
does not change any update or comparison bound.

## Interface issue resolved during review

The first code snapshot lacked the table's prefix/interval-mass methods. The
live implementation subsequently gained `prefix_mass` and `range_mass`; their
lazy-multiplier handling and logarithmic traversal were inspected and agree
with the advertised interface. Retaining a `Version` reference supplies the
constant-time fork without a separate method.

## Proof checks that passed

- The global gap convention includes the gap following a node's last atom and
  sets only the last global gap to zero. The merge formulas partition the
  integration domain correctly.
- A zero-side terminal is a valid nonnegative profile even when its core is
  unrelated to the other side. Multipliers are propagated without division,
  so assignment after scaling by zero is well defined.
- KS endpoint evaluation is exact globally: an entering value is either the
  previous atom's CDF difference or the initial zero.
- A strict crossing follows at most one child at each depth. Jumps at a leaf
  use its outgoing CDF value, as required for atomic distributions.
- The sharper bound charges crossing searches to global sign alternations,
  rather than charging a logarithm to every structural terminal. Disjoint
  terminal sizes support the concavity step.
- The dual slope has the correct negative sign. The zero-plateau coalescing
  proof justifies the claimed `O(k+1)` certificate size even though temporary
  emitted blocks can be more numerous.
- Independent cross expectation is recovered from the exact CDF-square and
  two self-dispersion summaries; the formula does not confuse it with an
  optimal transport coupling.
- Arbitrary-source copying is correctly excluded from the point/scale edit
  parameter. The general frontier guarantee still covers it.

## Prior-art and claim boundaries

The citations and comparison language correctly avoid asserting the first
fast dynamic KS algorithm. The dos Reis et al. KDD 2016 paper explicitly
states a fixed sample-size ratio in Sections 3.2 and 3.4, while offering
logarithmic updates and a constant-time maintained statistic for its
designated pair. Vallender's CDF identity and standard persistence are
properly treated as prior results. CDF L2 is correctly distinguished from
W2 and from the usual distribution-free Cramer--von Mises criterion.

The evidence establishes the construction and its improvement over the
specified scan comparator; it does not establish exhaustive novelty,
publication priority, best-known bounds for every dynamic OT interface, or
word-RAM bounds independent of arithmetic bit growth. The draft expressly
states those limits. No additional novelty caveat is needed beyond completing
the small extension and storage clarifications above.
