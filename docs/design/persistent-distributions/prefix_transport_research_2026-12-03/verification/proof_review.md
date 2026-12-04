# Mathematical and implementation review

**PrefixTransport — 3 December 2026**

This review checks the mathematical arguments in `paper.tex` against the
immutable-core implementation in `code/prefix_transport.py`. It is a proof
review and code inspection, supported by the separately recorded executable
tests. It is not proof-assistant verification or a certification of publication
priority.

## Verdict and scope

The main construction is sound under its stated contract: fixed strictly
increasing coordinates, nonnegative exact weights and scaling factors, and
positive total mass for each operand of a normalized comparison. The
deterministic worst-case comparison bound

\[
O\bigl(1+k\log(1+n/k)\bigr)
\]

is valid for a total of `k` point assignments and interval multiplications
along the two paths from a common ancestor. The `k=0` case is constant time;
the bound is linear when `k` is at least `n`. The common ancestor need not be
found or supplied to the query.

The representation-sensitive bound remains valid without this ancestry
hypothesis, including after interval copying and independent construction.
Such pairs can require linear work. Arbitrary-source copying is correctly
excluded from the edit-count bound.

The claimed improvement is over the specified full comparison interfaces,
particularly the exact linear scan of two sorted histograms. The paper does
not establish a universal lower bound, global optimality, or priority over
all existing distribution data structures.

## Summary algebra and persistence

For a node, let `S_i` be its local inclusive weight prefix and let `g_i` be the
global gap following coordinate `i`. Its summaries are

`M = sum w_i`, `G = sum g_i`, `U = sum g_i S_i`,
and `V = sum g_i S_i^2`.

Concatenating consecutive children uses

`U = U_L + U_R + M_L G_R`,

`V = V_L + V_R + 2 M_L U_R + M_L^2 G_R`.

Scaling every weight by `t` maps the summaries to
`(t M, G, t U, t^2 V)`. These formulas agree with the code and remain valid
when `t=0`.

The outgoing global gap belongs to its left atom even when it leaves the node
interval. This is necessary for the merge formulas and prevents omission of
gaps between terminal blocks. The last global gap has length zero.

Immutable cores and separate scalar handles preserve a core's identity under
full-cover multiplication. Partial updates multiply child-handle scalars
rather than dividing by the parent's scalar. Point assignment after a zero
scaling is consequently well defined, and old versions remain valid. A
fixed-shape interval operation creates only logarithmically many cores or
handles. Storage after one build and `u` edits is `O(n+u log(n+1))` constant-size
arithmetic records; another independent build is separately charged `O(n)`.

## Correctness of comparison

When two aligned handles have the same core, normalization gives local
probabilities `a w_i` and `b w_i`. With entering cumulative discrepancy `c`,
their CDF difference is

\[
D_i=c+(a-b)S_i.
\]

It is monotone because the core weights are nonnegative. A zero-mass side can
also be handled as a proportional terminal: nonnegativity implies all weights
on that side are zero, so the other core supplies the complete local profile.
Otherwise the implementation recursively compares children, or handles a
single leaf directly.

The signed integral, squared CDF integral and KS bound follow respectively
from `cG+alpha U`, `c^2G+2c alpha U+alpha^2V`, and the two discrepancy
endpoints. Including the incoming endpoint in the KS maximum is safe: it is
the preceding block's final CDF difference or the initial value zero.

For Wasserstein-1, weakly same-sign endpoints determine the absolute integral
from the signed integral. Strictly opposite signs require one descent. At
each split at most one child remains a strict crossing; the other child
finishes using its summary. A sign crossing at a leaf is a CDF jump, and the
correct contribution is the outgoing discrepancy times that leaf's gap. The
code handles this directly and does not interpolate through the jump.

Normalization is performed independently using the two positive totals. Thus
the argument applies when totals differ, including when a local raw-weight
change alters normalized probabilities outside the edited interval.

The independent absolute-distance and energy formulas also agree with the
implementation:

\[
\mathbb E|X-X'|=2(MU-V)/M^2,
\]

\[
\mathbb E|X-Y|
=\int(F_P-F_Q)^2\,dx+
\tfrac12\mathbb E|X-X'|+\tfrac12\mathbb E|Y-Y'|.
\]

Squared energy distance is twice the integrated squared CDF discrepancy.
This discrepancy is correctly distinguished from Wasserstein-2 squared and
from the usual pooled-measure Cramer–von Mises statistic.

## The missing-logarithm argument

Two separate facts are needed; charging one full logarithm to every shared
block would be unnecessarily pessimistic.

First, a point assignment changes core identities on one root path, and an
interval scaling changes them only on its boundary paths. Fully covered
subtrees preserve core identity. The union of `O(k)` root paths has
`O(1+k log(1+n/k))` nodes in the fixed balanced tree. This bounds the
synchronized traversal frontier, including its immediate children.

Second, partition the coordinate indices at all interval endpoints and around
all assigned coordinates. There are at most `2k+1` nonempty pieces. On an
unassigned piece each final raw profile is a scalar multiple of the common
ancestor's profile; an assigned coordinate is isolated as a singleton.
The cumulative difference is therefore monotone on each piece. Its nonzero
signs can alternate only `O(k+1)` times.

Disjoint strict-crossing terminal blocks consume distinct such alternations.
There are consequently only `z=O(min(n,k+1))` of them. If their sizes are
`m_1,...,m_z`, disjointness gives `sum m_i<=n`, and concavity gives

\[
\sum_{i=1}^{z}\log(m_i+1)
\le z\log(1+n/z).
\]

For `k>=1` this is within the asserted edit-count bound. At `k=0` the root is
shared and the normalized discrepancy is identically zero. Directly handled
unshared leaves already cost constant work in the synchronized traversal;
whether their single jumps are included in the mathematical definition of
`z` does not change the bound. The executable's `crossing_profiles` counter
counts profiles sent to the absolute-profile evaluator.

Without shared ancestry the entire fixed tree has `O(n)` nodes, and the
disjoint terminal sizes still sum to at most `n`. Thus arbitrary-pair work is
`O(n)`, without an extra logarithmic factor.

## Compact optimal dual certificate

On every gap choose potential slope `-1` where `D_i>0`, `+1` where `D_i<0`,
and any slope in `[-1,1]` where `D_i=0`. With initial potential value zero,
the resulting piecewise-linear function is 1-Lipschitz. Summation by parts
gives

\[
\sum_i(p_i-q_i)\phi(x_i)
=-\sum_iD_i(\phi(x_{i+1})-\phi(x_i))
=\sum_i g_i|D_i|.
\]

The minus sign in the slope is essential. The code uses it and independently
checks the identity in the certificate verifier.

The proposed zero-plateau convention is valid without extra searches. A
weakly one-sign completed block emits the opposite sign, while a block whose
two discrepancy endpoints are zero emits slope zero. After adjacent equal
slopes are coalesced, the output has `O(min(n,k+1))` runs. Indeed, there are
only `O(k+1)` nonzero sign runs and zero plateaus. Every nonzero sign run has
one necessary slope. Within a zero plateau, every wholly internal emitted
block has zero endpoints and emits zero; at most two disjoint blocks touch
the plateau's ends and can extend a neighboring nonzero slope. Only a
constant number of output pieces is charged per plateau.

The final zero-width gap is omitted. In the one-coordinate case the
certificate has no slope runs. The certificate is an optimal dual potential,
not a materialized transport plan or coupling matrix.

## Extensions and implementation boundary

For fixed degree `d`, moments `sum g_i S_i^j` merge by the binomial shift and
scale by `t^j`. They evaluate polynomial CDF losses in `O(d^2 F)` arithmetic
operations. A fixed piecewise-polynomial loss adds a constant number of
threshold descents per monotone piece. Equality plateaus can be treated by
direct evaluation on constant blocks and at most two endpoint searches on
nonconstant blocks. This includes fixed absolute powers and Huber-type
penalties. These are algebraic extensions, not a delivered generic-loss API.

Moments `sum w_i S_i^j` instead scale by `t^(j+1)` and provide the stated
right-continuous pooled-measure extension. Its statistical interpretation
must retain the integration convention; the package does not calculate
significance thresholds or p-values.

The delivered comparison API computes Wasserstein-1 and the polynomial
readouts together, so it pays their combined comparison bound. The smaller
`O(F)` KS/polynomial-only bound describes the specialization that omits
absolute-profile work. Arbitrary-source copying remains available with the
structural bound but cannot be counted as one point/scale edit.

## Practical limits retained in the conclusions

Nonnegativity is essential to one-crossing evaluation. Fixed coordinate order
and stable tree shape are essential to synchronized comparison. Numerical
equality does not imply shared pointer identity, and an edit followed by an
inverse edit need not restore the old cores. Independent equal vectors may
therefore require a full traversal. Zero-total versions cannot be normalized.

The operation counts use exact arithmetic. Python rational arithmetic carries
the additional cost of growing numerators and denominators. Structural work
counts are evidence about the algorithmic mechanism, not wall-clock speedup
claims or a bound on arbitrary-precision bit operations.

Under these explicit limits, the proof, representation, executable formulas
and certificate are consistent.
