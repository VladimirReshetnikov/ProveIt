# Independent manuscript and implementation review

Reviewed `paper/refreshtree.tex` (875-line draft), `code/refreshtree.py`, the
relevant RatioBridge backend, and both exact geometric samplers. This is a
critical mathematical/code review, not a proof-assistant certificate or a
certification of historical novelty.

## Required corrections identified

1. **Power-coin bit claim and delivered fallback must agree.** The draft
   describes continuing individual uniform bits after the binomial series
   ends and claims expected O(1) unbiased bits uniformly. The delivered
   `series_random.py` instead uses a finite-width exact conditional
   uniform-integer fallback; its exponent-one case directly calls a uniform
   integer generator with denominator b. This can use Theta(log b) bits.
   Describe that actual fallback and claim expected O(1) arithmetic
   operations/uniform-integer draws. The expected power-coin bit cost is
   O(B+1), where B is the input denominator bit length; bounded geometric
   position proposals add O(log(m+1)) bits. Alternatively explicitly separate
   an ideal bit-by-bit variant from the delivered implementation, but aligning
   the description with the code is simpler.

2. **Realized K versus expected random work.** The abstract's expected
   `O(r+K)` random-work statement should be `O(r+E K)` (or a separate bound
   on the deterministic number of gap invocations). Uniformly bounded
   conditional expected cost per invocation justifies summing over the
   stopping-time number of invocations. It does not prove worst-case runtime
   for every random bitstream. The manuscript author had already identified
   and scheduled this correction.

3. **No eager denominator power, not no possible power.** The assertion
   that the gap generator never forms the denominator of `(1-p)^m` is too
   strong for the series implementation. Rare paths can evaluate the finite
   series through its final term. The useful and true claim is that there is
   no obligatory linear scan or eager full-denominator construction, and the
   expected cost has the proved bound. This was also already scheduled.

4. **State positive sample size for formulas containing 1/M.** Assume
   `n,M>=1` for the displayed main asymptotic formulas and paired estimator,
   with empty pools handled separately by the implementation. This removes
   otherwise implicit conventions concerning log(M+1)=0 and division by M.

5. **Primary backend alignment.** At first review `refreshtree.py` still
   selected the slower dyadic sampler by default, while the manuscript
   described the series sampler as primary. The implementation author has
   since switched the default to `series_random`, rerun the core tests, and
   confirmed that experiments explicitly use the same backend. This issue is
   resolved.

## Proof and model checks that passed

### Certificate discovery

The edit-sensitive traversal proof is valid for the stated operations: point
assignment and interval multiplication. On an internal dyadic interval with
no interior update cut, an operation either misses it or scales the whole
interval and preserves its core pointer. A nonzero point assignment cannot
affect such an internal interval without contributing an interior cut.
Singletons are trivially proportional. Zero sides stop traversal. Summing
the boundary-path union yields the claimed O(1+b log(1+n/b)) bound, including
b>=n. The manuscript correctly keeps discovery cost F distinct from the
number r of coalesced semantic runs for unrelated histories.

### Rejection law and frozen ranks

On every source-positive proportional run, q_i/p_i equals Q_run/P_run.
Geometric skips therefore realize independent Bernoulli rejections on the
occurrence ranks. Reordering labels by their realized keys does not harm
conditional independence. All rank queries and selections in the code use
the immutable source occurrence tree, so inserted replacement occurrences
cannot shift subsequent source ranks or be selected again.

The `(key,slot)` AVL tree and the slot-indexed persistent array are repaired
together. Rejected source keys satisfy p_i>q_i and residual target keys
satisfy q_i>p_i, hence every repair changes the key. Disjoint runs and
strictly increasing local cursors prevent duplicate changed IDs. The code's
rank sentinel `(coordinate,-1)` is correct because slot IDs are nonnegative.

### Product-law theorem

Given an input vector, the transition is the product of ordinary maximal
coupling kernels. Integrating against P^M gives Q^M; the coordinate pairs
are iid for fixed/exogenous P,Q. Thus the unconditional change count is
Binomial(M,TV(P,Q)). Conditional on an observed vector, the count is instead
Poisson-binomial, as correctly explained. The adaptive-target counterexample
is valid. Persistent sibling batches are allowed to be correlated.

The lower bound E K >= M TV follows separately at each labelled coordinate,
so it does not require cross-coordinate independence for a competing
coupling. Summation over a predetermined time sequence or version tree is
valid without independence between refresh edges. The paper correctly
distinguishes this objective from maximizing the probability that the entire
batch remains unchanged or minimizing distinct labels touched over time.

### Space and comparison

The initial retained pool has O(M) nodes. Path-copying AVL repairs and slot
assignments allocate O(K log(M+1)) nodes; independent weight-version storage
is charged separately. The O(r) statement describes pair records rather than
the whole random sampler's temporary bit workspace. Exact arithmetic has
explicit input-bit and rare-path costs. The expected-constant claim should
remain an arithmetic-operation claim unless constant-word rational inputs
and the precise word-RAM sampling assumptions are imposed.

The lower bound Omega(K) time is justified by the explicit changed-ID output
contract. It would not be a lower bound for every possible implicit sample
description; the manuscript explicitly says so. The uniform-half reweighting
example has exactly delta=1/(4M+2), giving a valid logarithmic-expected-work
separation from per-slot maximal-coupling loops and explicit rebuilding.
The prior-work section appropriately attributes maximal coupling, reservoir
replacement grouping, subset skipping, and RatioBridge's comparison backend.
The scoped novelty claim is defensible as a research proposal, without a
historical-priority guarantee.

### Series sampler

For s*p<=1, the alternating binomial terms obey
`t_(j+1)/t_j <= 1/(j+1)` and `t_j <= 1/j!`. Odd/even partial sums enclose
the probability. The ambiguity tail is at most `1/j!+2^(1-j)`, paying for
polynomial arithmetic on j-word intermediates. The delivered final
conditional-integer fallback uses exactly the correct residual probability
after the revealed uniform prefix. Full-block survival is below exp(-1/2),
and within-block rejection acceptance is at least exp(-1), so both loop
counts have bounded expectation. No distributional flaw was found.

### Independent exact inversion sampler

The second implementation keeps one uniform prefix through every precision
refinement and uses directed dyadic power enclosures. Enclosure width is at
most `(3e-2)/2^B`; initial precision O(log m) and eight-bit refinements give
constant expected passes. Its expected O(log^2(m+2)) big-integer-operation
bound is weaker but independently justified. Tests include exact interval
outcomes and enclosures, not just empirical frequencies.

## Remaining validation scope

The review above covered the mathematical manuscript and implemented core.
Final experiment tables, source receipts, document rendering, and artifact
packaging remain the responsibility of the integrating author. No new
mathematical gap was identified beyond the required wording/model fixes
listed above.
