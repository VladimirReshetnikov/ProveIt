# RefreshTree construction and source audit

## Exact imported interface

Source: `docs/design/RatioBridge_2026-12-03.zip` in ProveIt commit
`0798ded600282085b8aa3df6e00bdca9f4d20da2`, Git blob
`a0e78b5b9d47b3dc1c9d112dec82594b3cdac872`.
Unmodified module copied to `refreshtree_research/code/ratio_bridge.py`.
Repository license: MIT No Attribution, copyright 2026 ProveIt Contributors;
exact text copied as `code/LICENSE.third-party`, provenance `code/VENDOR.md`.

WeightTree versions use fixed coordinates [0,n), nonnegative rational weights,
and positive total mass when interpreted as distributions. An immutable body
is separate from its scalar handle, so subtree scaling preserves body identity.
Point assignments and interval multiplicative changes use O(log(n+1)) time
and new nodes. All historical versions remain usable.

RatioBridge synchronizes aligned persistent roots. It stops at shared body
identity or when either total is zero. It emits normalized mass pairs and
coalesces consecutive proportional pieces, including both-zero gaps. A run
stores `(lo,hi,p_mass,q_mass,p_prefix,q_prefix)` and has common conditional law
mu: p_i=P_j mu_i, q_i=Q_j mu_i throughout the run. p_prefix/q_prefix are normalized
cumulative masses before the run. One-sided runs are valid; no division by a
zero run mass is necessary.

With F actual synchronization visits and r coalesced runs, preparation is O(F)
time, O(r+log(n+1)) temporary space and O(r) retained records, excluding the roots.
For k combined point/range edits after a common ancestor,
F=O(1+k log(1+n/k)), r<=min(n,2k+1). The expression is O(1) for k=0.
The underlying proof uses the number b of distinct interior update endpoints:
F=O(1+b log(1+N/b)), r<=b+1. Full padded-range scaling has no endpoints.
Independently constructed equal arrays may have F=Theta(n) even when r=1.

Residual masses D_j^Q=(Q_j-P_j)+ have total delta=TV(P,Q). Prefix arrays select
a run in O(log(r+1)); the retained target root and cached raw mass interval
lift the choice to a coordinate in O(log(n+1)). Hence
`sample_q_residual` samples (Q-P)+/delta exactly in O(log(n+1)). It is invoked
only if delta>0. Existing source samples cannot lie in p_mass=0 runs.

RatioBridge paper section 'Further work' explicitly proposes an indexed sample
collection and visiting only rejected assignments using exact binomial splits.
This task realizes that direction with identified samples, frozen occurrence
ranks, geometric skipping, persistence, proofs, and executable exact checks.
It should be described as a new construction extending a documented proposal,
not an unrelated independent discovery of maximal coupling.

## ScaleSampleTree audit

Path `docs/design/persistent-collections/scale_sample_tree/paper/scale_sample_tree_paper.tex`
at the same commit; source blob `a31fc51a735f5c88f49aad1e2f1c5af0e13de00e`.
It uses binomial splitting for a new sample HISTOGRAM, not retained labelled
sample refresh. Its complexity theorem explicitly assumes O(1)-expected
Binomial/Poisson variates. Source module blob
`0c4d35161906fcd5f4d914459d4d4c67348b97b2` uses `float`, `rng.random`, `math.log`,
`exp`, and `lgamma`; despite comments saying exact, it is not an exact-rational
sampler. RefreshTree does not import it or silently inherit that exactness.

## Representation

For M fixed labels 0,...,M-1 maintain:

1. Immutable AVL on unique keys (coordinate,label), with subtree cardinalities.
2. Immutable balanced segment tree mapping label to coordinate.
3. Current persistent weight-tree root.

Both pool indexes use O(M) initial cells. Occurrence range counts, occurrence
rank selection, removal, insertion, and labelled point reads/writes each take
O(log(M+1)). A snapshot/fork shares all roots in O(1).

Initialization from a fresh distribution costs O(M(log(n+1)+log(M+1))) plus
random variate cost and O(M) logical pool space. The occurrence sort is charged.
`from_values` is a convenience for explicit arrays; checking positive support
does not certify an iid probability law. Materialization costs O(M) explicitly.

## Refresh algorithm and the frozen-rank invariant

Build the RatioBridge from P to Q. If delta=0, reuse both pool roots and change
only the attached distribution header. For each deficient run P_j>Q_j:

- Use TWO rank queries on the OLD occurrence AVL to obtain its half-open rank
  interval [a,b). All its occurrences have rejection probability
  rho_j=1-Q_j/P_j.
- Generate successive geometric gaps with Bernoulli-success probability rho_j,
  capped at the remaining run length. `bounded_geometric` returns the first
  success position in 1..remaining, or remaining+1 if there is no success.
- At each hit, select (old_coordinate,label) by rank from the OLD AVL, sample
  a new coordinate independently from (Q-P)+/delta, and update both NEW roots.
  Report `(label,old_coordinate,new_coordinate)`.

All source ranks come from one immutable old root. Thus moving an occurrence
across a later run boundary cannot cause it to be visited twice, omitted, or
misidentified. Within a run the cursor increases strictly, so each label is
processed at most once. Accepted labels create no pool nodes.

One-sided p>0,q=0 runs use rho=1 and replace every occurrence. p=0 runs contain
no source occurrence and are ignored. Both-zero gaps contain none. Residual
supports are disjoint, so each rejected source coordinate necessarily changes.
The new indexes therefore contain exactly the same labels with the returned
replacements, and retain all other coordinates by structural sharing.

## Complexity without hidden M work

Let K be the realized number of replacements and r_- the deficient run count.
There are O(r_-+K) capped geometric calls, at most one no-hit ending each
nonempty deficient run. Deterministic tree work is

O(F + r_- log(M+1) + K(log(n+1)+log(M+1))).

The current implementation scans the r run records once while building the
bridge, already charged to F. It never scans M labels. It creates
O(K log(M+1)) fresh persistent pool nodes, plus O(K) changes and an O(1) header.
RatioBridge scratch occupies O(r+log(n+1)) records and need not remain attached
to the result. Weight-tree changes are charged separately when forming Q.

Add the actual cost of O(r_-+K) calls to the chosen exact geometric sampler.
The candidate agent supplies the exact lazy interval sampler and the durable
agent supplies the exact alternating-series sampler. Do not conflate their
integer-operation/bit bounds with an oracle-cost theorem.

## Probability proof

Conditioned on a realized old array, within each run the geometric gaps are
exactly an independent Bernoulli rejection sequence; different runs use fresh
randomness. Each rejected label gets an independent target-residual sample.
Hence the full kernel is the PRODUCT of the usual one-coordinate maximal
coupling transitions. If the input array is iid P conditional on the chosen
fixed pair, the output is iid Q. Its coordinate pairs are independent under
that conditional law. Each coordinate changes with probability delta, so
K ~ Binomial(M,delta) and E[K]=M delta.

Conditioned on a REALIZED old array K is generally Poisson-binomial, not
Binomial(M,delta). Do not condition on observed samples when stating iid law.
Adaptive target choice must satisfy the stated conditional-law precondition.
Separate branches each have the correct product marginal but share ancestry
and need not be independent of one another.

For every coupling of P^M and Q^M, coordinate l changes with probability at
least TV(P,Q), so E[Hamming(X,Y)] >= M delta. The construction attains equality.
This is minimum expected coordinate churn, not a claim that it maximizes
whole-vector agreement or optimizes every statistic of the change count.

## Concrete asymptotic separation

Let n=M be an even power of two greater than two, and P be uniform. Multiply
the first half of weights by c=(M+2)/(M-2). Then delta=1/M exactly. The dyadic
pair traversal has F=3 and r=2, and E[K]=1. Expected tree work is O(log M),
versus Omega(M) just to independently refresh M labelled entries by scanning.
Initialization is charged once, and remains O(M log M); the result retains all
M labels explicitly but touches only the replacements after its index exists.

## Implemented verification

`code/test_refreshtree.py`: ten tests all pass. They include 500 randomized
branching refresh operations/501 retained roots, 650 persistent AVL mutations,
225 exhaustive rationally weighted transition scenarios, and adversarial zero,
full-replacement, empty, no-hit, identity, and rank-shift cases.

The exhaustive test enumerates every old array, every positive-probability
rejection mask, and every residual replacement tuple for three small cases.
It drives the actual algorithm using deterministic gap/residual scripts and
checks the COMPLETE output mass function against Q^M, the complete observed
joint masses against the product maximal-coupling formula, and the change
count law against Binomial(M,delta). It is not a goodness-of-fit test.

The test's first draft expected >250 scenarios, while the actual exact finite
enumeration has 225; that test-count assertion was corrected. No algorithmic
failure was found by those tests. Full geometric-helper law validation is
separate and supplied by the agents responsible for those modules.
