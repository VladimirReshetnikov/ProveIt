# Independent audit of the forest degree-profile counting theorem

Reviewer: web_complexity subagent
Reviewed file: research_algorithms/forest_result/forest_degree_profiles.tex
Frozen reviewed LaTeX SHA-256: cb7411ede8ced44ef86e00859fb5c694c80ae1022e390a2bce1eedb674112e6d
Focus: Sections 5--7, with checks of the surrounding algebraic reduction and final parameter count.
Verdict: APPROVED after revision. The capacity-conditioned outgoing-monomer update and the shared prebranch denominator have both been made explicit and independently rechecked. The corridor paragraph now also explicitly retains the contracted boundary message. The discussion below records the issues examined and their resolutions, rather than outstanding objections. The imported uniform clique-contraction theorem is accepted as a premise, as requested; this audit is not a new verification of it.

## 1. Cycle identity and repeated-head completion

The cycle sieve correctly permits arbitrary RED indegree while enforcing outdegree zero/one and a disjoint BLUE cycle cover. Marking any subset of actual cycles gives (1-1)^q without changing vertex degree/root weights.

The determinant expansion with fixed increasing artificial arcs is valid: the sign of tau union iota_{I,J} is exactly the complementary-minor sign times the determinant permutation sign. Every blue vertex has exactly one incoming blue arc irrespective of the dense minor's internal permutation, so the degree shift by b is unaffected.

The factorial functional is correct for repeated heads: for fixed color counts alpha, the factor alpha_a!/prod_j kappa_{ja}! counts distributions of labelled tails among heads. It is not a matching identity, and the manuscript correctly does not impose unique heads.

Loops may occur in the cyclic auxiliary configurations and cancel. Zeroing the sparse diagonal changes no actual forest contribution.

## 2. Pendant/corridor kernel

The decorated retained-vertex factor depends on the identities of special outgoing or blue ports and on only the COUNT h of other exterior red arrivals.

Why pendant elimination does not create an overlooked blue state: an eliminated pendant tree has one physical attachment. Any blue route entering it must return through that attachment; it consumes both blue capacities at the retained vertex. It cannot give a lone external blue incidence. Thus exterior blue incidence is either a pair or absent, as the sigma record states.

Red choices in a deleted tree influence its retained endpoint through a constant number of local capacity states plus an integer incoming count. Convolving those counts is polynomial in the original explicit input. External arc weights can be kept on bonds, so selection identities among ordinary incoming-red ports do not affect the vertex table beyond their count.

A two-ended corridor has a constant boundary alphabet and constant routing-bijection possibilities, including returns through the same boundary. Internal red connectivity need not be remembered because it is deliberately unconstrained before the cycle sieve.

The protected-leaf/core degree identity gives O(beta+r+1) interfaces, not O(n) retained pendant nodes. This is essential and is correctly stated.

## 3. High-degree cardinality separation

The Vandermonde identity
f(h)=sum_{\ell=0}^d c_\ell(\ell+1)^h
is exact over Q with polynomial coefficient bitlength. Once a high node's outgoing-red choice or blue pair is fixed, the remaining dependence on incoming-red ports factors as one unary weight per selected arrival.

Branching is O((d+1)^3) per high node, hence total logarithmic branch count
O(M log(d_*+1)/d_*)=O(M/sqrt(log(M+2)))
for d_*=ceil(log^2(M+2)).

High-to-high ports are completely decided by the chosen outgoing/blue patterns, so incompatible branches can be discarded directly. Blue routes through a removed high node must be retained as a fixed degree-two connection; doing so preserves later cycle signs. A corridor table incident to that high node can simply be contracted at that endpoint and retained as a unary/degree-one table; there is no need to pretend its residual red message is just a fixed shift.

### Clarification A: preserve the remaining low node's outgoing capacity

At a low ORIGINAL vertex w directly adjacent to eliminated high nodes, optional red arcs w->v are mutually exclusive. They must become ONE weighted outgoing-monomer option, not a product of independent binary choices.

To justify the update after pendant absorption, retain/recompute capacity-conditioned tree tables. Let A_w(h) be the table with no selected new external outgoing monomer, and B_w(h) the table with one external red outgoing capacity consumed. If the removed direct bonds offer weights q_1,...,q_t and induce c fixed incoming red arcs, the no-surviving-outgoing state becomes
A_w(h+c)+(sum_j q_j) B_w(h+c).
The appropriate other blue/outgoing states keep their own capacity restrictions. The earlier local DP already computes these states in polynomial time.

This is consistent with the manuscript's sentence that optional outgoing weights "add to a local outgoing monomer option". The revised manuscript now explicitly retains the red-reserved capacity table and gives the monomer update. The aggregate f_{w,none} alone, after forgetting all capacities, would not suffice.

For an adjacent corridor, retain its contracted constant table instead; that table may still have a variable incoming-red state at its far end.

## 4. Signed clique contraction

After high-degree removal, the surviving free network has O(M) bonds, polylogarithmic maximum degree, and constant bond alphabets. The cited source's group assignment and parity-localization mechanism therefore apply to the same routing interface.

The added cardinality weights are evaluated entirely inside a group and do not change dart permutations or the global parity matrix. Source-cost bookkeeping is consistent:
K^2 lambda=O(M), log K=Theta(log M),
group query time 2^{O(M/K)},
and both 2^{K^2} parity enumeration and 2^{O(K^8 log K)} grouping search are absorbed by 2^{O(M/sqrt(log M))} for K<=M^(1/20).

The unconditional enumeration does not need the Vandermonde branching and has only constantly many choices per kernel bond/route.

### Clarification B: common denominator BEFORE summing branches

Polynomial bitlength of each individual rational summand does not, by itself, bound the denominator of a sum with exponentially many summands.

Here a polynomial-bit common denominator DOES exist and can be constructed before the high-node branch enumeration:
- there are only polynomially many prebranch decorated f_{v,sigma}(h) entries;
- at each high vertex the same Vandermonde matrix is used for its polynomially many sigma tables;
- multiplying by the corresponding integer Vandermonde determinant clears all new coefficients once the original tables are cleared;
- take the product of these per-node denominator bounds, with the bounded polynomial multiplicities needed for the fixed local operations.

The resulting denominator has polynomial bitlength and clears EVERY branch simultaneously. Modular reconstruction can then sum branches modulo each prime and reconstruct the one common integer numerator. The bound on the number of configurations controls that numerator's bitlength. The revised manuscript gives this prebranch construction explicitly, resolving the issue.

## 5. Truncation and parameter count

The raw arrival-polynomial product can have y-degree n^2, and the manuscript correctly addresses this with n^2+1 univariate evaluations along y->t y. Since z-degree is at most n, the factorial functional annihilates all larger total y-degrees.

Simplex interpolation then uses only binom(n+r,r)^2 points for the two blocks, and its arithmetic overhead is a fixed polynomial in that number. The minor-pair count has the same binomial bound.

Kernel size beta+r+1 produces the extra 2^{O(r)} factor, absorbed by binom(n+r,r)^{O(1)} because r<=n and binom(n+r,r)>=2^r. No hidden r log n exponent remains.

Input/rational/evaluation bit sizes remain polynomial: all evaluation coordinates have polynomial magnitude; factorial and Vandermonde denominators have polynomial bitlength; and the common-denominator argument above prevents an exponential-denominator blowup.

## Scope of this verdict

The claimed exact bound
poly(L) * 2^{O(beta/sqrt(log(2+beta)))} * binom(n+r,r)^{O(1)}
and its unconditional 2^{O(beta)} counterpart are supported by the revised proof. Both requested clarifications have been incorporated and checked; no unresolved mathematical blocker remains from this audit.

The small-instance checks support the finite identities; they do not establish the kernel complexity or imported clique solver. No exact sampler is implied, and the manuscript correctly declines to infer one from its marginal computations.

