# Proof audit

This is a dependency and logical-check document, not an independent referee report.

## 1. Flag base

- Clique exclusion: for a clique in order, each dual flag covector annihilates all preceding point vectors including its own, but not the next. This yields linear independence; the last covector confines all vectors to a d-dimensional hyperplane.
- High-probability upgrade: failure probability bounded below along a subsequence plus simultaneous rectangle occupancy allows conditioning with a fixed domination factor. `comp:step` has explicit uniformity in such factors and fixed lower bounds on retained tuple size. The contraction uses a fixed number of steps for fixed eta. The source's entropy contradiction therefore applies under the new law. Existence alone would not justify this step.
- Crude tuple count: deterministic forward marking, no probabilistic occupancy assumption. Known scan state plus rank and step type bound the number of cheap flags by O(q^d). The cumulative rank set potential bounds expensive updates by O(q log q). The full alphabet has size about q^(2d-1), hence probability exponent (d-1) with error O(L + q log^2 q). Only an error o(L log L), not o(L log log L), is needed.

## 2. Triangle layer

- The model uses two independent base graphs, a uniform product of coordinate types, and removal of any edge with a common neighbour in either coordinate lift. It is deterministically triangle-free, including repeated types. The type graph is loopless.
- Use k copies of each of m^2 types to realize any k-tuple as distinct positions in a balanced blow-up; all fibres are present. Grid partitions have exact intersection sizes. The source spread-property argument applies uniformly in the fixed partitions (it first establishes a base-graph property); the open-pair bound explicitly permits arbitrary fixed partitions.
- Rounding: m=floor(1/(8p^2)) is integral, m~1/(8p^2) and p^2 m<=1/8. The source's constants and the proof have slack. Equivalently set p=(8m)^(-1/2) so the equality is exact and pk/log k tends to the chosen C. The asymptotic estimates are unchanged.
- Captured cases (c) and (e): the first has a cover by one union-neighbourhood and <=4pm fibres; the second has >=ck positions in one coordinate-neighbourhood by the specific witnesses in the proof of ACM Lemma 8.1. The deterministic domains have mass <=10p and log-cardinality <=4k/C. It is important that c (hence delta) is independent of C.
- Case (a) probability <=k^(-[4/3-o(1)]k); case (b) <=k^(-[3/2-o(1)]k). These calculations allow repeated types. Case (b) uses the product intersection probability (b/m)^2 and counts choices of each of the two b-element sets by binomial(m,b), not m^b.
- Case (d): condition on the labels and opposite base graph, not the good-graph event. Open-pair inequality bounds the intersection with the relevant degree event. Union over positions and orientations, then Markov over base graphs; choose C large enough to make the exceptional mass <=k^(-2k).
- Case (e): conditional on Y and labels, open pairs are fixed. For s'=|S| >= pm, threshold s'ck/32 >> k^1.5 permits the source open-pair estimate. Its penalty exp(-gamma*p*s'*k) absorbs the (2m+1)^(3s'+1) fibre choices for C sufficiently large. Degree-good Y ensures domain mass O_C(log^2 k/k). Bound the average independent-tuple probability, then Markov with e^k multiplier. This is independent of the case (d) Markov step; both coexist with the high-probability good-graph event.
- Noncaptured independent probability <=k^(-5k/4) with slack. Total independent probability <=k^(-(1-o(1))*k). These are distinct estimates.

## 3. Transfer

- All old labels and all new labels independent. Conditional on new labels, the restriction of the old layer to domain positions is still the iid old model in inherited order. No absolute vertex index is used by the edge rule.
- Domain occupancy: mean <=N/4; union over exp(4b/C) possibilities succeeds since N=b^(u+o(1)) with u>1.
- An independent r-set certifies alpha>=r; any input with alpha<=a must change >=r-a of those labels. Convex distance >=(r-a)/sqrt(r). With r>=2a and P(alpha<=a)>=1/2, the tail <=2 exp(-r/16) wins over exp(4b/C), with 4/C<delta/32.
- A surviving captured b-set would contain an old independent r-set in a domain, contradiction on the good event. A surviving noncaptured b-set requires independent events in old/new layers, with first-moment exponent u-(u-1)-5/4=-1/4. This is the step retaining logarithmic precision.
- Shearer extension: uniform labels, entropy over tuples, not unordered sets; restriction preserves increasing order. The old length needed at the next step differs from a constant multiple only by rounding. Use any slightly smaller fixed multiple and extend its bound by Shearer. Product alphabet is uniform.

## 4. Final exponents

- Each layer adds a factor of order k/log k, with fixed constants and fixed number h of layers. N_h ~_constant q^(d+h) log(q)^(1+h*eta), k_h ~_constant q log(q)^(1+eta). The log denominator exponent is (d+h)(1+eta)-(1+h*eta)=d+h-1+d*eta.
- Precedence colouring: first eligible layer gets each edge; no required forbidden clique can be created by deletion of edges. The final colour is the complement of the union.
- Prime transfer: Bertrand's postulate yields q comparable to t/(2 B^h(log t)^(1+eta)). The factor 2 absorbs rounding and ensures k_h<=t, so monotonicity applies in the correct direction.
- Upper bound: decrement one clique parameter in a colour-neighbourhood. For triangles, two distinct incident colours allow decrementing both, or a monochromatic triangle allows decrementing one by two. Both give the inductive estimate for parameter sum A-2. Apply AKS as described in the paper.

## Limitations and review priorities

The imported ACM paper was accessible in HTML (some displayed equations missing) rather than PDF; the relevant numerical statements are cross-checked against its proof prose, later lemmas and equation (27). Verify these at the full source in an independent review, in particular the uniformity over fixed partitions and the witness T inside the coordinate-neighbourhood. The imported flag proof is used under the user's premise, not independently certified. The arithmetic and graph checks in `verify.py` test only small cases. The result has not been formally checked or independently peer-reviewed, and novelty is not certified. The proof deliberately excludes the companion s=5 construction because its uniform compression inputs were not checked here.
