# Independent theory audit: RatioBridge

Prepared for the parent research agent, 2026-12-03. This is a proof and claim-scope review, not a novelty certificate.

## Overall assessment

The proposed structure has a sound and useful core **provided the domain skeleton is fixed and aligned, scalar wrappers are separate from immutable cores, zero/zero locations are treated as irrelevant gaps, and arithmetic/randomness costs are stated explicitly**.

The defensible contribution is the combination of:

1. constructing a ratio-constant quotient from two related persistent weighted versions without enumerating their atoms;
2. preserving exact overlap, likelihood-threshold and divergence information in that quotient;
3. reusing an existing source sample with optimal agreement and a cheap keep path;
4. supporting residual and common-mass draws with bounded tree navigation.

The probability identities themselves, likelihood-ratio sufficiency, and maximal coupling are classical. Standard black-box maximal coupling already has constant *unconditional expected* numbers of distribution draws. RatioBridge should not claim an improvement over that expectation merely by eliminating its rejection loop.

## 1. Recommended precise model

Let the externally named universe have n atoms in fixed order. Pad to N = 2^h, n <= N < 2n when n > 1, with zero weights on padding atoms. Every version uses this fixed complete binary skeleton. An interval is half-open.

A reference is Ref(core, scalar). A core is immutable and stores either a unit leaf or two child references, along with the effective sum of those child references. A scalar is nonnegative. The mass represented by a reference is scalar times its core mass. Multiplying an entire reference changes only its scalar and retains exactly the same core identity.

Read-only descent multiplies an accumulated scalar into child reference scalars. Updates reconstruct cores only on partially visited paths. For partial updates beneath a zero scalar, propagate multiplication by zero to child references and then perform any absolute assignment. Never divide a new point weight by an ancestral scalar: that is undefined at zero.

The admitted updates are:

- assignment of a nonnegative weight to one existing atom;
- multiplication of all weights in one contiguous interval by a nonnegative scalar;
- whole-universe multiplication as a special case.

No insertion/deletion that changes coordinates or AVL rotations are included. Logical insertion/deletion can mean assignment from/to zero at an already allocated atom. Both indexed versions must have strictly positive finite total masses. The same applies to construction after scale-all(0).

The two normalized distributions are P_i = a_i/A and Q_i = b_i/B. All proportionality tests must use those normalizations. Uniformly scaling all weights changes the stored measure but leaves its normalized distribution unchanged.

## 2. Structural frontier algorithm and certificate

At an aligned interval I, suppose the two references share the same core C. After accumulated scalars and normalization, their atomic probabilities on I have the form

    P_i = alpha h_i,   Q_i = beta h_i     (i in I),

where h is the measure represented by C, and alpha,beta are nonnegative.

This is an exact, atomwise proportionality certificate. The frontier record can contain I and its aggregate masses

    P(I) = alpha H,    Q(I) = beta H,     H = sum h_i.

If the cores differ and the interval is internal, recurse on both aligned children. At a leaf, emit its two masses regardless of core identity; the unit measure on that atom is a common base.

Optional, valid shortcut: if one whole effective subtree has zero mass, nonnegativity makes that side identically zero. Use the other subtree as a common base and coefficient zero for the first side, even when their core identities differ. If both masses are zero, emit no probability record.

**Do not equate aggregate mass ratios with atomwise ratios before certification.** Equal masses alone do not imply compatible conditionals. For example P = (1/2,0) and Q = (0,1/2) have equal block mass and no common mass at all.

The original ScaleSampleTree implementation is not itself an aligned representation: it uses AVL split/tag/join, so rotations change which key intervals are left or right children. The fixed-skeleton adaptation is a substantive and necessary scope condition. A simultaneous left/right traversal of two arbitrary AVL trees is unsound.

## 3. Frontier bound F = O(1 + k log(1 + n/k))

Let k be the total number of admitted point/range operations on the two lineages from a common retained ancestor to the two roots being compared. It is a history parameter, not the number of net unequal atoms, not total variation, and not the final number of ratio runs.

For every interval operation [l,r), partially intersected internal nodes lie on the two boundary search paths (one may use paths to the first and last touched leaves as an overcount). Fully covered references retain core identity. For a point assignment, newly constructed cores lie on one leaf path.

Across both lineages, let S be the union of all relevant boundary/point paths. Outside S, a reference can have a different scalar but retains its ancestral core. Therefore a recursive comparison can split an interval only at a node in S. The stopped frontier includes the children adjacent to this union, adding only a constant factor.

If t <= 2k is the number of distinct endpoint witnesses, the number of nodes in their root-to-leaf path union is at most

    sum_{d=0}^h min(2^d,t)
      = O(t (1 + log(N/t)))  when 1 <= t <= N.

If t >= N, the entire tree has O(N) nodes. The monotone capped expression O(1 + k log(1 + n/k)) covers both regimes. When k=0, define the bound as O(1), and comparison stops at the shared root.

A statement in terms of b distinct cut coordinates is also possible, with the same proof and an explicit map from a cut coordinate to an adjacent leaf path. Full-domain endpoints need no special work; including their paths only overcounts.

### What canceled edits do

Canceled writes do not falsify this bound: they are included in k. But they can destroy sharing while leaving P=Q. Editing every atom and restoring every original weight can leave F=Theta(n), total variation 0, and one final ratio run.

Consequently these implications are **false without canonicalization**:

- F = O(r log(n/r));
- small TV implies small F;
- equal normalized distributions imply O(1) comparison;
- k can be replaced by the number of net changed weights.

Repeated writes to one location are benign for the actual frontier, because the relevant endpoint path union remains one path. The k upper bound may be loose but remains valid.

## 4. Coalesced run bound r <= 2k+1

Place cuts at the two endpoints of every admitted interval operation, treating a point assignment at i as the interval [i,i+1). At most 2k interior cuts exist, hence at most 2k+1 elementary cells.

On an elementary cell with more than one atom, every operation on either lineage either covers the whole cell or misses it. No absolute point assignment lies strictly inside that cell. Thus both final measures are scalar multiples of the same ancestral measure there. A singleton cell is automatically ratio-constant, even if absolute assignments created mass where the ancestor had zero mass.

Normalization multiplies each entire version by one constant, so it introduces no further ratio changes. Therefore the positive union support has at most 2k+1 successive ratio runs. Coalescing adjacent certified frontier blocks with equal ratios yields r no larger than that number.

### Essential zero/zero convention

A both-zero atom has no likelihood ratio and imposes no constraint. It must be a wildcard / omitted zero-mass gap.

**Counterexample to the convention 0/0 = 1:** let an ancestor alternate weights 1,0,1,0,... . Scale one long interval by a factor that changes the normalized ratio. Positive atoms then have one ratio and zero atoms would be assigned 1. There are Theta(n) artificial runs after one edit, contradicting r <= 3.

A valid coalescer skips both-zero frontier pieces. When two neighboring positive pieces have the same ratio, it may bridge the intervening zero-only gap, since both distributions assign that gap zero mass. When the ratios differ, the gap may be assigned to either adjacent run or left outside all retained positive runs. The public definition should make this explicit.

For finite denominators, compare ratios by exact cross products P_j Q_l = P_l Q_j. A Q=0,P>0 block has ratio infinity. A P=0,Q>0 block has ratio zero. Omit P=Q=0 blocks before using cross multiplication, otherwise the equation 0=0 would incorrectly merge arbitrary ratios.

The global minimum sufficient statistic groups *all* equal likelihood ratios, including nonadjacent ones. Contiguous runs form a sufficient quotient but are not necessarily the globally smallest quotient. Do not claim minimality unless equal ratios are grouped globally as well.

## 5. O(F) build time and O(r) additional retained space

Traverse the frontier in key order, keeping cumulative masses for both normalized distributions. For each emitted block, its two CDF offsets are the current cumulative sums. Coalescing adjacent compatible blocks adds their masses and keeps the first offsets. This avoids an O(log n) range-sum query for every run.

The index retains:

- two root references;
- r intervals and their P_j,Q_j masses;
- P/Q CDF offsets and any unsorted prefix arrays;
- O(r) sorted-spectrum records and prefix arrays if that extension is built.

Thus space is O(r) **additional to the retained input roots and their reachable DAGs**. The roots can keep Theta(n), or much more historical shared storage, alive. Calling the total retained memory O(r) would be misleading.

The basic index is built in O(F) arithmetic operations. A sorted likelihood spectrum costs an additional O(r log r) comparisons/arithmetic operations. Keep that preprocessing term separate from the linear frontier claim.

Traversal can stream: peak temporary storage is O(log n+r), rather than necessarily O(F), plus sorting workspace.

## 6. Exact quotient identities

For every retained run j choose a conditional distribution H_j on its interval so that

    P_i = P_j H_j(i),  Q_i = Q_j H_j(i).

If one side is zero use the other side to define H_j. Both-zero pieces were omitted. Hence applying the same kernel j -> H_j to the two quotient mass vectors reconstructs P and Q exactly.

Consequences:

    overlap = sum_j min(P_j,Q_j)
    TV(P,Q) = 1 - overlap = (1/2) sum_j |P_j-Q_j|
    affinity(P,Q) = sum_j sqrt(P_j Q_j)
    KL(P||Q) = sum_j P_j log(P_j/Q_j)

For KL, a positive-P, zero-Q run makes the result +infinity. A zero-P run contributes zero. State the chosen Hellinger convention: commonly H^2 = 1 - affinity, equivalently one half the squared Euclidean distance of square-root probability vectors.

The same direct factorization preserves f-divergences with the usual extended-value endpoint conventions. These are classical sufficient-statistic identities; the new work is finding and indexing the quotient cheaply from persistent snapshots.

TV and rational threshold masses can be computed exactly with rational arithmetic. Logarithms and square roots are not generally rational; a prototype should either return a symbolic decomposition or explicitly label numerical KL/Hellinger evaluation as approximate.

## 7. Maximal coupling and recoupling

Let C_j = min(P_j,Q_j), A_j = (P_j-Q_j)^+, B_j = (Q_j-P_j)^+, and delta = sum A_j = sum B_j.

Fresh paired draw:

- with probability 1-delta, choose run j proportional to C_j, draw Z from H_j, and return (Z,Z);
- otherwise choose X from the A residual and Y independently from the B residual.

The two residual supports are disjoint, so the mismatch probability is exactly delta. The marginals are P,Q. Any coupling obeys Pr[X != Y] >= TV(P,Q), proving optimality.

Recoupling an existing source sample X:

- locate X's run j;
- keep X with probability min(1,Q_j/P_j);
- on rejection draw Y from the normalized B residual.

The ratio is correct for every atom in that run with P_i>0. Under X~P, rejection probability is delta and the output marginal is Q.

### Certified input and conditioning

The cheap path assumes that X has distribution P **conditional on the fixed pair of versions/index**. Merely accepting an arbitrary integer x does not make the output Q-distributed. A provenance token can certify which source version generated a sample, but cannot by itself repair selection bias if Q was chosen adaptively after observing that sample.

If arbitrary input validation is offered, checking P_x>0 generally takes O(log n), losing the cheap keep-path guarantee. Explicitly separate trusted/certified sampling use from validation.

For independent old samples X_1,...,X_m and independent fresh coins, recoupled Y_i are independent Q samples. For correlated source samples only marginal correctness is implied. Expected total changes are m delta by linearity; independence gives a Binomial(m,delta) change count. This is minimal expected churn among coordinate-wise couplings. It is not a pathwise guarantee that every realization changes the fewest possible entries.

### Cost

Use log(r+1), or an equivalent convention covering r=1. Run lookup and Bernoulli acceptance cost O(log(r+1)); if accepted there is no leaf traversal. A rejected input requires a residual run draw and an O(log n) conditional range draw. Therefore, under the exact-primitive model,

    expected recoupling work
      = O(log(r+1) + delta log(n+1)),

and worst-case tree navigation is O(log(n+1)). For m samples this becomes O(m log(r+1) + K log(n+1)) for realized K rejections, excluding index construction.

This is a genuine useful comparison against black-box tree oracles, which require O(log n) point-density evaluations even on the keep branch.

Example: P uniform on n atoms, Q obtained by disabling one interior atom and renormalizing. Then k=1, r<=3, delta=1/n. The index is built in O(log n), each retained old sample is processed in O(1) expected structural work, and the rare replacement costs O(log n). Only draws of the disabled atom change.

## 8. Important maximal-coupling comparator correction

The classical black-box algorithm draws X~P, accepts X with min(1,Q(X)/P(X)), and on failure rejection-samples from Q until it lands in the positive Q-P residual.

Conditional on reaching residual rejection sampling, the expected number of Q proposals is 1/delta. But that branch is reached with probability delta. Therefore the *unconditional* expected number of Q proposals is 1 (for delta>0), and total cost is two primitive units when one draw plus two density evaluations is a unit.

Do not compare RatioBridge's O(log n) fresh paired draw against O(log n/delta) as if the latter were an unconditional expectation. The latter is the residual-conditional expectation or a worst-case fixed-source-input expectation.

Valid distinctions:

- RatioBridge has bounded O(log n) tree navigation and no distribution-level rejection loop.
- It gives explicit exact TV and threshold statistics.
- It samples a residual directly, including when a caller requests one conditional on a known mismatch.
- It has the O(log r) kept-sample path.
- The classical algorithm's computing-time variance diverges as delta tends to zero.

Primary source: Jacob, O'Leary and Atchade, “Unbiased Markov chain Monte Carlo methods with couplings,” JRSSB 82(3), 2020, Algorithm 2 and its computational-cost discussion:
https://academic.oup.com/jrsssb/article/82/3/543/7056129
Search result turn246352965search2 contains the explicit two-unit statement. Parent should open it independently before using a web citation.

Independent supporting analysis:
https://proceedings.mlr.press/v130/wang21d/wang21d-supp.pdf
Appendix A.1 discusses expected cost and divergent variance.

## 9. Sorted ratio spectrum and all-threshold queries

Sort positive union-support runs by rho_j=P_j/Q_j, with Q_j=0 treated as infinity. Cross products compare finite ratios exactly. Cache prefix sums of P_j and Q_j.

For finite t>=0, put L={j:rho_j<=t}, R={j:rho_j>t}. Then

    M(t) = sum_i min(P_i,t Q_i)
         = sum_{L} P_j + t sum_{R} Q_j,

    E_t(P||Q) = sum_i (P_i-t Q_i)^+
              = sum_{R} P_j - t sum_{R} Q_j
              = 1 - M(t).

The opposite residual has mass t-M(t). Binary search for the threshold plus prefix queries gives O(log(r+1)) arithmetic work. At ties either assignment gives the same answer.

For sampling (P-tQ)^+, only R has positive mass. On this suffix, prefix differences sum(P)-t sum(Q) are monotone. Select a run by binary search in those weighted prefixes and sample inside its interval from P conditioned on the interval. This is valid because P-tQ is proportional to P within a ratio run.

Similarly sample (tQ-P)^+ on the prefix rho<t using t sum(Q)-sum(P), then use Q's conditional interval law.

For common min(P,tQ), first choose between the L-side P mass and R-side tQ mass; then select a run via the corresponding P/Q prefix sums and sample inside its interval. All these draws take O(log(r+1)+log(n+1)) structural work.

A zero-mass requested submeasure has no normalized sampling law; return an explicit empty result or raise a documented exception. At t=0 common and negative residual masses are zero; positive residual is P. An infinite t requires a separate limit convention and should not be passed through ordinary arithmetic.

The scaled measure tQ is not a probability distribution unless t=1. Call these threshold submeasure/residual queries, not maximal coupling of P and tQ.

## 10. Mixture reuse extension

Let P_u=(1-u)P+uQ, u in [0,1]. The same endpoint index supports every pair of such mixtures.

For s<=t,

    min(P_s,P_t)
       = (1-t)P + sQ + (t-s)min(P,Q),

    (P_s-P_t)^+ = (t-s)(P-Q)^+,
    (P_t-P_s)^+ = (t-s)(Q-P)^+,

    TV(P_s,P_t) = (t-s)TV(P,Q).

These identities hold atomwise. A common-mass draw chooses among P, Q and the endpoint common distribution with weights

    1-t, s, (t-s)(1-delta),

whose sum is 1-(t-s)delta. Residual conditional laws are exactly the endpoint residual laws. This gives maximal coupling of any two interpolation parameters without rebuilding the index.

For recoupling an existing X~P_s, find its endpoint run and compute

    min(1, ((1-t)P_j+tQ_j) / ((1-s)P_j+sQ_j)).

On rejection use the appropriate endpoint residual depending on the order of s,t. Its mismatch probability is |t-s|delta, giving the corresponding cheap-path expectation.

The identity and construction are simple classical coupling algebra, not a separate novelty claim, but are a useful demonstration of the index's reusable contract.

## 11. Arithmetic, randomness and practical qualification

An exact-real arithmetic RAM with exact uniform/Bernoulli primitives is a suitable clearly stated structural-cost model. It does not imply a uniform bit complexity bound.

If using rational arithmetic, numerator/denominator bit lengths grow with updates; multiplication, comparison, division and Bernoulli generation are not all O(1) bit operations. If maximum relevant bit length is L, expose an arithmetic-cost factor or simply report counts of arithmetic operations and random-bit costs separately.

“Rejection free” should mean no loop that repeatedly draws a candidate from P or Q until a density test succeeds. Exact randbelow or exact Bernoulli implementation may itself reject random bit strings. Do not claim bounded total machine runtime on the basis of bounded tree visits alone.

Float comparisons are not exact proportionality certificates. A float implementation must not merge merely nearly equal ratios unless approximate TV/coupling error is explicitly analyzed. Exact Fraction-based oracle checks are preferable for the artifact.

Finite-precision overflow, underflow, NaNs, and infinities must not silently pass as zero or valid weights. The mathematical construction assumes finite nonnegative weights and positive totals.

## 12. Recommended adversarial verification cases

1. Both versions identical; same core under different positive whole-root scales; confirm TV=0 and one ratio run.
2. Alternating positive/zero ancestor weights plus one range scale; confirm no artificial zero/zero runs.
3. Scale an interval to zero, then assign a positive weight inside it; confirm no division by zero and correct sampling support.
4. Different point assignments into a zero-weight ancestor atom; singleton fallback must work.
5. Two disjoint supports; overlap zero, source recoupling always rejects, KL has the correct infinite directions.
6. All leaves edited then restored; equal semantics but large frontier should be allowed, not advertised as r-sensitive build time.
7. Exactly equal nonadjacent ratios; contiguous run count and spectrum equality must be distinguished.
8. Threshold t at zero and exactly at a finite run ratio; strict/non-strict binary-search endpoints must preserve masses.
9. Positive-P/zero-Q and zero-P/positive-Q runs; infinity and zero sorting must be correct.
10. Leading, trailing and internal zero gaps with CDF offsets; range sampling must never choose them.
11. Non-power-of-two public n with padded zeros; no padding index may be emitted.
12. Verify exact per-atom proportionality of every emitted/coalesced interval against a small Fraction array oracle, then exact common/residual masses and likelihood-threshold results.
13. Count core allocations and comparison node visits separately from random draws and arithmetic operations.
14. Reuse old roots after many sibling edits to confirm persistence and shared-core certificates are not mutated.

## 13. Final claim wording recommendation

A safe headline is:

> A persistent ratio-quotient index for related weighted versions, with comparison-frontier preprocessing, exact divergence and likelihood-threshold queries, and maximal sample reuse with a logarithmic-in-runs keep path.

Avoid “first maximal-coupling algorithm,” “always sublinear,” “optimal among all dynamic samplers,” “O(r) total storage,” “constant expected improvement over all maximal-coupling methods,” and “exact real probabilities implemented by floating-point RNG.”

The root review of scholarly novelty remains necessary. This audit establishes the main conditional mathematics and identifies the boundaries where the stated asymptotics are justified.

