> This is a separate automated reasoning review conducted during preparation of this package. It is not external peer review, an exhaustive novelty review, or proof-assistant verification. The four additional editorial/model corrections from the final draft review were incorporated into the paper.

# Independent review: Rank-Transport Reservoirs

Status: the canonical-bitset frontier bound and the equal-size/shrinking bridge are correct under the contracts below. Growth is correct with the stated exact hypergeometric primitive and with the final replacement count used consistently. No edit-history-distance assumption is needed.

## 1. Canonical semantics

Let U = 2^H. A handle is interpreted at a specified height. ZERO means the all-zero bitmap and FULL means the all-one bitmap of that height; in particular `count(FULL,h) = 2^h`. Mixed nodes are interned by the exact tuple `(h,left_id,right_id)`, with two ZERO children reduced to ZERO and two FULL children reduced to FULL. Hash collisions must be resolved by exact key comparison.

Induction on height proves both directions: equal handles have equal bitmap semantics, and equal bitmap semantics have equal handles. At a mixed node, equal semantics force equal left and right semantics, hence equal child IDs by induction, hence the same interned key. Uniform cases reduce to the appropriate terminal. Thus the semantic-equality shortcut is valid even after unrelated construction histories **in the same arena**.

Separate arenas require an explicit import/re-intern operation. Bare numeric IDs cannot safely be compared across arenas. Nodes must remain immutable and IDs must not be reused while referenced.

## 2. Pair recursion and the run-frontier bound

Define delta(i) in {-1,0,+1} by the signed population difference. Let r be the number of maximal contiguous nonzero constant-sign runs. The pair recursion stops exactly on dyadic intervals on which delta is constant:

- delta = 0 iff the two canonical handles agree;
- delta = +1 or -1 iff both handles are uniform with opposite values.

Otherwise it splits into both children. Consequently the recursion tree is the complete dyadic tree pruned precisely at constant-delta intervals. This characterizes its size by the content of the two supports, without reference to their edit histories.

Let m be the number of adjacent coordinate boundaries where delta changes. Then m <= min(U-1,2r). Every split node contains at least one such boundary in its interior. At depth d there are at most min(2^d,m) split nodes. If I is the total number of split nodes and F the total number of visited nodes, then

    I <= sum_{d=0}^{H-1} min(2^d,m),     F = 2I+1.

For r=0, m=0 and F=1. For r>=1 the standard split of the sum at d approximately log_2(r) gives

    F = O(1 + r log_2(1+U/r)).

This remains valid at saturation r=Theta(U), where F<=2U-1. A completely uniform nonzero difference can have r=1 but F=1; the formula is an upper bound, not an equality. Define Phi_U(0)=1 separately to avoid a literal undefined r=0 expression.

At each pair visit, only constant local work and at most a constant number of interning requests are needed to build X=A\B and Y=B\A. The output mixed-node occurrences form a subtree of the recursion tree, possibly further collapsed by canonicalization. Time in structural operations and number of newly allocated nodes are O(F).

## 3. Reporting sampled removals

Traverse `(S,X)` at matching dyadic intervals. Stop when either side is ZERO. When X is FULL, enumerate the set bits of S; otherwise recurse. The part of the traversal where X is mixed has O(F) node occurrences, since those nodes belong to the pair-recursion skeleton. The full-X subintervals at which enumeration begins are disjoint. Enumerating k_j sample positions in one such block costs O(1+k_j(1+H)); summing gives

    O(F+K(1+H))

visits, where K=|S intersect X|. The O(1) terms per full-X block are already covered by O(F). This argument also covers K=0 and dense sample subtrees. It counts unfolded visits, so DAG sharing creates no hidden assumption.

Use Lambda=1+H=log_2(2U), or explicitly restrict U>=2 before writing log U. The U=1 case is otherwise harmless but makes a bare per-key O(log U) expression awkward.

## 4. Equal-size and shrinking bridge

Let a=|A|>=b=|B|>=k, x=|X|, y=|Y|, so x>=y. Match the first y keys of X in increasing order to all keys of Y in increasing order. Map the remaining x-y keys to distinct dummy symbols. Fix every key in C=A intersect B. This defines a bijection A -> B disjoint-union D.

For each reported sampled X key, rank in X and select in Y each cost O(Lambda). Delete every sampled X key; insert its mapped Y key when its X rank is below y. If J sampled keys mapped to dummies, the intermediate real sample has size k-J. Refill by J repetitions of a uniform random rank in B minus the current sample, selecting that rank and inserting it.

The invariant `current_sample subset B` is essential and is maintained. Complement selection needs no materialized B\current tree: at every child compute `count(B_child)-count(current_child)` and descend. This is O(Lambda) and avoids an uncharged complement-construction cost.

The fixed bijection sends a uniform k-subset of A to a uniform k-subset of B disjoint-union D. Discarding dummies and choosing a uniform completion is invariant under every permutation of B and always returns a k-subset; hence the returned sample is uniform. All originally sampled common keys are retained. Thus final replacements are exactly K=|S intersect X|, J<=K, and there are at most K calls to an exact `randbelow` primitive.

Reporting, ranks, selects, path-copying deletions/insertions and refill together take O(F+K Lambda) structural work and allocate O(F+K Lambda) new permanent nodes. This includes temporary intermediate sample roots whose nodes remain retained by the arena. Equal populations give X=Y=ZERO and an O(1) bridge returning the identical sample root. For k=0, all reporting/refill loops are empty. If b=0 the precondition forces k=0.

## 5. Growth bookkeeping

For a<b, let d=b-a. Draw J~Hypergeom(b,d,k), uniformly evict J sampled keys, and uniformly choose J distinct dummy ranks. If Q is the number of *retained* sampled X keys subsequently reported and remapped, then final replacements are exactly K=J+Q. Therefore the structural bound is O(F+K Lambda), plus the exact hypergeometric generation cost T_HG. Subset-selection calls are O(J), hence O(K), provided no routine scans the full old sample or allocates a dense dummy array.

If K were instead defined as the originally sampled X keys, the bound would fail for pure insertion A subset B, where that count is zero but J can be positive. The paper's globally consistent definition K=|S\T| avoids this problem.

An exact `randbelow(N)` invocation is a primitive-level count, not a claim of bounded worst-case random bits. Standard bit rejection has unbounded worst-case draws and O(log N) expected random-bit use. Likewise, a floating-point hypergeometric implementation is not an exact sampler merely because its target distribution is exact.

## 6. Probability and persistence contracts

The two optimality formulas are correct for 0<=k<=min(a,b):

    P[S=T] = binom(c,k)/binom(max(a,b),k),
    E|S\T| = k(1-c/max(a,b)).

Optimal agreement follows by summing the smaller marginal mass over common outcomes; optimal expected overlap follows by summing min(k/a,k/b) over common keys. No claim of universal stochastic dominance of replacement count is implied.

Samples are recorded immutable bitmaps. Looking up an old version returns its recorded sample without resampling. Randomness is best modeled as a fresh operation argument; no mutable RNG object needs to belong to a version. Refills and growth draws must have the stated conditional distributions given the incoming sample.

Marginal uniformity and the expectation formula hold for each fixed version in a support/version schedule independent of sampler randomness, or under the corresponding conditional-uniformity hypothesis. Selecting a parent version after inspecting sample contents can bias its input law. The deterministic bound using realized K remains valid under adversarial choices.

## 7. No universally optimal support-only random assignment

For k=1 consider supports A={1,2}, B={2,3}, C={1,3}. A globally joint support-indexed sampler would assign random variables X_A,X_B,X_C, each uniform on its support. Pairwise maximal agreement requires each of the events

    X_A=X_B=2;    X_B=X_C=3;    X_C=X_A=1

to have probability 1/2. These three events are pairwise disjoint, which is impossible because their probabilities would sum to 3/2. Thus no single support-only joint assignment can simultaneously attain pairwise maxima for every support pair. This is a precise reason for transition/history dependence; it should not be overstated as an impossibility of all useful common-randomness samplers.

The rank transports around A -> B -> C -> A swap 1 and 2: 1 maps to 3, then 3, then 2; 2 maps to 2, then 1, then 1. Conversely, a direct equal-size reverse bridge uses the inverse rank pairing, so A -> B -> A restores every sample exactly. Canonicalization also restores the original sample handle in the same arena.

## 8. Total space and computational model

Let M_0 be initially retained arena nodes, V the number of retained version records, and t the number of ordinary point/range population updates. With bridges indexed by i, the monotone strong-interning implementation retains at most

    O(M_0 + V + t Lambda + sum_i(F_i + K_i Lambda))

nodes/words up to constant factors, plus any separately charged generator workspace. Include initialization costs for sampling/building the first population and sample; an explicit U-bit input takes Omega(U) time to read. The table may retain nodes from discarded temporary roots, so this is an allocation-history bound, not a claim of space proportional only to currently reachable live-version nodes. Garbage collection requires its own analysis.

Node IDs, arena pointers and counters must fit machine words. If M nodes have ever been interned, require word size Omega(log U + log(M+V)); a bound only in log U is insufficient for unbounded persistent histories.

F and the node-allocation bounds are deterministic structural bounds. A conventional randomized hash table supplies expected-amortized O(1) interning requests, not automatically worst-case O(1) time; exact tuple comparison preserves zero-error semantics. A deterministic balanced intern dictionary introduces a log M time factor for construction requests. The paper should distinguish these layers rather than asserting deterministic worst-case running time for an ordinary hash table implementation.

## Verdict

The core design passes this review. Its strongest clean claim is content-sensitive, fully persistent bulk reservoir transport with exact realized-change accounting. Required qualifications: common canonical arena; explicit initialization and retained-history space; conditional sampling law; exact random primitives; growth's final replacement count; and the distinction between deterministic node work and hash-table running time. The coupling/overlap objective itself should remain credited to classical sample coordination, with novelty scoped to the represented population deltas, persistent implementation and proved bulk bounds.
