# Proof audit and limitations

## Dependency

Only the catalogued sparse directed Hamiltonian degree-component border lower bound is a nonstandard imported premise. The approximation theorem is independent of this premise. The quantitative source statement is not fully Lean-formalized as reported in the web scope note. Both the premise and its sparse-support corollary are necessary for the stated quantitative subcubic result.

## Key checks

1. Directed-to-undirected conversion uses four vertices per original vertex; both internal degree-two vertices force traversal of the path in a Hamiltonian cycle. It is bipartite, and all cycles are counted twice as rooted oriented walks. Finite checks cover 32 weighted directed graphs.
2. Fixed support: one path of K=M+5 nodes per nonroot vertex, ports at indices 1,3,5 with capacities 2,1,1. All ports have the same parity; max degree three holds even with the new leaf. The support is unchanged across interpolation points; later path edges become zero only at a boundary center.
3. The kernel of a connected path Laplacian is the constant vector. Every proper nonempty principal submatrix is positive definite by zero extension. The base diagonal 1/k gives inverse limit J_k (all ones), not the orthogonal projector J_k/k. The latter would leave unwanted multiplicities. Verified 64 small masks and five moment orders.
4. The rational coefficient denominator is a product over interval block types, not over exponentially many masks. Its degree k^2+2k-1 accounts for the singular full Laplacian. Each inverse entry times the denominator is polynomial and boundedness at infinity controls its degree. The coefficient denominator is its (N+1)-st power. Exact rational leading-coefficient interpolation checked at k=2,3,5 (22,71,103 points).
5. All interpolation parameters u are chosen in (0,delta/4), where the unit-diagonal normalized center has ||I-Q|| <= 2u. At centers with zero edges, take a limit from the strictly positive graph domain. No invocation of a general smooth gate at large u or outside the promised domain is needed. Normalizing square roots are scalar constants.
6. Leaf Schur complement extracts exactly p times the anchor coefficient from both variance and log variance. The factor p is because the anchor is now independently retained. Exact rational Schur identities checked on 12 cases.
7. The jet extraction uses total Taylor order N+2 in t,y. At each regular input center, all gate Taylor coefficients are fixed reals. The truncated polynomial circuit uses only binary arithmetic with polynomial overhead. Continuous analytic target derivatives allow taking the boundary limit, and the source degree-component border model permits this. Finite sums of such limits remain size-bounded after summing separate circuit copies.
8. For D arbitrary choose n=floor(sqrt(D)/8), pad with isolates, and get N=4n; the order N+2 is at most ceil(sqrt(D)) for sufficiently large D. The quadratic dimension blowup and fixed-degree overhead preserve the source exponent up to its constant.
9. The log variance expansion divides rooted walk weights by their number of root visits, not by the walk length. Marked cyclic rotations justify this even for periodic walks. Exact comparisons against masked trace differences were made for orders through 8. The length-two term is common to both observables, and bounds their relative truncation error via the spectral inequality; a rational variance-tail check passed.

## Scope

- The hard graph support is existential insofar as the imported sparse hard support is existential; no efficient support-generation algorithm is provided.
- Arbitrary real constants are permitted; the lower bound is for regular bounded-arity scalar circuits (including rational straight-line circuits). It does not cover arbitrary branching, discontinuous primitives, unrestricted oracle gates, or bit computation. Smoothness is required through a growing but finite order. Correctness must hold on the full domain or a dense regular open subset.
- The reduction proves exact complexity and does not imply moderate-precision hardness. The interpolation constants can be large; no numerical-stability assertion is made.
- The graph may contain isolated vertices after dimension padding. Maximum degree three, bipartiteness, a target of degree exactly one, fixed retention probability, strict nonzero edge weights in the computation domain and arbitrary fixed spectral radius bound are all maintained.
- Finite verification is not a formal proof of any asymptotic assertion; no Lean development is supplied. The source and novelty review were targeted, not exhaustive. No world-first or historical-breakthrough certification is asserted.
